"""Differential test of `filter_next` (Python/bltinmodule.c:652-685): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

`filter_next` is the `tp_iternext` of the `filter` type; from Python it is reached as
`next(filter(func, seq))`. Each case is a `typeobj` scenario that defines a helper
`filter_next(func, seq) = next(filter(func, seq))`; the model intercepts top-level probes of
that name (`filterNextDifftest`: `pyGetIter seq`, then `filterNext func it`), while the
classes, instances and every other statement run as `TypeObj.runScenario` runs them.

The scenarios are edge-heavy, hitting every branch of the C body:
  * the `checktrue` fast path (:659) -- `func` is `None` or `bool` -- and the general path
    (:670-677) with a user function, a builtin, a non-callable, and a callable that raises;
  * the loop (:662-684): the first item passes, a later item passes, every item is dropped
    (iterator exhaustion -> `StopIteration`), and the iterator is empty from the start;
  * empty inputs (0-item list/tuple/str/dict), single items, and huge ints as items;
  * items whose `__bool__` raises or returns a non-bool (the "must return a bool" TypeError);
  * iterables by `__getitem__` that end (IndexError/StopIteration) or raise (ValueError/
    KeyError) part-way, and a source whose `__iter__` raises or returns a non-iterator;
  * a `seq` that is not iterable (the `pyGetIter` TypeError), which `filter_new` would raise
    before `filter_next` ever runs.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, attr, call, lit, name

# Ints past the 64-bit range, as items: truthiness and the returned value must survive.
# `-2**N` parses as `-(2**N)`, the huge negative ints.
BIG = [lit(["bigint", str(2**64)]), lit(["bigint", str(-2**70)]),
       lit(["bigint", str(2**63)]), lit(["bigint", str(-2**63)]),
       lit(["bigint", str(2**100)]), lit(["bigint", str(-2**100)])]


def gen_case(rng):
    g = T.G(rng)
    r = rng

    # The probe target. filter_next is the tp_iternext of the filter type; the difftest
    # reaches it as next(filter(func, seq)). The model intercepts top-level probes of this
    # name and runs filterNextDifftest.
    g.main.append(g.method("filter_next", "filter_next", ["func", "seq"],
                           [["ret", call(name("next"),
                                         call(name("filter"), name("func"), name("seq")))] ]))

    # --- items with varied truthiness: B.__bool__ returns True/False, raises, or returns a
    # non-bool (the "__bool__() must return a bool, not X" TypeError of PyObject_IsTrue). ---
    bk = r.choice(["true", "false", "raise", "junk"])
    bb = [["log", "B.__bool__"]]
    if bk == "raise":
        bb.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                                "KeyError", "IndexError"])), lit("b"))])
    elif bk == "junk":
        bb.append(["ret", r.choice([lit(1), lit("s"), NONE, lit(0), lit(2), NOTIMPL])])
    else:
        bb.append(["ret", lit(bk == "true")])
    T.cls(g, "B", body=[g.method("__bool__", "B.__bool__", ["self"], bb)])
    g.main.append(["assign", "b0", call(name("B"))])
    g.main.append(["assign", "b1", call(name("B"))])

    # --- a custom iterable by __getitem__: n items, then a raise. IndexError and
    # StopIteration end the sequence iterator; anything else propagates through iternext. ---
    n = r.randrange(0, 5)
    stop = r.choice(["IndexError", "StopIteration", "ValueError", "KeyError"])
    mul = r.choice([3, 5, 7])
    gi = [["log", "S.__getitem__"],
          ["if", ["cmp", "<", name("i"), lit(n)],
           [["ret", ["bin", "%", ["bin", "*", name("i"), lit(mul)], lit(4)]]],
           [["raise", call(name(stop), lit("end"))]]]]
    T.cls(g, "S", body=[g.method("__getitem__", "S.__getitem__", ["self", "i"], gi)])

    # --- a source whose __iter__ returns an iterator, raises, or returns a non-iterator
    # (the pyGetIter "__iter__() must return an iterator" TypeError). ---
    sk = r.choice(["iter", "raise", "noniter"])
    sbody = []
    if sk == "raise":
        sbody.append(g.method("__iter__", "Src.__iter__", ["s"],
                              [["log", "Src.__iter__"],
                               ["raise", call(name(r.choice(["ValueError", "TypeError"])),
                                              lit("s"))]]))
    elif sk == "noniter":
        sbody.append(g.method("__iter__", "Src.__iter__", ["s"],
                              [["log", "Src.__iter__"], ["ret", lit(5)]]))
    else:
        sbody.append(g.method("__iter__", "Src.__iter__", ["s"],
                              [["log", "Src.__iter__"],
                               ["ret", call(name("iter"), ["list", [lit(1), lit(0), lit(2)]])]]))
    T.cls(g, "Src", body=sbody)
    g.main.append(["assign", "src0", call(name("Src"))])

    # --- a user function for func: compares x, returns a value, returns a constant, or
    # raises (the PyObject_CallOneArg failure of :671-675). ---
    fk = r.choice(["cmp", "value", "raise", "const"])
    fbody = [["log", "f1"]]
    if fk == "raise":
        fbody.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError"])),
                                    lit("f"))])
    elif fk == "value":
        fbody.append(["ret", r.choice([lit(1), lit(0), lit("s"), NONE, lit(2)])])
    elif fk == "const":
        fbody.append(["ret", lit(r.choice([0, 1]))])
    else:
        fbody.append(["ret", ["cmp", ">", name("x"), lit(r.choice([0, 1, 2]))]])
    g.main.append(g.method("f1", "f1", ["x"], fbody))

    # --- func and seq candidates. funcs weights the common cases; seqs covers built-in
    # containers, the custom iterable and source, and non-iterables. ---
    funcs = [NONE, name("bool"), name("f1"), name("len"), name("abs"), name("str"),
             lit(5), name("b0"), NONE, name("bool"), name("f1"), name("f1")]
    items = [lit(0), lit(1), lit(-1), lit(True), lit(False), NONE, lit(""), lit("a"),
             name("b0"), name("b1")] + BIG
    seqs = []
    seqs.append(["list", [r.choice(items) for _ in range(r.randrange(0, 5))]])
    seqs.append(["tuple", [r.choice(items) for _ in range(r.randrange(0, 4))]])
    seqs.append(lit(r.choice(["", "a", "ab", "abc", "0ab"])))
    seqs.append(["dict", [[lit(k), lit(v)] for k, v in
                          [(1, "a"), (0, "b"), (2, "c")][:r.randrange(0, 3)]]])
    seqs.append(call(name("S")))
    seqs.append(name("src0"))
    seqs.append(lit(5))
    seqs.append(NONE)

    # --- probes: random (func, seq) combinations through the helper. ---
    for _ in range(r.randrange(3, 9)):
        g.probe(call(name("filter_next"), r.choice(funcs), r.choice(seqs)))

    return {"mod": "bltin", "fn": "filter_next", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)