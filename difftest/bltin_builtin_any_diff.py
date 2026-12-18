"""Differential test of `builtin_any` (Python/bltinmodule.c:435-470): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

`any` is a `typeobj` scenario: classes, instances and probes run as `TypeObj.runScenario`
runs them, while a top-level probe of `any(...)` runs the Lean `Bltin.Any.builtinAny`. The
cases are edge-heavy over every boundary of every `if` in the C body:

* `it = PyObject_GetIter(iterable)` (:442-444) -- a non-iterable (an int, None, a float, an
  object with no `__iter__`/`__getitem__`), `__iter__` raising, `__iter__` returning a
  non-iterator, and iterables by `__iter__`, by `__getitem__` and the builtin containers;
* `item = iternext(it)` (:448-450) -- the empty input, an iterator that ends at once, and a
  `__getitem__` sequence that yields n items and then raises;
* `cmp = PyObject_IsTrue(item)` (:451-460) -- items whose `__bool__` or `__len__` raise,
  return the wrong type, or are truthy/falsy, and huge ints (truthiness by value);
* the pending-exception check after the loop (:463-468) -- a `StopIteration` (and a
  subclass, which `PyErr_ExceptionMatches` accepts and `PyErr_Clear` drops) versus any
  other exception from `__next__`/`__getitem__`, which propagates;
* the clinic's calling convention -- no keywords, exactly one argument.
"""

import os
import sys

# This file sits beside the difftest helpers in `examples/`; make them importable
# however the runner invokes it.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "examples"))

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name


def iv(n):
    """An int literal: exact for big ints (JSON numbers lose precision past 2**31)."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_any(g):
    r = g.rng

    # B: an item whose __bool__ returns a bool, raises, or returns the wrong type.
    bb = [["log", "B.__bool__"]]
    k = r.random()
    if k < 0.40:
        bb.append(["ret", r.choice([lit(True), lit(False)])])
    elif k < 0.62:
        bb.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                                "KeyError", "IndexError", "StopIteration"])),
                                 lit("bool"))])
    elif k < 0.72:
        bb.append(["raise", name(r.choice(["ValueError", "TypeError", "RuntimeError"]))])
    else:
        bb.append(["ret", r.choice([lit(1), lit(0), lit("s"), NONE, T.NOTIMPL, T.fl(1.5),
                                    ["list", []], iv(2**64)])])
    T.cls(g, "B", body=[g.method("__bool__", "B.__bool__", ["self"], bb)])

    # L: an item whose __len__ returns an int, raises, or returns the wrong type (bool falls
    # back to __len__ when there is no __bool__).
    lb = [["log", "L.__len__"]]
    k = r.random()
    if k < 0.50:
        lb.append(["ret", r.choice([lit(0), lit(1), lit(3), lit(-1), iv(2**63),
                                    iv(2**63 - 1), iv(2**64), iv(2**100)])])
    elif k < 0.72:
        lb.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError"])),
                                 lit("len"))])
    else:
        lb.append(["ret", r.choice([lit("s"), NONE, T.NOTIMPL, T.fl(1.5), ["list", []]])])
    T.cls(g, "L", body=[g.method("__len__", "L.__len__", ["self"], lb)])

    # I: a custom iterator. __iter__ returns self; __next__ ends at once (StopIteration, or
    # a subclass, which PyErr_ExceptionMatches accepts), raises another exception, or yields
    # a truthy item (so any short-circuits on the first __next__).
    ik = r.choice(["stop", "stopsub", "err", "true"])
    ib = [["log", "I.__iter__"], ["ret", name("self")]]
    nb = [["log", "I.__next__"]]
    if ik == "stop":
        nb.append(["raise", name("StopIteration")])
    elif ik == "stopsub":
        T.cls(g, "SI", bases=[name("StopIteration")])
        nb.append(["raise", call(name("SI"))])
    elif ik == "err":
        nb.append(["raise", call(name(r.choice(["ValueError", "KeyError", "TypeError",
                                                "RuntimeError", "LookupError"])), lit("next"))])
    else:
        nb.append(["ret", lit(1)])
    T.cls(g, "I", body=[g.method("__iter__", "I.__iter__", ["self"], ib),
                        g.method("__next__", "I.__next__", ["self"], nb)])

    # S: a __getitem__ sequence. Yields an item for i < n, then raises (IndexError or
    # StopIteration end the sequence iterator; anything else propagates).
    n = r.randrange(0, 4)
    stop = r.choice(["IndexError", "StopIteration", "ValueError", "KeyError", "TypeError"])
    item = r.choice([lit(0), lit(""), NONE, lit(False), T.fl(0.0), ["list", []], lit(1),
                     lit("a"), iv(2**64), iv(-2**64)])
    T.cls(g, "S", body=[g.method("__getitem__", "S.__getitem__", ["self", "i"],
        [["log", "S.__getitem__"],
         ["if", ["cmp", "<", name("i"), lit(n)],
          [["ret", item]],
          [["raise", call(name(stop), lit("end"))]]]])])

    # X: __iter__ raises, or returns something that is not an iterator.
    if r.random() < 0.5:
        xb = [["log", "X.__iter__"],
              ["raise", call(name(r.choice(["ValueError", "KeyError", "TypeError",
                                             "RuntimeError"])), lit("it"))]]
    else:
        xb = [["log", "X.__iter__"],
              ["ret", r.choice([lit(5), NONE, lit("s"), ["list", []], T.fl(1.5)])]]
    T.cls(g, "X", body=[g.method("__iter__", "X.__iter__", ["self"], xb)])

    # N: a non-iterable object (no __iter__, no __getitem__, no __len__).
    T.cls(g, "N", body=[g.method("__repr__", "N.__repr__", ["self"], [["ret", lit("N")]])])

    # --- the probes ---
    args = [
        # empty inputs and builtin containers: every boundary of the loop and the GetIter
        ["list", []], ["tuple", []], lit(""), ["dict", []], ["list", [lit(0)]],
        ["list", [lit(0), lit(0)]], ["list", [lit(1)]], ["list", [lit(0), lit(1)]],
        ["list", [NONE, lit(False), lit(0), lit("")]], ["tuple", [lit(1), lit(0)]],
        lit("a"), lit("ab"), lit(""), ["list", [iv(2**64)]], ["list", [lit(0), iv(2**100)]],
        ["list", [iv(-2**100)]], ["list", [iv(2**64), NONE]], ["list", [T.fl(0.0), T.fl(1.5)]],
        ["dict", [[lit(1), lit(2)]]], ["dict", [[lit(0), lit(2)]]],
        call(name("iter"), ["list", []]), call(name("iter"), ["list", [lit(1)]]),
        call(name("iter"), ["list", [lit(0), lit(0)]]),
        # nested containers: the item's truthiness goes through the length slots
        ["list", [["list", []]]], ["list", [["list", []], ["list", []]]],
        ["list", [["list", [lit(1)]]]], ["list", [["tuple", []]]],
        ["list", [["dict", []]]], ["list", [["dict", [[lit(1), lit(2)]]]]],
        ["list", [["list", [lit(0)]]]],
        # unicode strings and their characters
        lit("\u00e9"), ["list", [lit("\u00e9")]], ["list", [lit("\U0001F600")]],
        ["list", [lit(""), lit("\u00e9")]], ["list", [lit("\u00e9"), lit("")]],
        # objects whose dunders raise or return the wrong type
        call(name("B")), call(name("L")), call(name("I")), call(name("S")),
        call(name("X")), call(name("N")),
        ["list", [call(name("B"))]], ["list", [call(name("L"))]],
        ["list", [call(name("B")), lit(1)]], ["list", [call(name("L")), call(name("B"))]],
        ["list", [call(name("S"))]],
        # non-iterables
        lit(5), NONE, T.fl(1.5), lit(True), iv(2**64),
    ]
    for _ in range(r.randrange(8, 20)):
        k = r.random()
        if k < 0.08:
            g.probe(call(name("any")))                                    # no argument
        elif k < 0.16:
            g.probe(call(name("any"), r.choice(args), r.choice(args)))     # two arguments
        elif k < 0.24:
            g.probe(call(name("any"), kw=[("x", r.choice(args))]))         # a keyword
        elif k < 0.30:
            g.probe(call(name("any"), r.choice(args), r.choice(args),
                         r.choice(args)))                                  # three arguments
        else:
            g.probe(call(name("any"), r.choice(args)))


def gen_case(rng):
    g = T.G(rng)
    fam_any(g)
    return {"mod": "bltin", "fn": "builtin_any", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
