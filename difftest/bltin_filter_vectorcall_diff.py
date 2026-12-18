"""Differential test of `filter_vectorcall` (Python/bltinmodule.c:601-630): the Lean model vs CPython 3.15.2.

Usage: python3 difftest/bltin_filter_vectorcall_diff.py [--cases N] [--seed S]

`filter_vectorcall` is the `tp_vectorcall` of the `filter` type. A `typeobj` scenario whose
top-level probes of `filter(...)` run the Lean model; the classes, instances and every other
statement run as `TypeObj.runScenario` runs them. The cases are edge-heavy over the body's
branches: the `_PyArg_NoKwnames` refusal (keywords present/absent, before the arity check),
the `_PyArg_CheckPositional("filter", nargs, 2, 2)` count (0, 1, 2, 3, 4 arguments), and
`PyObject_GetIter(args[1])` (built-in iterables incl. the empty ones, non-iterables, and
`__iter__` that raises, returns a non-iterator, or returns an iterator). `args[0]` is never
checked for callability at construction, so it ranges over callables and non-callables.
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

warnings.simplefilter("ignore", DeprecationWarning)


def fam_filter(g):
    """filter: the argument-count and keyword boundaries, and PyObject_GetIter's branches."""
    r = g.rng
    # R: __iter__ raises (an exception of a random class, with or without a message).
    rb = [["log", "R.__iter__"]]
    if r.random() < 0.7:
        rb.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError"])),
                                 lit("iter"))])
    else:
        rb.append(["raise", name(r.choice(["ValueError", "TypeError"]))])
    T.cls(g, "R", body=[g.method("__iter__", "R.__iter__", ["self"], rb)])
    # B: __iter__ returns a non-iterator (int, str, None, bool): the "must return an iterator"
    # TypeError.
    bb = [["log", "B.__iter__"],
          ["ret", r.choice([lit(5), lit("s"), NONE, lit(True), lit(0), lit(-1)])]]
    T.cls(g, "B", body=[g.method("__iter__", "B.__iter__", ["self"], bb)])
    # I: __iter__ returns self, a valid iterator (has __next__); filter stores it without
    # advancing it, so __next__ is never reached by the construction.
    ib = [["log", "I.__iter__"], ["ret", name("self")]]
    nb = [["log", "I.__next__"], ["raise", name("StopIteration")]]
    T.cls(g, "I", body=[g.method("__iter__", "I.__iter__", ["self"], ib),
                        g.method("__next__", "I.__next__", ["self"], nb)])
    # One instance of each, bound to a name.
    insts = []
    for cn in ("R", "B", "I"):
        v = "i" + cn
        g.probes(["assign", v, call(name(cn))])
        insts.append(name(v))
    # A huge int, in the framework's "bigint" literal form (a decimal string, which the
    # Python side renders as a bare integer literal and the model reads with toInt?):
    # filter does no arithmetic, so as a sequence it only exercises the not-iterable
    # TypeError, and as the first argument it is stored unchecked.
    huge = lit(["bigint", str(2**100)])
    # Sequences: the three instances, non-iterables, and built-in iterables (incl. empty).
    seqs = insts + [lit(5), NONE, lit(-1), lit("abc"), lit(""), huge,
                    ["list", [lit(1), lit(2)]], ["list", []],
                    ["tuple", [lit(1)]], ["tuple", []],
                    ["dict", [[lit(1), lit(2)]]], ["dict", []]]
    # First arguments: callables and non-callables (filter never checks callability here).
    funcs = [name("abs"), name("len"), name("bool"), lit(5), NONE, lit("f"), lit(0), huge]
    for _ in range(r.randrange(5, 14)):
        k = r.random()
        if k < 0.10:
            args = []                                                # filter()
        elif k < 0.20:
            args = [r.choice(funcs)]                                 # filter(x)
        elif k < 0.80:
            args = [r.choice(funcs), r.choice(seqs)]                 # filter(f, s)
        elif k < 0.95:
            args = [r.choice(funcs), r.choice(seqs), r.choice(funcs + seqs)]   # filter(f, s, x)
        else:
            args = [r.choice(funcs), r.choice(seqs),
                    r.choice(funcs), r.choice(seqs)]                 # filter(f, s, x, y)
        kw = []
        if r.random() < 0.22:
            kw.append((r.choice(["x", "key", "y", "func", "seq"]),
                       r.choice([lit(1), NONE, name("abs")])))
        if r.random() < 0.06:
            kw.append((r.choice(["z", "w"]), lit(2)))
        g.probe(call(name("filter"), *args, kw=kw))


def gen_case(rng):
    g = T.G(rng)
    fam_filter(g)
    return {"mod": "bltin", "fn": "filter_vectorcall", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
