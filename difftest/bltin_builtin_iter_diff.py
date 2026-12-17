"""Differential test of `builtin_iter` (Python/bltinmodule.c:1898-1914): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

A "typeobj" scenario (the object model of lean/PyLean/TypeObj) whose top-level probes of
`iter(...)` run the row's `Bltin.Iter.iterCall`; the classes, instances and every other
statement run as `TypeObj.runScenario` runs them. The probes hit every boundary of the C
body: the `_PyArg_CheckPositional("iter", nargs, 1, 2)` count check at 0, 1, 2 and 3+
arguments, the METH_FASTCALL keyword refusal, the one-argument `PyObject_GetIter` (iterables
of every builtin kind, objects whose `__iter__` returns self / a non-iterator / raises / is
None, `__getitem__`-only sequences, non-iterables, classes and builtins), and the two-argument
`PyCallable_Check` + `PyCallIter_New` (callables of every kind -- functions, builtins, classes,
instances with `__call__`, instances with `__call__ = None` -- against non-callables, with
sentinels up to huge ints). The two-argument result is a fresh `callable_iterator`; only the
`iter(...)` call itself is probed (its canonical form is `<callable_iterator>`), never the
iterator object, whose iteration belongs to the library's `Bytecode.IterObj`, not this body.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name


def iv(n):
    """An int literal, as a bigint above the 2**31 boundary (the difftest's huge-int form)."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


# Classes whose special methods drive the two branches of the body and PyObject_GetIter.
ITER_CLASSES = ["ItSelf", "ItBad", "ItInt", "ItRaise", "ItNone", "Seq", "Call", "CallNone",
                "Plain"]


def fam_iter(g):
    r = g.rng

    # ItSelf: __iter__ returns self and __next__ stops -- the object is its own iterator.
    T.cls(g, "ItSelf", body=[
        g.method("__iter__", "ItSelf.__iter__", ["self"],
                 [["log", "ItSelf.__iter__"], ["ret", name("self")]]),
        g.method("__next__", "ItSelf.__next__", ["self"],
                 [["log", "ItSelf.__next__"], ["raise", name("StopIteration")]]),
    ])
    # ItBad: __iter__ returns self but there is no __next__ -- not an iterator.
    T.cls(g, "ItBad", body=[
        g.method("__iter__", "ItBad.__iter__", ["self"],
                 [["log", "ItBad.__iter__"], ["ret", name("self")]]),
    ])
    # ItInt: __iter__ returns an int -- not an iterator.
    T.cls(g, "ItInt", body=[
        g.method("__iter__", "ItInt.__iter__", ["self"],
                 [["log", "ItInt.__iter__"], ["ret", lit(5)]]),
    ])
    # ItRaise: __iter__ raises -- the exception propagates out of PyObject_GetIter.
    T.cls(g, "ItRaise", body=[
        g.method("__iter__", "ItRaise.__iter__", ["self"],
                 [["log", "ItRaise.__iter__"],
                  ["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                                "KeyError"])), lit("iter"))]]),
    ])
    # ItNone: __iter__ = None -- tp_iter is NULL, so not iterable (no __getitem__ either).
    T.cls(g, "ItNone", body=[["assign", "__iter__", NONE]])
    # Seq: __getitem__ only -- PyObject_GetIter falls back to the sequence protocol.
    T.cls(g, "Seq", body=[
        g.method("__getitem__", "Seq.__getitem__", ["self", "i"],
                 [["log", "Seq.__getitem__"],
                  ["if", ["cmp", "<", name("i"), lit(3)],
                   [["ret", name("i")]],
                   [["raise", name("IndexError")]]]]),
    ])
    # Call: __call__ -- a callable instance.
    T.cls(g, "Call", body=[
        g.method("__call__", "Call.__call__", ["self"],
                 [["log", "Call.__call__"], ["ret", lit(1)]]),
    ])
    # CallNone: __call__ = None -- tp_call is still set, so PyCallable_Check is still true.
    T.cls(g, "CallNone", body=[["assign", "__call__", NONE]])
    # Plain: neither iterable nor callable.
    T.cls(g, "Plain", body=None)

    inst = {}
    for c in ITER_CLASSES:
        v = "o" + c
        g.main.append(["probes", g.next_tag(), [["assign", v, call(name(c))]]])
        inst[c] = name(v)

    # A user function (callable, not iterable).
    g.main.append(g.method("kf", "kf", ["x"], [["log", "kf"], ["ret", name("x")]]))

    # One-argument values: iterables, non-iterables, and __iter__ failure paths.
    iterables = [
        ["list", [lit(1), lit(2), lit(3)]], ["list", []],
        ["tuple", [lit(1), lit("a")]], ["tuple", []],
        lit("ab"), lit(""), lit("a\u00e9\U0001F600"),           # ascii and non-ascii str
        ["dict", [[lit(1), lit(2)]]], ["dict", []],
        inst["ItSelf"], inst["Seq"],
    ]
    non_iterables = [
        lit(0), lit(1), lit(-1), lit(True), lit(False), NONE, T.fl(1.5), T.fl(-0.0),
        iv(2**64), iv(-2**70), iv(2**100),
        lit("s"), ["list", [lit(1)]], ["tuple", []], ["dict", []],
        inst["Plain"], inst["ItNone"], inst["Call"],
        name("ItSelf"), name("Plain"),                          # classes: 'type' not iterable
        name("len"), name("kf"),                                 # builtin / function
    ]
    raising = [inst["ItRaise"], inst["ItBad"], inst["ItInt"]]

    # Two-argument callables and non-callables, and sentinels (incl. huge ints). Only names the
    # model's `builtins` provides resolve on both sides (no `print`); types and builtin functions
    # are callable, and so are instances with `__call__` (even `__call__ = None`, whose tp_call
    # the slot machinery still sets).
    callables = [name("kf"), name("len"), name("abs"), name("repr"), name("divmod"),
                 name("int"), name("str"), name("list"),
                 name("ItSelf"), name("Call"), name("CallNone"), name("Plain"),
                 inst["Call"], inst["CallNone"]]
    non_callables = [lit(0), lit(1), lit(-1), lit(True), NONE, lit("s"), lit(""),
                     ["list", [lit(1)]], ["tuple", []], ["dict", []],
                     T.fl(1.5), iv(2**64), iv(-2**70),
                     inst["Plain"], inst["ItNone"], inst["Seq"], inst["ItSelf"]]
    sentinels = [lit(0), lit(1), lit(-1), lit(True), NONE, lit("s"), lit(""),
                 iv(2**31), iv(2**64), iv(-2**70), iv(2**100), T.fl(1.5)]

    def one_arg():
        k = r.random()
        if k < 0.45:
            return [r.choice(iterables)]
        if k < 0.80:
            return [r.choice(non_iterables)]
        return [r.choice(raising)]

    def two_args():
        if r.random() < 0.5:
            return [r.choice(callables), r.choice(sentinels)]
        return [r.choice(non_callables), r.choice(sentinels)]

    for _ in range(r.randrange(6, 16)):
        k = r.random()
        if k < 0.06:                                   # iter() -- no argument
            g.probe(call(name("iter")))
        elif k < 0.46:                                 # iter(v)
            g.probe(call(name("iter"), *one_arg()))
        elif k < 0.78:                                 # iter(v, w)
            g.probe(call(name("iter"), *two_args()))
        elif k < 0.88:                                 # iter(a, b, c, ...) -- three or more
            n = r.randrange(3, 6)
            g.probe(call(name("iter"), *[r.choice(non_iterables + callables)
                                          for _ in range(n)]))
        else:                                          # a keyword: refused before the body
            kw = [(r.choice(["x", "it", "kw", "next"]), r.choice(sentinels))]
            if r.random() < 0.3:
                kw.append((r.choice(["y", "zz"]), lit(1)))
            kr = r.random()
            args = [] if kr < 0.2 else (one_arg() if kr < 0.6 else two_args())
            g.probe(call(name("iter"), *args, kw=kw))


def gen_case(rng):
    g = T.G(rng)
    fam_iter(g)
    return {"mod": "bltin", "fn": "builtin_iter", "codes": g.codes, "main": g.main}


def run_python(c):
    return T.run_python(dict(c, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)