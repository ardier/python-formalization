"""Differential test of `filter_new` (Python/bltinmodule.c:569-598): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

A case is a `typeobj` scenario (difftest/typeobj_diff.py) whose top-level probes of
`filter(...)` run the Lean model `PyLean.Bltin.FilterNew.filterNew` -- the `tp_new` of the
`filter` type -- while the classes, instances and every other statement run as
`TypeObj.runScenario` runs them. `run_python` renders the same scenario as Python source and
execs it, so both sides produce the trace of `_log` events and probe outcomes.

Edge-heavy, covering every reachable boundary of the C body:
* the `_PyArg_NoKeywords` boundary (:575-577): calls with no keywords, with one keyword and
  with several, at 0, 1 and 2 positional arguments (any keyword is refused first);
* the `PyArg_UnpackTuple(args, "filter", 2, 2, ...)` boundary (:579-580): 0, 1, 2, 3 and 4
  positional arguments;
* the `PyObject_GetIter(seq)` boundary (:583-585): empty and non-empty list, tuple, str,
  dict; unicode strings; huge ints; iterables by `__iter__` returning self, raising, or
  returning a non-iterator (int, str, None, list, bool, NotImplemented); `__getitem__`-only
  sequences; objects with neither dunder; classes (not iterable); and a long class name
  crossing the `%.200s` cut of the not-iterable message;
* the func position (:594): a callable, `None`, a class, an instance, and values that are
  not callable at all -- `filter_new` never checks callability, so `filter(1, [1, 2])`
  constructs a filter object.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, call, lit, name


def iv(n):
    """An int literal: the bigint form beyond C long, so the JSON stays exact."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_filter_new(g):
    """filter_new: the keyword refusal, the 2..2 arity, PyObject_GetIter of the second
    argument over every kind of iterable (and non-iterable), and a func that is never
    checked for callability."""
    r = g.rng

    # It: a valid iterator -- __iter__ returns self and __next__ is present, so the
    # pyIterCheck of PyObject_GetIter passes.
    T.cls(g, "It", (), [
        g.method("__iter__", "It.__iter__", ["s"], [["log", "It.__iter__"], ["ret", name("s")]]),
        g.method("__next__", "It.__next__", ["s"],
                 [["log", "It.__next__"], ["raise", name("StopIteration")]]),
    ])
    # Raises: __iter__ raises; the exception must propagate out of filter(...).
    exc = r.choice(["ValueError", "TypeError", "RuntimeError", "KeyError", "StopIteration"])
    T.cls(g, "Raises", (), [
        g.method("__iter__", "Raises.__iter__", ["s"],
                 [["log", "Raises.__iter__"], ["raise", call(name(exc), lit("iter"))]]),
    ])
    # Wrong: __iter__ returns something that is not an iterator.
    wrongret = r.choice([lit(5), lit("s"), NONE, ["list", [lit(1)]], NOTIMPL, lit(True),
                         ["tuple", []], T.fl(1.5)])
    T.cls(g, "Wrong", (), [
        g.method("__iter__", "Wrong.__iter__", ["s"],
                 [["log", "Wrong.__iter__"], ["ret", wrongret]]),
    ])
    # GI: a sequence by __getitem__ only -- PyObject_GetIter takes the sequence path.
    T.cls(g, "GI", (), [
        g.method("__getitem__", "GI.__getitem__", ["s", "i"],
                 [["log", "GI.__getitem__"],
                  ["if", ["cmp", ">=", name("i"), lit(2)],
                   [["raise", name(r.choice(["IndexError", "StopIteration"]))]],
                   [["ret", name("i")]]]]),
    ])
    # NoIter: neither __iter__ nor __getitem__ -- not iterable.
    T.cls(g, "NoIter", (), None)
    # A long-named non-iterable, crossing the %.200s cut of the not-iterable message.
    longname = r.choice(T.LONG_CLASS_NAMES)
    T.cls(g, longname, (), None)

    # kf: a callable for the func position (never called by filter_new itself).
    g.main.append(g.method("kf", "kf", ["x"], [["log", "kf"], ["ret", name("x")]]))

    # Instances of the iterator-ish classes.
    for c in ["It", "Raises", "Wrong", "GI", "NoIter"]:
        g.main.append(["probes", g.next_tag(), [["assign", "o" + c, call(name(c))]]])

    funcs = [name("kf"), name("abs"), name("len"), name("isinstance"), NONE, lit(1), lit("s"),
             iv(2**70), iv(-2**70), name("It"), name("NoIter"), call(name("It"))]
    seqs = [["list", []], ["list", [lit(1), lit(2), lit(3)]], ["tuple", []], ["tuple", [lit(1)]],
            lit(""), lit("abc"), lit("\u00e9\U0001F600"), ["dict", []], ["dict", [[lit(1), lit(2)]]],
            NONE, lit(0), lit(5), lit(True), lit(False), iv(2**64), iv(-2**70), T.fl(1.5),
            name("oIt"), name("oRaises"), name("oWrong"), name("oGI"), name("oNoIter"),
            call(name("It")), call(name("GI")), call(name("NoIter")),
            name(longname), call(name(longname)), name("It"), name("int")]

    for _ in range(r.randrange(4, 12)):
        f = r.choice(funcs)
        s = r.choice(seqs)
        k = r.random()
        if k < 0.12:
            # the PyArg_UnpackTuple boundary: 0, 1, 3 or 4 positional arguments
            n = r.choice([0, 1, 3, 4])
            args = [r.choice(funcs + seqs) for _ in range(n)]
            g.probe(call(name("filter"), *args))
        elif k < 0.28:
            # the _PyArg_NoKeywords boundary: keywords at 0, 1 or 2 positional arguments
            nargs = r.choice([0, 1, 2])
            args = [r.choice(funcs + seqs) for _ in range(nargs)]
            kw = [(r.choice(["x", "key", "func", "seq", "iterable"]), r.choice([lit(1), NONE, s]))]
            if r.random() < 0.3:
                kw.append((r.choice(["y", "z", "default"]), lit(2)))
            g.probe(call(name("filter"), *args, kw=kw))
        else:
            g.probe(call(name("filter"), f, s))


def gen_case(rng):
    g = T.G(rng)
    fam_filter_new(g)
    return {"mod": "bltin", "fn": "filter_new", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
