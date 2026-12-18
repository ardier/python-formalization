"""Differential test of `filter_reduce` (Python/bltinmodule.c:688-692): the Lean model vs CPython 3.15.2.

`filter_reduce` is the `__reduce__` of the `filter` type. Its body (:690-691) casts `self` to a
`filterobject` and returns `Py_BuildValue("O(OO)", Py_TYPE(lz), lz->func, lz->it)` -- the 2-tuple
`(type, (func, it))` the pickle protocol rebuilds via `type(func, it)`. The body is branch-free and
never raises; the only work around it is the `filter_new` step that supplies `lz->it =
PyObject_GetIter(seq)`, whose failures (a non-iterable `seq`, a raising or wrong-typed `__iter__`)
propagate out of the probe.

Each case is a `typeobj` scenario that defines `filter_reduce(func, seq)` returning
`filter(func, seq).__reduce__()` and probes it with edge-heavy `func` and `seq`. On the Python side
the probe runs the real `filter(...).__reduce__()`; on the Lean side the `filter_reduce` probes run
the model (which supplies `it = pyGetIter(seq)` and `Py_TYPE(lz) = filter`). The traces are compared
line by line.

Usage: python3 difftest/bltin_filter_reduce_diff.py [--cases N] [--seed S]
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name


def _iv(n):
    """An int literal, as a bigint when it does not fit the model's C-long range."""
    return lit(n) if abs(n) < 2**31 else lit(["bigint", str(n)])


def _item(rng):
    """A list/tuple/dict value: an edge value (0, +-1, huge ints, empties, wrong types)."""
    return rng.choice([lit(0), lit(1), lit(-1), lit(2), lit("s"), lit(""), lit(True), NONE,
                       ["tuple", []], _iv(2**63), _iv(-2**63), _iv(2**64), _iv(-2**64)])


def _key(rng):
    """A dict key: hashable, so the dict is well-formed."""
    return rng.choice([lit(0), lit(1), lit(-1), lit("s"), lit(""), lit(True), lit("k")])


def _seq(rng):
    """A sequence to filter: list, tuple, dict or str, empty or not. These are the sequence types
    the model's `pyGetIter` supplies an iterator for (list_iterator, tuple_iterator,
    dict_keyiterator, str_ascii_iterator / str_iterator)."""
    k = rng.random()
    if k < 0.32:
        return ["list", [_item(rng) for _ in range(rng.randrange(0, 5))]]
    if k < 0.55:
        return ["tuple", [_item(rng) for _ in range(rng.randrange(0, 5))]]
    if k < 0.75:
        return ["dict", [[_key(rng), _item(rng)] for _ in range(rng.randrange(0, 4))]]
    return lit(rng.choice(["", "a", "abc", "é", "aé", "\U0001F600", "xy",
                           "q" * rng.randrange(6)]))


def _func(rng):
    """The test passed to filter: None, a type, a builtin, a user function, a literal, a
    container or a huge int. `filter_reduce` returns it unchanged, so every type is a case."""
    return rng.choice([NONE, name("bool"), name("abs"), name("len"), name("f"),
                       lit(0), lit(1), lit("s"), lit(True), _iv(2**64), _iv(-2**64),
                       ["list", []], ["tuple", []], NONE])


def gen_case(rng):
    g = T.G(rng)
    # The probe target: filter_reduce(func, seq) -> filter(func, seq).__reduce__().
    g.main.append(g.method("filter_reduce", "filter_reduce", ["func", "seq"],
        [["ret", call(attr(call(name("filter"), name("func"), name("seq")), "__reduce__"))]]))
    # A user function, for func variation (rendered <function f>).
    g.main.append(g.method("f", "f", ["x"], [["ret", name("x")]]))

    seqs = [_seq(rng) for _ in range(rng.randrange(2, 5))]
    # A non-iterable seq: PyObject_GetIter raises TypeError on both sides.
    if rng.random() < 0.5:
        seqs.append(rng.choice([lit(5), NONE, lit(True), _iv(2**64)]))
    # An iterator passed as the seq: PyObject_GetIter returns it unchanged.
    if rng.random() < 0.3:
        seqs.append(call(name("iter"), _seq(rng)))
    # A user-defined object whose __iter__ decides the outcome.
    k = rng.random()
    if k < 0.14:
        # A normal iterable: __iter__ returns an iterator.
        T.cls(g, "S", body=[g.method("__iter__", "S.__iter__", ["self"],
            [["log", "S.__iter__"],
             ["ret", call(name("iter"), ["list", [_item(rng) for _ in range(rng.randrange(0, 3))]])]])])
        g.main.append(["assign", "s", call(name("S"))])
        seqs.append(name("s"))
    elif k < 0.24:
        # A raising __iter__: the exception propagates out of the probe.
        T.cls(g, "R", body=[g.method("__iter__", "R.__iter__", ["self"],
            [["log", "R.__iter__"], ["raise", call(name(g.exc()), lit("iter fail"))]])])
        g.main.append(["assign", "r", call(name("R"))])
        seqs.append(name("r"))
    elif k < 0.34:
        # An __iter__ that returns a non-iterator: PyObject_GetIter raises TypeError.
        T.cls(g, "B", body=[g.method("__iter__", "B.__iter__", ["self"],
            [["log", "B.__iter__"],
             ["ret", rng.choice([lit(5), NONE, lit("s"), ["tuple", []]])]])])
        g.main.append(["assign", "b", call(name("B"))])
        seqs.append(name("b"))

    for _ in range(rng.randrange(2, 8)):
        g.probe(call(name("filter_reduce"), _func(rng), rng.choice(seqs)))
    return {"mod": "bltin", "fn": "filter_reduce", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
