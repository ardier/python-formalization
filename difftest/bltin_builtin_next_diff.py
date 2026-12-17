"""Differential test of `builtin_next` (Python/bltinmodule.c:1761-1793): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

A case is a `typeobj` scenario (difftest/typeobj_diff.py) whose top-level probes of
`next(...)` run the Lean model `PyLean.Bltin.Next.nextCall`; the classes, instances and every
other statement run as `TypeObj.runScenario` runs them. The scenario exercises every boundary
of the C body: the argument-count check `_PyArg_CheckPositional("next", nargs, 1, 2)` (0, 1, 2,
3+ arguments), the `METH_FASTCALL` keyword rejection, the `PyIter_Check` failure (non-iterators,
including class names across the 200-byte cut of `%.200s`), and the `tp_iternext` branch of
:1776-1792 -- a value, exhaustion with no exception (a builtin iterator at its end), a
`StopIteration` or subclass with and without a default, and any other exception, which must
propagate even when a default is given.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name


def iv(n):
    """An int literal, as a bigint when it does not fit a C long."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def vl(n):
    """A value literal for a `__next__` result or a default: None, bool, str or int."""
    if n is None:
        return NONE
    if isinstance(n, str):
        return lit(n)
    return iv(n)


# Values a `__next__` returns and defaults can take: ints at the boundaries, bools, strs
# (including multi-byte), None, and huge ints.
RETS = [0, 1, -1, 2, 7, True, False, "", "s", "ab", "\u00e9", "\U0001F600", None,
        2**31 - 1, 2**31, 2**63 - 1, 2**63, 2**64, 2**100, -2**63, -2**64, -2**100]

# Exception classes a `__next__` raises that are not StopIteration (and so must propagate
# even when a default is given).
EXCS = ["ValueError", "TypeError", "KeyError", "IndexError", "RuntimeError", "AttributeError",
        "ZeroDivisionError", "OSError"]


def fam_next(g):
    r = g.rng
    # SI: a StopIteration subclass, so PyErr_ExceptionMatches(StopIteration) is true for it and
    # next(SI-iterator, default) returns the default while next(SI-iterator) propagates it.
    T.cls(g, "SI", ["StopIteration"])
    # Iterator classes, each with a fixed __next__ behaviour.
    ret1 = vl(r.choice(RETS))
    T.cls(g, "N1", body=[g.method("__next__", "N1.__next__", ["self"],
                                  [["log", "N1.__next__"], ["ret", ret1]])])
    T.cls(g, "N2", body=[g.method("__next__", "N2.__next__", ["self"],
                                  [["log", "N2.__next__"], ["raise", name("StopIteration")]])])
    T.cls(g, "N3", body=[g.method("__next__", "N3.__next__", ["self"],
                                  [["log", "N3.__next__"],
                                   ["raise", call(name("SI"), lit("sub"))]])])
    exc = r.choice(EXCS)
    T.cls(g, "N4", body=[g.method("__next__", "N4.__next__", ["self"],
                                  [["log", "N4.__next__"],
                                   ["raise", call(name(exc), lit("boom"))]])])
    # A class with no __next__: not an iterator. Its name may cross the 200-byte cut of %.200s.
    plain = r.choice(["Plain", "Plain2", "NotAnIter"] + T.LONG_CLASS_NAMES)
    T.cls(g, plain)
    # Instances of the iterator classes and of the plain class.
    subjects = []
    for cn in ["N1", "N2", "N3", "N4"]:
        v = "o" + cn
        g.main.append(["probes", g.next_tag(), [["assign", v, call(name(cn))]]])
        subjects.append(name(v))
    g.main.append(["probes", g.next_tag(), [["assign", "op", call(name(plain))]]])
    subjects.append(name("op"))
    # Builtin iterators: a list iterator with items and an empty one (exhausted at once), a str
    # iterator, a tuple iterator. Their tp_iternext is a C function that returns NULL with no
    # exception at the end, the other exhaustion path.
    li = ["assign", "li", call(name("iter"), ["list", [lit(1), lit(2), lit(3)]])]
    le = ["assign", "le", call(name("iter"), ["list", []])]
    sti = ["assign", "sti", call(name("iter"), lit("ab"))]
    ti = ["assign", "ti", call(name("iter"), ["tuple", [lit(1), lit(2)]])]
    g.main.append(["probes", g.next_tag(), [li, le, sti, ti]])
    subjects += [name("li"), name("le"), name("sti"), name("ti")]
    # Non-iterators: ints, strs, None, a list, a tuple, a dict, a bool, a huge int.
    nonit = [lit(5), lit("abc"), NONE, ["list", [lit(1), lit(2)]], ["tuple", []],
             ["dict", []], lit(True), iv(2**64), name(plain)]
    # Probe next(...) at every argument-count boundary, with keywords, on iterators and on
    # non-iterators.
    for _ in range(r.randrange(8, 20)):
        k = r.random()
        if k < 0.08:
            g.probe(call(name("next")))                                   # 0 arguments
        elif k < 0.16:
            a = r.choice(subjects + nonit)
            g.probe(call(name("next"), a, a, a))                           # 3 arguments
        elif k < 0.22:
            a = r.choice(subjects + nonit)
            g.probe(call(name("next"), a, a, a, a))                         # 4 arguments
        elif k < 0.32:
            a = r.choice(subjects + nonit)
            g.probe(call(name("next"), a, kw=[("x", lit(1))]))              # a keyword
        elif k < 0.38:
            g.probe(call(name("next"), kw=[("x", lit(1))]))                 # keyword, no positional
        elif k < 0.70:
            a = r.choice(subjects * 2 + nonit)
            g.probe(call(name("next"), a))                                   # 1 argument
        else:
            a = r.choice(subjects * 2 + nonit)
            d = vl(r.choice(RETS)) if r.random() < 0.7 else r.choice(nonit)
            g.probe(call(name("next"), a, d))                                # 1 argument + default


def gen_case(rng):
    g = T.G(rng)
    fam_next(g)
    return {"mod": "bltin", "fn": "builtin_next", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
