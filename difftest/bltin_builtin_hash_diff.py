"""Differential test of `builtin_hash` (Python/bltinmodule.c:1864-1873): the Lean model vs
CPython 3.15.2.

Usage: python3 difftest/bltin_builtin_hash_diff.py [--cases N] [--seed S]

The C body is one `PyObject_Hash` and one `PyLong_FromSsize_t`, so a case is a `typeobj`
scenario (`typeobj_diff.py`) whose top-level probes of `hash(...)` run
`PyLean.Bltin.Hash.builtinHash`; classes, instances and every other statement run as the model
runs them.

* ints at every boundary of `long_hash` and `Py_ssize_t`: 0, +-1 (the `-1 -> -2` mapping), the
  2**61 - 1 modulus, 2**63, 2**64, 10**30, negative twins; bools; `int` subclasses;
* None and finite floats, 0.0 and -0.0 included (a NaN hashes by address in CPython, so it is not
  a function of the value and is left out);
* tuples of those, nested and empty, and tuples holding an unhashable item or an instance whose
  `__hash__` raises or returns an int (the item's hash is part of the tuple hash);
* a class with `__hash__` returning -1, a huge int, a bool, a non-int, None, a float or `self`,
  raising an exception, inherited by a subclass, set to None, or missing while `__eq__` is
  defined (all the unhashable cases), and the unhashable builtins list and dict and a list
  subclass; their TypeError names the type, with class names across the 200-byte cut of
  "%.200s";
* the `METH_O` wrapper: no argument, two and three arguments, and keyword arguments.

Left out because CPython's answer is not a function of the value or the library does not model
it: str and bytes (the hash is randomised per process), plain instances (hashed by address),
frozensets, ranges, slices, complex, and NaN.
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

warnings.simplefilter("ignore")


def iv(n):
    """An int literal: a small int, or a `bigint` source text."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


INTS = [0, 1, -1, 2, -2, 7, 127, 128, 255, 256, 2**30, 2**31 - 1, 2**31,
        2**61 - 2, 2**61 - 1, 2**61, 2**62, 2**63 - 2, 2**63 - 1, 2**63, 2**64,
        -2**61, -2**61 - 1, -2**63, -2**63 - 1, -2**64, 10**30, -10**30]

# `hash(-1)` is the only hash CPython normalises; these are its neighbours.
HASH_RETS = INTS + [2**100, -2**100]

FLOATS = [0.0, -0.0, 1.0, -1.0, 1.5, -1.5, 0.5, 0.1, 2.5, -2.5, 1e308, -1e308,
          5e-324, 2.0**53, 2.0**53 + 2, 123.456]

# Values a `__hash__` may return that are not ints: CPython's TypeError.
NONINTS = [NONE, lit("s"), lit(""), T.fl(1.5), ["tuple", []], ["list", [lit(1)]],
           ["dict", [[lit(1), lit(2)]]]]

EXCS = ["ValueError", "TypeError", "KeyError", "StopIteration", "RuntimeError"]

UNHASHABLE = [["list", []], ["list", [lit(1), lit(2)]], ["dict", []],
              ["dict", [[lit(1), lit(2)]]]]


def value(rng, depth=2):
    """A hashable value whose hash CPython computes from the value alone."""
    k = rng.random()
    if depth > 0 and k < 0.28:
        n = rng.choice([0, 0, 1, 1, 2, 3, 4])
        return ["tuple", [value(rng, depth - 1) for _ in range(n)]]
    if k < 0.62:
        return iv(rng.choice(INTS))
    if k < 0.72:
        return rng.choice([lit(True), lit(False)])
    if k < 0.82:
        return NONE
    return T.fl(rng.choice(FLOATS))


def hash_method(g, cn, ret=None, exc=None):
    """`__hash__` of class `cn`: log, then return `ret` or raise `exc`."""
    q = f"{cn}.__hash__"
    body = [["log", q]]
    if exc is not None:
        body.append(["raise", call(name(exc), lit("boom"))])
    else:
        body.append(["ret", ret])
    return g.method("__hash__", q, ["self"], body)


def make_class(g, cn, bases=(), body=None):
    T.cls(g, cn, bases=bases, body=body or [["assign", "zz", lit(1)]])


def instance(g, cn, *args):
    """Assign a fresh instance of `cn` to a name and return that name."""
    v = "o" + str(len(g.main))
    g.main.append(["probes", g.next_tag(), [["assign", v, call(name(cn), *args)]]])
    return name(v)


def fam_hash(g):
    r = g.rng
    objs = []
    prev = None
    # Classes with a __hash__: int-valued at the boundaries, non-int, raising, None, absent with
    # __eq__ (which makes CPython set __hash__ = None), inherited.
    for i in range(r.randrange(1, 4)):
        cn = ["H", "K", "M"][i]
        body = []
        kind = r.random()
        if kind < 0.50:
            body.append(hash_method(g, cn, ret=iv(r.choice(HASH_RETS))))
        elif kind < 0.60:
            body.append(hash_method(g, cn, ret=r.choice([lit(True), lit(False)])))
        elif kind < 0.72:
            body.append(hash_method(g, cn, ret=r.choice(NONINTS)))
        elif kind < 0.82:
            body.append(hash_method(g, cn, exc=r.choice(EXCS)))
        elif kind < 0.88:
            body.append(["assign", "__hash__", NONE])
        else:
            body.append(g.method("__eq__", f"{cn}.__eq__", ["self", "o"],
                                 [["log", f"{cn}.__eq__"], ["ret", lit(True)]]))
        bases = [prev] if prev is not None and r.random() < 0.5 else []
        make_class(g, cn, bases=bases, body=body)
        prev = cn
        objs.append(instance(g, cn))

    # A long class name, unhashable, so the TypeError crosses the "%.200s" cut.
    if r.random() < 0.25:
        cn = r.choice(T.LONG_CLASS_NAMES)
        make_class(g, cn, body=[["assign", "__hash__", NONE]])
        objs.append(instance(g, cn))

    # An int subclass: hash is long_hash of the value.
    if r.random() < 0.3:
        make_class(g, "I", bases=["int"])
        objs.append(instance(g, "I", iv(r.choice(INTS))))

    # A list subclass: unhashable, and the message names the subclass.
    if r.random() < 0.2:
        make_class(g, "L", bases=["list"])
        objs.append(instance(g, "L"))

    pool = objs + UNHASHABLE
    for _ in range(r.randrange(3, 9)):
        k = r.random()
        if k < 0.42:
            g.probe(call(name("hash"), r.choice(pool)))
        elif k < 0.66:
            g.probe(call(name("hash"), value(r)))
        elif k < 0.72:
            # A tuple holding an instance or an unhashable item: the item's hash decides.
            item = r.choice(pool) if r.random() < 0.6 else r.choice(UNHASHABLE)
            g.probe(call(name("hash"), ["tuple", [value(r, 1), item]]))
        elif k < 0.78:
            g.probe(call(name("hash"), ["tuple", [r.choice(objs)]] if objs else value(r)))
        elif k < 0.84:
            g.probe(call(name("hash")))
        elif k < 0.90:
            g.probe(call(name("hash"), value(r), value(r)))
        elif k < 0.94:
            g.probe(call(name("hash"), value(r), value(r), value(r)))
        elif k < 0.98:
            g.probe(call(name("hash"), value(r), kw=[("x", value(r))]))
        else:
            g.probe(call(name("hash"), kw=[("obj", value(r))]))


def gen_case(rng):
    g = T.G(rng)
    fam_hash(g)
    return {"mod": "bltin", "fn": "builtin_hash", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
