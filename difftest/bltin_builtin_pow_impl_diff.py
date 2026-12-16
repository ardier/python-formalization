"""Differential test of `builtin_pow_impl` (Python/bltinmodule.c:2291-2296): the Lean model vs
CPython 3.15.2.

Usage: python3 difftest/bltin_builtin_pow_impl_diff.py [--cases N] [--seed S]

`pow(base, exp[, mod])` is a `typeobj` scenario (`typeobj_diff.py`) in which every top-level
probe of `pow(...)` runs the Lean model (`Bltin.PowImpl.powModel`, the clinic wrapper plus
`PyNumber_Power`) and every other statement runs as `TypeObj.runScenario` runs it.

Edge-heavy by construction:

* exact ints: 0, +-1, bools, int subclasses, huge ints, and exponents at both boundaries of
  `long_pow`'s branches (0, 9999, 10000, -1, -2); moduli 0 (ValueError), +-1, huge and
  negative (the remainder takes the sign of the modulus);
* floats (including -0.0), int/float mixes, and a float third argument (the "3rd argument not
  allowed unless all arguments are integers" TypeError);
* objects whose `__pow__`/`__rpow__` raise, return `NotImplemented`, return the wrong type,
  return the modulus, or have the wrong arity, on either side and as the modulus, with a
  proper-subclass right operand;
* unorderable/unsupported types (str, tuple, list, dict, None) with two and three arguments;
* the clinic wrapper: 2 and 3 positional arguments, every parameter by keyword in several
  orders, a mixture of positions and keywords, too many arguments, missing `base`/`exp`,
  duplicated parameters and unknown keywords.

The runner needs 0 mismatches. Two of the library's `long_pow` cases are left out because its
model (TypeObj/Protocol.lean `longPow`) has no answer for them: an exponent above 10000 (a
`gap%`) and a negative exponent with a modulus (also a `gap%`; CPython returns the modular
inverse, or raises ValueError when the base is not invertible).
Float results are only generated for integer-valued exponents, where the model's `cpowRounded`
stand-in for `pow(3)` is exact; a float overflowing to infinity is left out too.
"""

import math

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, call, lit, name

I_EDGES = [0, 1, -1, 2, -2, 3, -3, 5, 7, 10, 11, 100, 255, 256, 1000,
           2**31 - 1, 2**31, 2**32, 2**63 - 1, 2**63, 2**64, 2**100, -2**100,
           10**20, 2**1000, -2**1000]
E_EDGES = [0, 1, 2, 3, 4, 5, 10, 100, 1000, 9999, 10000, -1, -2, -3, -10, -100]
M_EDGES = [1, -1, 2, -2, 3, -3, 7, -7, 10, 2**64, -2**64, 10**30, -10**30, 2**100]
NEG_BASES = [1, -1, 2, -2, 4, -4, 8, -8, 16, -16, 1024, -1024]
F_EDGES = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 3.0, -3.0, 10.0, 1.5, -1.5,
           100.0, -100.0, 1e10, 1e-10]
F_EXPS = [0.0, 1.0, 2.0, 3.0, -1.0, -2.0, 5.0]
DIGIT_CAP = 3200


def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def digits_ok(a, b):
    if b < 0:
        return True
    if abs(a) <= 1:
        return True
    return b * math.log10(abs(a)) < DIGIT_CAP


def probe(g, *args, kw=()):
    g.probe(call(name("pow"), *args, kw=kw))


def fam_ints(g, r):
    for _ in range(r.randrange(3, 9)):
        if r.random() < 0.45:
            b = r.choice(E_EDGES)
            a = r.choice(NEG_BASES) if b < 0 else r.choice(I_EDGES)
            if not digits_ok(a, b):
                b = r.randrange(0, 32)
            probe(g, iv(a), iv(b))
        else:
            a = r.choice(I_EDGES)
            b = r.choice([e for e in E_EDGES if 0 <= e <= 10000])
            m = r.choice(M_EDGES)
            probe(g, iv(a), iv(b), iv(m))
    # Boundaries of the branches: 0, +-1, e = 9999, 10000, negative exponents, m = 0, +-1.
    fixed = [(0, 0, None), (0, 1, None), (0, 0, 1), (0, 0, 0), (1, 0, None),
             (1, 10000, None), (-1, 9999, None), (-1, 10000, None), (2, 10000, None),
             (2, 10000, 1000003), (2, 9999, 2), (-2, 10000, 9), (2, 0, 0), (5, -1, 0),
             (3, 1, 1), (3, 1, -1), (2, 10, 1024), (-2, 3, 5), (2, 3, -5), (-2, 3, -5),
             (7, 0, 5), (2, -1, None), (0, 1, 2), (1, 1, 1)]
    for a, b, m in fixed:
        if m is None:
            probe(g, iv(a), iv(b))
        else:
            probe(g, iv(a), iv(b), iv(m))
    for _ in range(r.randrange(1, 4)):
        a = r.choice([True, False])
        b = r.choice([True, False, 0, 1, 2])
        probe(g, lit(a), lit(b))
        probe(g, lit(a), lit(b), lit(r.choice([True, False, 1, 2, -1])))


def fam_floats(g, r):
    for _ in range(r.randrange(2, 6)):
        k = r.random()
        if k < 0.5:
            probe(g, T.fl(r.choice(F_EDGES)), T.fl(r.choice(F_EXPS)))
        elif k < 0.75:
            probe(g, iv(r.choice([0, 1, -1, 2, -2, 3, 10])), T.fl(r.choice(F_EXPS)))
        else:
            probe(g, T.fl(r.choice(F_EDGES)), iv(r.choice([0, 1, 2, 3, -1, -2])))
    # Three arguments: a float anywhere is the "all arguments must be integers" TypeError.
    for args in [(T.fl(2.0), lit(3), lit(5)), (lit(2), T.fl(3.0), lit(5)),
                 (lit(2), lit(3), T.fl(5.0)), (T.fl(2.0), T.fl(3.0), lit(5)),
                 (lit(2), lit(3), lit(5)), (T.fl(-2.0), T.fl(3.0), lit(5))]:
        probe(g, *args)
    for v in [0.0, -0.0, 1.0, -1.0, 2.0]:
        probe(g, T.fl(v), T.fl(-1.0))


OTHERS = [lit("s"), lit(""), lit("ab"), ["tuple", []], ["tuple", [lit(1)]],
          ["list", []], ["list", [lit(1), lit(2)]], ["dict", []],
          ["dict", [[lit("k"), lit(1)]]], NONE]


def fam_others(g, r):
    for _ in range(r.randrange(2, 6)):
        a = r.choice(OTHERS)
        b = r.choice([lit(2), lit(0), lit("x"), NONE, T.fl(2.0)])
        k = r.random()
        if k < 0.45:
            probe(g, a, b)
        elif k < 0.8:
            probe(g, a, b, r.choice([lit(3), lit(-1), NONE, lit("m"), T.fl(1.0)]))
        else:
            probe(g, lit(2), a, b)


def pow_body(g, tag, r, with_mod):
    """A logged body: return junk, self, other, the modulus, NotImplemented, or raise."""
    out = [["log", tag]]
    k = r.random()
    if k < 0.34:
        out.append(["ret", r.choice([lit(1), lit(0), lit(-7), lit(""), lit("s"), NONE,
                                     ["tuple", [lit(1), lit("a")]], T.fl(2.0)])])
    elif k < 0.46:
        out.append(["ret", NOTIMPL])
    elif k < 0.56:
        out.append(["ret", name("self")])
    elif k < 0.66:
        out.append(["ret", name("other")])
    elif k < 0.76 and with_mod:
        out.append(["ret", name("mod")])
    elif k < 0.9:
        out.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                                 "KeyError", "ArithmeticError"])), lit("boom"))])
    else:
        out.append(["raise", name("TypeError")])
    return out


def make_pow_class(g, r, cn, bases=(), dunders=("__pow__", "__rpow__")):
    """A class whose __pow__/__rpow__ log and return or raise; some take only (self, other)."""
    body = []
    for d in dunders:
        with_mod = d == "__pow__" and r.random() < 0.8
        params = ["self", "other", "mod"] if with_mod else ["self", "other"]
        body.append(g.method(d, f"{cn}.{d}", params,
                             pow_body(g, f"{cn}.{d}", r, with_mod)))
    T.cls(g, cn, bases=[name(b) for b in bases], body=body or None)


def fam_classes(g, r):
    names = []
    for i in range(r.randrange(1, 3)):
        cn = r.choice(["P", "Q", "R", "S", "T"])
        if cn in names:
            continue
        bases = [r.choice(names)] if names and r.random() < 0.4 else []
        dunders = r.choice([("__pow__",), ("__rpow__",), ("__pow__", "__rpow__")])
        make_pow_class(g, r, cn, bases, dunders)
        names.append(cn)
    # Int subclasses: some inherit int's nb_power, some replace it, some only add __rpow__.
    int_names = []
    for cn in r.sample(["IA", "IB", "IC"], r.randrange(1, 3)):
        dunders = r.choice([(), ("__pow__",), ("__rpow__",), ("__pow__", "__rpow__")])
        body = [g.method(d, f"{cn}.{d}", ["self", "other", "mod"] if d == "__pow__" else ["self", "other"],
                         pow_body(g, f"{cn}.{d}", r, d == "__pow__"))
                for d in dunders]
        T.cls(g, cn, bases=[name("int")], body=body or None)
        int_names.append(cn)
    # Instances with a .v attribute for one class, so a probe can pass a fresh object.
    for i, cn in enumerate(names):
        g.main.append(["probes", g.next_tag(),
                       [["assign", f"o{i}", call(name(cn))],
                        ["setattr", name(f"o{i}"), "v", lit(r.choice([0, 1, 2, 3, -1]))]]])
    for i, cn in enumerate(int_names):
        g.main.append(["probes", g.next_tag(),
                       [["assign", f"i{i}", call(name(cn), lit(r.choice([0, 1, 2, 3, 10])))]]])
    objs = [name(f"o{i}") for i in range(len(names))]
    iobjs = [name(f"i{i}") for i in range(len(int_names))]
    atoms = [lit(0), lit(1), lit(2), lit(-1), lit(True), NONE, lit("s"), T.fl(2.0)]
    # A negative int exponent with a non-zero modulus is one of the model's gaps, so a
    # three-argument probe never gets a negative int literal as its exponent.
    atoms_nn = [lit(0), lit(1), lit(2), lit(True), NONE, lit("s"), T.fl(2.0)]
    for _ in range(r.randrange(4, 11)):
        left = r.choice(objs + iobjs + atoms)
        right = r.choice(objs + iobjs + atoms + objs)
        k = r.random()
        if k < 0.3:
            probe(g, left, right)
        elif k < 0.65:
            probe(g, left, r.choice(objs + iobjs + atoms_nn), r.choice(atoms))
        elif k < 0.8:
            probe(g, left, r.choice(objs + iobjs + atoms_nn), r.choice(objs + iobjs))
        elif k < 0.9:
            probe(g, left, r.choice(objs + iobjs + atoms_nn), kw=[("mod", r.choice(atoms))])
        else:
            probe(g, left, right, NONE)


def fam_wrapper(g, r):
    a, b, c = iv(r.choice(I_EDGES[:12])), iv(r.choice([0, 1, 2, 3])), iv(r.choice(M_EDGES))
    forms = [
        ((), [("base", a), ("exp", b)]),
        ((), [("exp", b), ("base", a)]),
        ((), [("base", a), ("exp", b), ("mod", c)]),
        ((), [("mod", c), ("base", a), ("exp", b)]),
        ((), [("exp", b), ("mod", c), ("base", a)]),
        ((a,), [("exp", b)]),
        ((a,), [("exp", b), ("mod", c)]),
        ((a, b), [("mod", c)]),
        ((), [("base", a), ("exp", b), ("x", c)]),
        ((a,), [("base", b), ("exp", lit(3))]),
        ((a, b), [("exp", c)]),
        ((), [("mod", c)]),
        ((), []),
        ((a,), [("base", b)]),
        ((a,), []),
        ((), [("exp", b)]),
        ((), [("x", a)]),
        ((a, b, c, lit(4)), []),
        ((a, b, c, lit(4), lit(5)), []),
        ((a,), [("exp", b), ("mod", c), ("x", lit(5))]),
        ((), [("base", a), ("exp", b), ("mod", c), ("zz", lit(1))]),
    ]
    args, kw = r.choice(forms)
    probe(g, *args, kw=kw)
    if r.random() < 0.6:
        probe(g, iv(2), iv(3), NONE)
    if r.random() < 0.4:
        probe(g, iv(-2), iv(3), iv(5))


def gen_case(rng):
    g = T.G(rng)
    for fam in (fam_ints, fam_floats, fam_others, fam_classes, fam_wrapper):
        if rng.random() < (1.0 if fam is fam_ints else 0.55):
            fam(g, rng)
    if not g.main:
        fam(g, rng)
    return {"mod": "bltin", "fn": "builtin_pow_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
