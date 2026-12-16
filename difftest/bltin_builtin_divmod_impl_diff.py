"""Differential test of `builtin_divmod_impl` (Python/bltinmodule.c:1016-1020): the Lean model
of `PyNumber_Divmod` vs CPython 3.15.2.

Usage: python3 difftest/bltin_builtin_divmod_impl_diff.py [--cases N] [--seed S]

Every case is a `typeobj` scenario (`typeobj_diff.G`) whose top-level probes of `divmod(...)`
run the row's model (`divmodModel`: the clinic wrapper and `binaryOp` on `nb_divmod`); the
classes, instances and every other statement run as `TypeObj` runs them.

Edge-heavy, as the bar asks: 0, +-1, the sign combinations of floor division and the remainder,
every power-of-two boundary around the C int / C long / ssize_t limits and huge ints; floats at
0.0/-0.0, the ties, the infinities, NaN and the overflow edges, mixed with ints and bools;
classes whose `__divmod__`/`__rdivmod__` log and then return tuples, non-tuples, None, junk or
NotImplemented, or raise; inheritance (the proper-subclass ordering) and `__divmod__ = None`;
types with `__floordiv__`/`__mod__` but no `__divmod__`; and wrong argument counts and keywords.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, call, lit, name

# Every boundary of the C long arithmetic, of ssize_t, and the powers of two around them.
INT_EDGES = [
    0, 0, 1, -1, 2, -2, 3, -3, 5, -5, 7, -7, 10, -10, 99, -99, 100, -100,
    255, 256, -255, -256, 2**30, -2**30, 2**31 - 1, 2**31, -2**31, -2**31 - 1,
    2**32, -2**32, 2**53, 2**53 + 1, 2**62, 2**63 - 1, 2**63, -2**63, -2**63 - 1,
    2**64, 2**64 + 1, -2**64, 10**6, -10**6, 10**9, -10**9, 2**100, -2**100,
    2**100 - 1, 3**70,
]

# Float edges: the zero signs, ties, subnormals, the largest finite values.
FLOAT_EDGES = [
    0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 0.1, 1.5, -1.5, 2.5, -2.5, 3.0, -3.0,
    123.456, -123.456, 2.0**53, -2.0**53, 2.0**53 + 2.0, 1e22, -1e22,
    1e308, -1e308, 5e-324, -5e-324, 1.7976931348623157e308,
]

SPECIAL_FLOATS = ["inf", "-inf", "nan"]


def iv(n):
    """An int literal; the ones outside the C int range go through the bigint form."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fv(x):
    """A float literal by its bits (NaN and the infinities have no source spelling)."""
    return T.fl(x)


def sp(name_):
    """`float('inf')`, `float('-inf')` or `float('nan')`, made by the scenario."""
    return call(name("float"), lit(name_))


def numeric_value(r):
    k = r.random()
    if k < 0.55:
        return iv(r.choice(INT_EDGES))
    if k < 0.65:
        return lit(r.choice([True, False]))
    if k < 0.95:
        return fv(r.choice(FLOAT_EDGES))
    return sp(r.choice(SPECIAL_FLOATS))


def rand_int(r):
    x = r.choice(INT_EDGES)
    x += r.choice([0, 0, 0, 1, -1])
    return -x if r.random() < 0.2 else x


def fam_numbers(g):
    """The numeric branches: int/int (both signs, zero, huge), float/float, the mixed pairs
    (float first and int first), bools, and the infinities and NaN."""
    r = g.rng
    for _ in range(r.randrange(1, 5)):
        k = r.random()
        if k < 0.45:
            a, b = iv(rand_int(r)), iv(rand_int(r))
        elif k < 0.6:
            a, b = iv(r.choice([0, 1, -1, 2])), r.choice([lit(True), lit(False)])
        elif k < 0.8:
            a, b = fv(r.choice(FLOAT_EDGES)), fv(r.choice(FLOAT_EDGES))
        elif k < 0.9:
            a = r.choice([fv(r.choice(FLOAT_EDGES)), sp(r.choice(SPECIAL_FLOATS)),
                          lit(r.choice([True, False]))])
            b = iv(rand_int(r))
        else:
            a = iv(rand_int(r))
            b = r.choice([fv(r.choice(FLOAT_EDGES)), sp(r.choice(SPECIAL_FLOATS)),
                          lit(r.choice([True, False]))])
        g.probe(call(name("divmod"), a, b))


DUNDER_RETS = ["tuple", "pair", "self", "notimpl", "junk", "none", "list", "raise"]


def dunder_body(r, qual):
    """A `__divmod__`/`__rdivmod__` body: log, then return or raise. A tuple (the usual answer),
    a non-tuple, NotImplemented (so the other operand's reflected method may run), or an
    exception -- every outcome C's slot wrapper propagates."""
    out = [["log", qual]]
    k = r.random()
    if k < 0.4:
        out.append(["ret", ["tuple", [lit(r.choice([0, 1, -1, 5, 2**63, True])),
                                      lit(r.choice([0, 1, -1, 5, True]))]]])
    elif k < 0.5:
        out.append(["ret", ["tuple", [name("self"), name("other")]]])
    elif k < 0.6:
        out.append(["ret", NOTIMPL])
    elif k < 0.7:
        out.append(["ret", lit(r.choice([5, 0, -1, True, "s", ""]))])
    elif k < 0.78:
        out.append(["ret", NONE])
    elif k < 0.86:
        out.append(["ret", ["list", [lit(1), lit(2)]]])
    elif k < 0.93:
        out.append(["ret", ["tuple", [["tuple", [lit(1)]], lit(2)]]])
    else:
        out.append(["raise", call(name(r.choice(["ValueError", "TypeError",
                                                 "ZeroDivisionError", "RuntimeError"])),
                                  lit("dm"))])
    return out


def fam_classes(g):
    """The user-class branches of `binary_op1` and the slot wrapper: classes with a logging
    `__divmod__`, `__rdivmod__`, both, neither, or `= None`; inheritance and the
    proper-subclass order; instances against instances, ints, floats and None; and classes that
    define `__floordiv__`/`__mod__` only, which `divmod` must ignore."""
    r = g.rng
    names = []
    for i in range(r.randrange(1, 4)):
        if names and r.random() < 0.18:
            cn = r.choice(T.LONG_CLASS_NAMES)
        else:
            cn = r.choice(["A", "B", "C", "D", "L", "R"]) + str(i)
        if cn in names:
            continue
        body = []
        for d in ("__divmod__", "__rdivmod__"):
            k = r.random()
            if k < 0.62:
                body.append(g.method(d, f"{cn}.{d}", ["self", "other"],
                                     dunder_body(r, f"{cn}.{d}")))
            elif k < 0.72:
                body.append(["assign", d, NONE])
        if not body and r.random() < 0.4:
            # No divmod at all, but the neighbouring dunders: divmod must not fall back to them.
            for d in ("__floordiv__", "__mod__"):
                body.append(g.method(d, f"{cn}.{d}", ["self", "other"],
                                     [["log", f"{cn}.{d}"], ["ret", lit(1)]]))
        bases = [r.choice(names)] if names and r.random() < 0.5 else []
        T.cls(g, cn, bases=bases, body=body or None)
        names.append(cn)
    insts = []
    for i, cn in enumerate(names):
        g.main.append(["probes", g.next_tag(), [["assign", f"c{i}", call(name(cn))]]])
        insts.append(name(f"c{i}"))
    others = [lit(0), lit(1), lit(-1), lit(2), lit(2**63), iv(-2**100),
              lit("s"), lit(""), NONE, fv(1.5), fv(-2.5), lit(True)]
    for _ in range(r.randrange(3, 8)):
        k = r.random()
        if k < 0.55:
            a, b = r.choice(insts), r.choice(insts)
        elif k < 0.75:
            a, b = r.choice(insts), r.choice(others)
        elif k < 0.9:
            a, b = r.choice(others), r.choice(insts)
        else:
            a, b = r.choice(others), r.choice(others)
        g.probe(call(name("divmod"), a, b))


def fam_args(g):
    """The clinic wrapper: two positional-only arguments, so no keywords at all, and the exact
    argument-count error for 0, 1 and 3+ arguments."""
    r = g.rng
    k = r.random()
    if k < 0.25:
        g.probe(call(name("divmod")))
    elif k < 0.45:
        g.probe(call(name("divmod"), numeric_value(r)))
    elif k < 0.65:
        g.probe(call(name("divmod"), numeric_value(r), numeric_value(r), numeric_value(r)))
    elif k < 0.9:
        key = r.choice(["x", "y", "z", "X", "yy"])
        g.probe(call(name("divmod"), numeric_value(r), kw=[(key, numeric_value(r))]))
    else:
        g.probe(call(name("divmod"), kw=[("x", numeric_value(r)), ("y", numeric_value(r))]))
    # A second probe in some scenarios, to keep the trace multi-line.
    if r.random() < 0.4:
        g.probe(call(name("divmod"), iv(rand_int(r)), iv(rand_int(r))))


def gen_case(rng):
    g = T.G(rng)
    k = rng.random()
    if k < 0.42:
        fam_numbers(g)
    elif k < 0.74:
        fam_classes(g)
    elif k < 0.9:
        fam_args(g)
    else:
        fam_numbers(g)
        if rng.random() < 0.5:
            fam_classes(g)
    return {"mod": "bltin", "fn": "builtin_divmod_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
