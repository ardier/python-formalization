"""Differential test of `builtin_ascii` (Python/bltinmodule.c:487-491): the Lean model vs CPython
3.15.2.

Each case is a `typeobj` scenario whose top-level probes of `ascii(...)` run the Lean model
`PyLean.Bltin.Ascii.asciiModel`; classes, instances and every other statement run as the
`TypeObj` model runs them.  Edge-heavy: every code-point boundary of the escapes (`\\x` up to
0xff, `\\u` up to 0xffff, `\\U` above), printable and non-printable characters, empty strings and
containers, huge ints, floats, `__repr__` methods that return the wrong type or `self`, or raise,
keyword and argument-count errors, and nested containers.

Usage: python3.15 row_diff.py [--cases N] [--seed S]
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

# Code points on both sides of every escape boundary, and some printable non-ASCII characters.
CP_EDGES = [0x00, 0x01, 0x08, 0x09, 0x0A, 0x0D, 0x1F, 0x20, 0x22, 0x27, 0x5C, 0x7E,
            0x7F, 0x80, 0x9F, 0xA0, 0xFF, 0x100, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFE,
            0xFFFF, 0x10000, 0x1F600, 0x10FFFF]

STRINGS = [
    "", "a", "abc", "'", '"', "\\", "\n", "\t", "\r", "\x00", "\x1f", "\x7f",
    "a'b", 'a"b', "a'\"b", "\\n", "\\u1234", "é", "ÿ", "Ā", "€", "😀",
    "\u00a0", "\u200b", "\u2028", "\uffff", "\U00010000", "\U0010ffff",
    "é😀€", "aé\x00\\'\"😀",
]

PIECES = ["", "a", "Z", "0", " ", "'", '"', "\\", "\n", "\t", "\x00", "\x1f", "\x7f",
          "é", "ÿ", "Ā", "€", "😀", "\u07ff", "\u0800", "\u00a0", "\u200b", "\uffff",
          "\U00010000", "\U0010ffff"]

INT_EDGES = [0, 1, -1, 2, 7, 127, 128, 255, 256, 2 ** 30, 2 ** 31 - 1, 2 ** 31, 2 ** 32,
             2 ** 63 - 1, 2 ** 63, 2 ** 64, 2 ** 100, -2 ** 31, -2 ** 63, -2 ** 64]
# 2**14000 has 4215 decimal digits, under CPython's 4300-digit conversion limit.
HUGE_INTS = [2 ** 1000, -(2 ** 1000), 2 ** 14000, -(2 ** 14000)]
FLOATS = [0.0, -0.0, 1.0, -1.0, 1.5, -1.5, 3.141592653589793, 1e16, -1e16, 1e-16,
          1e308, -1e308, 5e-324, -5e-324]


def iv(n):
    """An int expression: a JSON number when small, the `bigint` form otherwise."""
    return lit(n) if abs(n) < 2 ** 31 else lit(["bigint", str(n)])


def fv(x):
    return T.fl(x)


def rstring(rng):
    k = rng.random()
    if k < 0.35:
        return rng.choice(STRINGS)
    if k < 0.45:
        return chr(rng.choice(CP_EDGES))
    if k < 0.55:
        return "".join(chr(rng.choice(CP_EDGES)) for _ in range(rng.randrange(0, 5)))
    return "".join(rng.choice(PIECES) for _ in range(rng.randrange(0, 6)))


def scalar_pool(rng, n=12):
    pool = [lit(rstring(rng)) for _ in range(n)]
    pool += [iv(rng.choice(INT_EDGES)) for _ in range(4)]
    pool += [lit(True), lit(False), NONE]
    pool += [fv(rng.choice(FLOATS)) for _ in range(3)]
    if rng.random() < 0.10:
        pool.append(iv(rng.choice(HUGE_INTS)))
    return pool


def key_pool(rng, n=6):
    """Hashable dictionary keys: str, int, bool and None."""
    keys = [lit(rstring(rng)) for _ in range(n)]
    keys += [iv(rng.choice([0, 1, -1, 2, 2 ** 63])), lit(True), lit(False), NONE]
    return keys


def container_expr(rng, depth, pool):
    if depth <= 0 or rng.random() < 0.45:
        return rng.choice(pool)
    if rng.random() < 0.55:
        items = [container_expr(rng, depth - 1, pool) for _ in range(rng.randrange(0, 4))]
        return rng.choice([["list", items], ["tuple", items]])
    keys = key_pool(rng)
    pairs = [[rng.choice(keys), container_expr(rng, depth - 1, pool)]
             for _ in range(rng.randrange(0, 3))]
    return ["dict", pairs]


def repr_body(g, q):
    """A `__repr__` body: log, then return a str of edge code points, return a wrong-typed
    object or `self`, or raise."""
    r = g.rng
    body = [["log", q]]
    k = r.random()
    if k < 0.62:
        body.append(["ret", lit(rstring(r))])
    elif k < 0.72:
        body.append(["ret", r.choice([lit(0), lit(-1), lit(True), NONE, fv(1.5),
                                      ["list", [lit(rstring(r))]],
                                      ["tuple", []], ["dict", []]])])
    elif k < 0.80:
        body.append(["ret", name("self")])
    elif k < 0.92:
        body.append(["raise", call(name(g.exc()), lit("boom"))])
    else:
        body.append(["raise", name(g.exc())])
    return body


def make_class(g, cn, kind):
    if kind == 0:
        T.cls(g, cn)  # no __repr__: the default object repr, with the class name and address
    else:
        q = f"{cn}.__repr__"
        T.cls(g, cn, body=[g.method("__repr__", q, ["self"], repr_body(g, q))])


def fam_literals(g):
    r = g.rng
    pool = scalar_pool(r)
    for _ in range(r.randrange(3, 10)):
        k = r.random()
        if k < 0.48:
            g.probe(call(name("ascii"), r.choice(pool)))
        elif k < 0.76:
            g.probe(call(name("ascii"), container_expr(r, r.randrange(1, 4), pool)))
        else:
            # Nested containers built from already-built ones.
            inner = container_expr(r, 1, pool)
            outer = r.choice([["list", [inner] + [r.choice(pool) for _ in range(r.randrange(3))]],
                              ["tuple", [inner]],
                              ["dict", [[lit(rstring(r)), inner]]]])
            g.probe(call(name("ascii"), outer))


def fam_classes(g):
    r = g.rng
    names = []
    for j in range(r.randrange(1, 4)):
        cn = f"C{j}"
        make_class(g, cn, r.choice([0, 1, 1, 1, 1]))
        names.append(cn)
    objs = []
    for cn in names:
        v = f"o{cn}"
        g.probes(["assign", v, call(name(cn))])
        objs.append(name(v))
    pool = scalar_pool(r, 5) + objs + [name(cn) for cn in names]
    for _ in range(r.randrange(3, 11)):
        k = r.random()
        if k < 0.55:
            g.probe(call(name("ascii"), r.choice(pool)))
        elif k < 0.80:
            items = [r.choice(pool) for _ in range(r.randrange(0, 4))]
            g.probe(call(name("ascii"), r.choice([["list", items], ["tuple", items]])))
        else:
            pairs = [[r.choice(key_pool(r)), r.choice(pool)]
                     for _ in range(r.randrange(0, 3))]
            g.probe(call(name("ascii"), ["dict", pairs]))


def fam_args(g):
    r = g.rng
    pool = scalar_pool(r)
    for _ in range(r.randrange(3, 9)):
        k = r.random()
        a = r.choice(pool)
        if k < 0.25:
            g.probe(call(name("ascii")))
        elif k < 0.55:
            g.probe(call(name("ascii"), a, r.choice(pool)))
        elif k < 0.80:
            g.probe(call(name("ascii"), a, kw=[(r.choice(["x", "obj", "o"]), r.choice(pool))]))
        else:
            g.probe(call(name("ascii"), kw=[(r.choice(["x", "obj", "o"]), a)]))


def gen_case(rng):
    g = T.G(rng)
    k = rng.random()
    if k < 0.35:
        fam_literals(g)
    elif k < 0.62:
        fam_classes(g)
    elif k < 0.78:
        fam_args(g)
    else:
        # Classes and their instances first, then literal/containers using the same world.
        fam_classes(g)
        fam_literals(g)
    return {"mod": "bltin", "fn": "builtin_ascii", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
