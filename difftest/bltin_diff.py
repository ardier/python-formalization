"""Differential test: Lean model of Python/bltinmodule.c builtins vs. the running CPython.

Usage: python3 difftest/bltin_diff.py [--cases N] [--seed S]

ord: str, bytes and bytearray of every length class (and subclasses whose __len__ and
__getitem__ fail, which ord must not call), and objects of other types, including class
names longer than the 200 bytes of "%.200s", with multi-byte UTF-8 at the cut.
chr: ints at every boundary of the C code (C int, C long, the code point range), bools,
int subclasses, and objects whose __index__ returns, fails, or returns a non-int.
len, abs: "typeobj" scenarios (the object model of lean/PyLean/TypeObj, whose `len` and `abs`
are Bltin.builtinLen and Bltin.builtinAbs by theorems callBuiltin_len and callBuiltin_abs):
classes whose __len__ and __abs__ return ints at the 0 and sys.maxsize edges, bools, objects
with __index__, non-ints, None, or raise; inherited and None-assigned dunders; builtin
containers; ints, floats and other types; wrong argument counts and keywords. Class names
cross the 200-byte cut of "%.200s".
"""

import operator
import sys
import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name

warnings.simplefilter("ignore", DeprecationWarning)

CP_EDGES = [0, 1, 127, 128, 255, 256, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000,
            0xFFFF, 0x10000, 0x10FFFF]
INT_EDGES = [0, 1, -1, 127, 128, 255, 256, 0x10FFFF, 0x110000, 0x10FFFE, 2**30 - 1, 2**30,
             2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**32 + 0x41, 2**63 - 1, 2**63, 2**64,
             2**64 + 0x41, 2**100, -2**31, -2**31 - 1, -2**63, -2**63 - 1, -2**64]


class Text(str):
    def __len__(self):
        raise AssertionError("ord used an overridden __len__")

    def __getitem__(self, key):
        raise AssertionError("ord used an overridden __getitem__")


class Raw(bytes):
    def __len__(self):
        raise AssertionError("ord used an overridden __len__")


class Buf(bytearray):
    def __len__(self):
        raise AssertionError("ord used an overridden __len__")


class MyInt(int):
    def __index__(self):
        raise AssertionError("chr called __index__ on an int")


class Idx:
    def __init__(self, v):
        self.v = v

    def __index__(self):
        if self.v == "raise":
            raise ValueError("index failed")
        if self.v == "float":
            return 1.5
        if isinstance(self.v, list):
            return MyInt(self.v[0])
        return self.v


OTHERS = {"int": lambda: 5, "float": lambda: 1.5, "NoneType": lambda: None, "list": lambda: [],
          "tuple": lambda: (), "dict": lambda: {}, "memoryview": lambda: memoryview(b"a"),
          "bool": lambda: True, "complex": lambda: 1j, "range": lambda: range(1)}


def class_name(rng):
    unit = rng.choice(["a", "Q", "_", "é", "€", "\U0001F600", "éa"])
    n = rng.choice([1, 2, 50, 66, 67, 99, 100, 101, 199, 200, 201, 250, rng.randrange(1, 260)])
    name = (unit * n)[:n] if rng.random() < 0.5 else "a" * rng.randrange(195, 201) + unit * 3
    return name


def gen_ord(rng):
    kind = rng.choice(["str", "str", "bytes", "bytearray", "other"])
    if kind == "other":
        tp = rng.choice(list(OTHERS) + ["user"] * 4)
        if tp == "user":
            tp = class_name(rng)
            return {"mod": "bltin", "fn": "ord", "kind": "other", "tp": tp, "user": True}
        return {"mod": "bltin", "fn": "ord", "kind": "other", "tp": tp}
    n = rng.choice([0, 1, 1, 1, 1, 2, 3, rng.randrange(8)])
    cp = rng.choice(CP_EDGES + [rng.randrange(0x110000)])
    codes = [rng.choice([cp, rng.randrange(0x110000), rng.randrange(256)]) for _ in range(n)]
    if kind != "str":
        codes = [c % 256 for c in codes]
    return {"mod": "bltin", "fn": "ord", "kind": kind, "codes": codes, "sub": rng.random() < 0.3}


def make_ord(c):
    k = c["kind"]
    if k == "other":
        return type(c["tp"], (), {})() if c.get("user") else OTHERS[c["tp"]]()
    if k == "str":
        s = "".join(map(chr, c["codes"]))
        return Text(s) if c["sub"] else s
    b = bytes(c["codes"])
    if k == "bytes":
        return Raw(b) if c["sub"] else b
    return Buf(b) if c["sub"] else bytearray(b)


def rand_int(rng):
    x = rng.choice(INT_EDGES + [rng.randrange(0x110000)] * 3)
    x += rng.choice([0, 0, 0, -1, 1])
    return -x if rng.random() < 0.2 else x


def gen_chr(rng):
    kind = rng.choice(["int", "int", "int", "bool", "myint", "idx", "idx", "idxsub", "raise",
                       "badret", "float", "str", "none"])
    spec = [kind, rand_int(rng)] if kind in ("int", "myint", "idx", "idxsub") else [kind, rng.random() < 0.5]
    case = {"mod": "bltin", "fn": "chr", "obj": spec}
    obj = make_chr(spec)
    if isinstance(obj, int):
        case["int"] = int(obj)
    else:
        case["index"] = common.py_result(lambda: int(operator.index(obj)))
    return case


def make_chr(spec):
    kind, v = spec
    return {"int": lambda: v, "bool": lambda: bool(v), "myint": lambda: MyInt(v),
            "idx": lambda: Idx(v), "idxsub": lambda: Idx([v]), "raise": lambda: Idx("raise"),
            "badret": lambda: Idx("float"), "float": lambda: 1.5, "str": lambda: "a",
            "none": lambda: None}[kind]()


def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


LEN_RETS = [0, 1, 7, -1, -2, -2**63, -2**64, sys.maxsize, sys.maxsize - 1, sys.maxsize + 1,
            2**64, 2**100, True, False]
FLOATS = [0.0, -0.0, 1.5, -1.5, -2.5, 1e308, -1e308, 5e-324, -5e-324, -2.0**53, 123.456]
CNAMES = ["L", "Box", "Seq"] + T.LONG_CLASS_NAMES + ["a" * 199 + "\u00e9", "b" * 200, "c" * 201]


def dunder_body(g, q, extra):
    """__len__ or __abs__: log, then return a value of `extra`, an object, or raise."""
    r = g.rng
    out = [["log", q]]
    k = r.random()
    if k < 0.55:
        out.append(["ret", iv(r.choice(extra))])
    elif k < 0.65:
        out.append(["ret", r.choice([NONE, lit("s"), lit(""), T.fl(1.5), ["tuple", []],
                                     ["list", [lit(1)]]])])
    elif k < 0.75:
        out.append(["ret", call(name("I"))])
    elif k < 0.82:
        out.append(["ret", name("self")])
    elif k < 0.92:
        out.append(["raise", call(name(g.exc()), lit("boom"))])
    else:
        out.append(["raise", name(g.exc())])
    return out


def fam_len_abs(g):
    r = g.rng
    # I: an object with __index__ (len accepts it through _PyNumber_Index), or that fails.
    ib = [["log", "I.__index__"]]
    ib.append(["ret", iv(r.choice(LEN_RETS))] if r.random() < 0.7 else
              ["raise", call(name("ValueError"), lit("idx"))] if r.random() < 0.5 else ["ret", lit("s")])
    T.cls(g, "I", body=[g.method("__index__", "I.__index__", ["self"], ib)])
    names = []
    for _ in range(r.randrange(1, 4)):
        cn = r.choice(CNAMES)
        if cn in names:
            continue
        body = []
        for d, extra in (("__len__", LEN_RETS), ("__abs__", LEN_RETS)):
            k = r.random()
            if k < 0.6:
                body.append(g.method(d, f"{cn}.{d}", ["self"], dunder_body(g, f"{cn}.{d}", extra)))
            elif k < 0.7:
                body.append(["assign", d, NONE])
        bases = [name(r.choice(names))] if names and r.random() < 0.4 else []
        T.cls(g, cn, bases=bases, body=body or None)
        names.append(cn)
        g.main.append(["probes", g.next_tag(), [["assign", "o" + str(len(names)), call(name(cn))]]])
    objs = [name("o" + str(i + 1)) for i in range(len(names))]
    others = [lit(0), lit(-5), lit(True), lit(False), NONE, lit("abc"), lit(""), lit("\u00e9\U0001F600"),
              ["tuple", [lit(1), lit(2)]], ["tuple", []], ["list", [lit(1)] * r.randrange(4)],
              ["dict", [[lit(1), lit(2)]]], ["dict", []], iv(r.choice(LEN_RETS)),
              T.fl(r.choice(FLOATS)), name(r.choice(names)), call(name("I"))]
    for _ in range(r.randrange(4, 12)):
        a = r.choice(objs * 2 + others)
        k = r.random()
        if k < 0.42:
            g.probe(call(name("len"), a))
        elif k < 0.84:
            g.probe(call(name("abs"), a))
        elif k < 0.9:
            g.probe(call(name(r.choice(["len", "abs"]))))
        elif k < 0.95:
            g.probe(call(name(r.choice(["len", "abs"])), a, a))
        else:
            g.probe(call(name(r.choice(["len", "abs"])), kw=[("x", a)]))


def fam_minmax(g):
    """min and max: user comparisons that return non-bools, NotImplemented or raise; key
    functions; iterables by __getitem__ that end or fail midway; ties; keyword errors."""
    r = g.rng
    # C: instances carry .v; __gt__/__lt__ compare .v, or return junk, or raise.
    body = []
    for d, op in (("__gt__", ">"), ("__lt__", "<")):
        k = r.random()
        q = f"C.{d}"
        if k < 0.6:
            ret = ["cmp", op, attr(name("self"), "v"), attr(name("other"), "v")]
        elif k < 0.7:
            ret = r.choice([lit(1), lit(0), lit(""), lit("s"), NONE, T.NOTIMPL])
        elif k < 0.8:
            body.append(g.method(d, q, ["self", "other"], [["log", q], ["raise", call(name("ValueError"), lit("cmp"))]]))
            continue
        else:
            continue
        body.append(g.method(d, q, ["self", "other"], [["log", q], ["ret", ret]]))
    T.cls(g, "C", body=body or None)
    objs = []
    for i in range(r.randrange(2, 5)):
        v = r.choice([0, 1, 1, 2, 3, -1])
        g.main.append(["probes", g.next_tag(), [["assign", f"c{i}", call(name("C"))],
                                               ["setattr", name(f"c{i}"), "v", lit(v)]]])
        objs.append(name(f"c{i}"))
    # S: iterable by __getitem__, n items then IndexError, or a ValueError at item n.
    n = r.randrange(0, 5)
    stop = "IndexError" if r.random() < 0.8 else "ValueError"
    gi = [["log", "S.__getitem__"],
          ["if", ["cmp", "<", name("i"), lit(n)],
           [["ret", ["bin", "%", ["bin", "*", name("i"), lit(r.choice([3, 5, 7]))], lit(4)]]],
           [["raise", call(name(stop), lit("end"))]]]]
    T.cls(g, "S", body=[g.method("__getitem__", "S.__getitem__", ["self", "i"], gi)])
    # Key functions: logged, returning the item's .v, its negation, a constant, or raising.
    kb = [["log", "kf"]]
    kk = r.random()
    kb.append(["ret", attr(name("x"), "v")] if kk < 0.4 else
              ["ret", ["un", "-", name("x")]] if kk < 0.6 else
              ["ret", lit(r.choice([0, 1]))] if kk < 0.8 else
              ["raise", call(name("KeyError"), lit("kf"))])
    g.main.append(["probes", g.next_tag(), [g.method("kf", "kf", ["x"], kb)]])
    ints = [lit(v) for v in (0, 1, -1, 2, 7, True, False)] + [iv(2**64), iv(-2**64)]
    strs = [lit(x) for x in ("", "a", "b", "ab", "\u00e9", "\U0001F600")]
    for _ in range(r.randrange(4, 12)):
        fn = r.choice(["min", "max"])
        k = r.random()
        if k < 0.3:
            args = [r.choice(objs) for _ in range(r.randrange(1, 5))]
        elif k < 0.5:
            args = [r.choice(ints) for _ in range(r.randrange(2, 5))]
        elif k < 0.6:
            args = [r.choice(strs + ints[:2]) for _ in range(r.randrange(2, 4))]
        elif k < 0.75:
            args = [r.choice([["list", [r.choice(ints) for _ in range(r.randrange(4))]],
                              ["tuple", [r.choice(objs) for _ in range(r.randrange(3))]],
                              r.choice(strs), call(name("S")), lit(5), NONE])]
        else:
            args = [call(name("S"))]
        kw = []
        kr = r.random()
        if kr < 0.25:
            kw.append(("key", r.choice([name("kf"), NONE, name("abs"), name("len")])))
        if r.random() < 0.25:
            kw.append(("default", r.choice([lit(-9), NONE, lit("d")])))
        if r.random() < 0.08:
            kw.append((r.choice(["x", "kye", "keys", "defualt", "reverse", "k"]), lit(1)))
        r.shuffle(kw)
        if r.random() < 0.03:
            args = []
        g.probe(call(name(fn), *args, kw=kw))


def gen_case(rng):
    k = rng.random()
    if k < 0.2:
        g = T.G(rng)
        fam_minmax(g)
        return {"mod": "bltin", "fn": "minmax", "codes": g.codes, "main": g.main}
    if k < 0.45:
        return gen_ord(rng)
    if k < 0.7:
        return gen_chr(rng)
    g = T.G(rng)
    fam_len_abs(g)
    return {"mod": "typeobj", "fn": "scenario", "codes": g.codes, "main": g.main}


def run_python(c):
    if c["mod"] == "typeobj" or c["fn"] == "minmax":
        return T.run_python(dict(c, fn="scenario"))
    if c["fn"] == "ord":
        obj = make_ord(c)
        return common.py_result(lambda: ord(obj))
    obj = make_chr(c["obj"])
    return common.py_result(lambda: [ord(ch) for ch in chr(obj)])


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
