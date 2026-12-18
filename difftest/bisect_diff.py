"""Differential test: Lean model of Modules/_bisectmodule.c vs. the running CPython.

Usage: python3 difftest/bisect_diff.py [--cases N] [--seed S]

Every case is a `typeobj` scenario (the object model of lean/PyLean/TypeObj): classes,
instances, logs and every other statement run through the model interpreter, while
top-level probes of `bisect_left`, `bisect_right`, `insort_left`, `insort_right` run
`PyLean.Bisect`'s models and, on the Python side, the real `_bisect` C functions.

The families cover:
* builtin lists/tuples/strings, sorted and unsorted, every lo/hi edge (0, n-1, n, n+1,
  negative, 2**63, bools, None) and explicit `hi=-1`, positional and keyword forms;
* Argument Clinic conversions: objects with `__index__` returning values, huge values,
  non-ints or raising; non-index lo/hi; class names past the 200-byte cut of "%.200s";
* key functions (`key=None`, identity, negation, constant, attribute, raising) and
  keys applied to both `x` and the probed elements, including in `insort`;
* non-list sequences: tuples, strings, dicts, classes with `__getitem__` only, `__len__`
  only, both, `__len__` returning negative/huge/non-int/raising, `__getitem__` raising
  or logging calls;
* elements whose `__lt__` returns bool/int/str/None/NotImplemented, raises, has a
  truth test that raises, same-type fast path and different-type fallback, plus plain
  objects with no `tp_richcompare`;
* `insort` on exact lists, list subclasses overriding `insert`, custom objects with
  `insert` (logging, raising, returning values), objects with no `insert` or a
  non-callable `insert`.
"""

import operator
import sys
import types
import warnings

import _bisect

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, attr, call, lit, name

BISECT = {
    "bisect_left": _bisect.bisect_left,
    "bisect_right": _bisect.bisect_right,
    "insort_left": _bisect.insort_left,
    "insort_right": _bisect.insort_right,
}


def iv(n):
    """An int literal: plain below 2**31, bigint above."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def run_python(case):
    src_lines = []
    T.block_src(case["main"], case["codes"], 0, src_lines)
    trace = []

    def text(e):
        try:
            s = str(e)
        except BaseException:
            s = "<str failed>"
        return f"!{type(e).__name__}: {T.ADDR.sub(' at 0x0', s)}"

    def probe(tag, f):
        try:
            out = T.canon(f())
        except BaseException as e:
            out = text(e)
        trace.append(f"{tag}={T.ADDR.sub(' at 0x0', out)}")

    def note(tag, out):
        trace.append(f"{tag}={out}")

    def hash_probe(x):
        h = hash(x)
        mro = type.__dict__["__mro__"].__get__(type(x))
        tdict = type.__dict__["__dict__"]
        user = next((isinstance(tdict.__get__(c)["__hash__"], types.FunctionType)
                     for c in mro if "__hash__" in tdict.__get__(c)), False)
        return h if user or issubclass(type(x), int) else "<h>"

    env = {"__name__": "__main__", "_log": trace.append, "_probe": probe, "_note": note,
           "_text": text, "_hash": hash_probe, "countOf": operator.countOf,
           "indexOf": operator.indexOf}
    env.update(BISECT)
    try:
        exec(compile("\n".join(src_lines) + "\n", "<scenario>", "exec"), env)
    except BaseException as e:
        trace.append(f"UNCAUGHT {type(e).__name__}: {e}")
    return {"ok": trace}


INT_EDGES = [0, 1, -1, 2, 3, 5, 10, -2, 2**63 - 1, 2**63, 2**63 + 1,
             -2**63, -2**63 - 1, 2**64, -2**64, 2**100]


def rand_edge_int(r):
    return r.choice(INT_EDGES + [r.randrange(0, 6)] * 3)


def add_idx_classes(g):
    """Idx (returns self.v), BadIdx (raises), NonIntIdx (returns a str)."""
    r = g.rng
    T.cls(g, "Idx", body=[g.method("__index__", "Idx.__index__", ["self"],
                                   [["log", "Idx.__index__"],
                                    ["ret", attr(name("self"), "v")]])])
    T.cls(g, "BadIdx", body=[g.method("__index__", "BadIdx.__index__", ["self"],
                                      [["log", "BadIdx.__index__"],
                                       ["raise", call(name("ValueError"), lit("idx"))]])])
    T.cls(g, "NonIntIdx", body=[g.method("__index__", "NonIntIdx.__index__", ["self"],
                                         [["log", "NonIntIdx.__index__"],
                                          ["ret", lit("s")]])])
    ln = r.choice(T.LONG_CLASS_NAMES)
    T.cls(g, ln)
    g.has_idx = True
    g.main.append(["assign", "idx", call(name("Idx"))])
    g.main.append(["assign", "badidx", call(name("BadIdx"))])
    g.main.append(["assign", "nidx", call(name("NonIntIdx"))])
    g.main.append(["assign", "lng", call(name(ln))])


def make_key(g):
    r = g.rng
    mode = r.choice(["id", "neg", "const", "attr", "raise", "sub1"])
    kb = [["log", "kf"]]
    if mode == "id":
        kb.append(["ret", name("x")])
    elif mode == "neg":
        kb.append(["ret", ["un", "-", name("x")]])
    elif mode == "const":
        kb.append(["ret", lit(r.choice([0, 1, -1]))])
    elif mode == "attr":
        kb.append(["ret", attr(name("x"), "v")])
    elif mode == "sub1":
        kb.append(["ret", ["bin", "-", name("x"), lit(1)]])
    else:
        kb.append(["raise", call(name(r.choice(["ValueError", "KeyError", "TypeError"])),
                                 lit("kf"))])
    g.main.append(["probes", g.next_tag(), [g.method("kf", "kf", ["x"], kb)]])
    return mode


def lo_hi_exprs(g, n):
    r = g.rng
    vals = [lit(0), lit(1), lit(2), lit(-1), lit(-2), lit(n - 1), lit(n), lit(n + 1),
            lit(n + 2), lit(True), lit(False), iv(2**63), iv(-2**63), iv(-2**63 - 1),
            iv(2**63 - 1), NONE, T.fl(1.5), lit("s")]
    if getattr(g, "has_idx", False):
        vals += [name("idx"), name("badidx"), name("nidx"), name("lng")]
    return r.choice(vals), r.choice(vals)


def add_bisect_probe(g, fn, a="a", x="x", key=None, force_lo=False, force_hi=False):
    r = g.rng
    n = 0
    if a == "a":
        # n is only a hint for edges; the actual list length is not needed to be exact
        n = r.choice([0, 1, 2, 3, 5])
    lo_e, hi_e = lo_hi_exprs(g, n)
    kind = r.random()
    kw = []
    args = [name(a), name(x)]
    if kind < 0.25 and not force_lo and not force_hi:
        pass
    elif kind < 0.45:
        args.append(lo_e)
    elif kind < 0.65:
        args.extend([lo_e, hi_e])
    elif kind < 0.8:
        kw.append(("lo", lo_e))
        if r.random() < 0.5:
            kw.append(("hi", hi_e))
    else:
        kw.append(("hi", hi_e))
    if force_lo:
        args = [name(a), name(x), lo_e]
        if force_hi or r.random() < 0.5:
            args.append(hi_e)
    if key is not None:
        kw.append(("key", key if r.random() < 0.85 else NONE))
    elif r.random() < 0.15:
        kw.append(("key", NONE))
    g.probe(call(name(fn), *args, kw=kw))


def fam_lists(g):
    r = g.rng
    n = r.choice([0, 0, 1, 1, 2, 3, 4, 5, 7, 8, r.randrange(12)])
    if r.random() < 0.25:
        vals = [r.choice(["", "a", "b", "c", "aa", "z", "\u00e9"]) for _ in range(n)]
        x = r.choice(["", "a", "b", "c", "aa", "z", "\u00e9", 1, None])
    else:
        vals = [r.choice([-5, -2, -1, 0, 0, 1, 1, 2, 3, 5, 10]) for _ in range(n)]
        x = r.choice([-6, -2, -1, 0, 0, 1, 2, 3, 5, 10, 11, True, False])
    if r.random() < 0.8:
        try:
            vals.sort()
        except TypeError:
            pass
    g.main.append(["assign", "a", ["list", [lit(v) for v in vals]]])
    g.main.append(["assign", "x", lit(x)])
    key = None
    if r.random() < 0.3:
        make_key(g)
        key = name("kf")
    fn = r.choice(["bisect_left", "bisect_right", "insort_left", "insort_right"])
    for _ in range(r.randrange(1, 4)):
        if r.random() < 0.25:
            fn = r.choice(["bisect_left", "bisect_right", "insort_left", "insort_right"])
        add_bisect_probe(g, fn, key=key)
        if fn.startswith("insort"):
            g.probe(name("a"))


def fam_conv(g):
    r = g.rng
    add_idx_classes(g)
    g.main.append(["assign", "a", ["list", [lit(0), lit(1), lit(2), lit(3)]]])
    g.main.append(["assign", "x", lit(2)])
    for _ in range(r.randrange(2, 6)):
        fn = r.choice(["bisect_left", "bisect_right", "insort_left", "insort_right"])
        which = r.random()
        if which < 0.35:
            g.main.append(["setattr", name("idx"), "v", iv(rand_edge_int(r))])
            g.probe(call(name(fn), name("a"), name("x"), kw=[("lo", name("idx"))]))
        elif which < 0.65:
            g.main.append(["setattr", name("idx"), "v", iv(rand_edge_int(r))])
            g.probe(call(name(fn), name("a"), name("x"), kw=[("hi", name("idx"))]))
        elif which < 0.8:
            g.probe(call(name(fn), name("a"), name("x"), name("badidx")))
        elif which < 0.9:
            g.probe(call(name(fn), name("a"), name("x"), lit(0), name("nidx")))
        else:
            g.probe(call(name(fn), name("a"), name("x"), name("lng")))
        if fn.startswith("insort"):
            g.probe(name("a"))


def fam_seq(g):
    r = g.rng
    # Sq: items list, __len__ returns len or mode, __getitem__ logs and returns/raises.
    items = [r.choice([0, 1, 2, 3]) for _ in range(r.randrange(0, 5))]
    items.sort()
    len_mode = r.choice(["len", "len", "neg", "bad", "raise", "huge", "none"])
    if len_mode == "len":
        lbody = [["log", "Sq.__len__"],
                 ["ret", call(name("len"), attr(name("self"), "items"))]]
    elif len_mode == "neg":
        lbody = [["log", "Sq.__len__"], ["ret", lit(-1)]]
    elif len_mode == "bad":
        lbody = [["log", "Sq.__len__"], ["ret", lit("s")]]
    elif len_mode == "huge":
        lbody = [["log", "Sq.__len__"], ["ret", iv(2**63)]]
    elif len_mode == "raise":
        lbody = [["log", "Sq.__len__"],
                 ["raise", call(name("ValueError"), lit("len"))]]
    else:
        lbody = [["log", "Sq.__len__"], ["ret", NONE]]
    get_mode = r.choice(["ok", "ok", "raise", "index"])
    if get_mode == "ok":
        gbody = [["log", "Sq.__getitem__"],
                 ["ret", ["sub", attr(name("self"), "items"), name("i")]]]
    elif get_mode == "index":
        gbody = [["log", "Sq.__getitem__"],
                 ["if", ["cmp", "<", name("i"), lit(len(items))],
                  [["ret", ["sub", attr(name("self"), "items"), name("i")]]],
                  [["raise", call(name("IndexError"), lit("stop"))]]]]
    else:
        gbody = [["log", "Sq.__getitem__"],
                 ["raise", call(name("ValueError"), lit("get"))]]
    T.cls(g, "Sq", body=[g.method("__len__", "Sq.__len__", ["self"], lbody),
                         g.method("__getitem__", "Sq.__getitem__", ["self", "i"], gbody)])
    T.cls(g, "GetOnly", body=[g.method("__getitem__", "GetOnly.__getitem__", ["self", "i"],
                                       [["log", "GetOnly.__getitem__"], ["ret", lit(0)]])])
    T.cls(g, "LenOnly", body=[g.method("__len__", "LenOnly.__len__", ["self"],
                                       [["log", "LenOnly.__len__"], ["ret", lit(3)]])])
    T.cls(g, "Plain")
    g.main.append(["assign", "sq", call(name("Sq"))])
    g.main.append(["setattr", name("sq"), "items", ["list", [lit(v) for v in items]]])
    g.main.append(["assign", "go", call(name("GetOnly"))])
    g.main.append(["assign", "lo", call(name("LenOnly"))])
    g.main.append(["assign", "po", call(name("Plain"))])
    g.main.append(["assign", "x", lit(2)])
    seqs = ["sq", "go", "lo", "po", "a", "t", "s", "d"]
    g.main.append(["assign", "a", ["list", [lit(v) for v in items]]])
    g.main.append(["assign", "t", ["tuple", [lit(v) for v in items]]])
    g.main.append(["assign", "s", lit("".join(str(v) for v in items))])
    g.main.append(["assign", "d", ["dict", [[lit(0), lit(1)]]]])
    for _ in range(r.randrange(2, 6)):
        fn = r.choice(["bisect_left", "bisect_right", "insort_left", "insort_right"])
        sqn = r.choice(seqs)
        if r.random() < 0.4:
            g.probe(call(name(fn), name(sqn), name("x")))
        elif r.random() < 0.6:
            g.probe(call(name(fn), name(sqn), name("x"), lit(0), lit(r.choice([0, 1, 3, 5]))))
        else:
            g.probe(call(name(fn), name(sqn), name("x"), lit(r.choice([0, 1, 2])),
                         lit(r.choice([0, 1, 3, 5]))))
        if fn.startswith("insort"):
            g.probe(name(sqn))


def fam_cmp(g):
    r = g.rng
    mode = r.choice(["cmp", "cmp", "junk", "raise", "notimpl", "boolraise"])
    T.cls(g, "BB", body=[g.method("__bool__", "BB.__bool__", ["self"],
                                  [["log", "BB.__bool__"],
                                   ["raise", call(name("TypeError"), lit("bool"))]])])
    body = []
    q = "C.__lt__"
    if mode == "cmp":
        ret = ["cmp", "<", attr(name("self"), "v"), attr(name("other"), "v")]
    elif mode == "junk":
        ret = r.choice([lit(1), lit(0), lit(""), lit("s"), NONE])
    elif mode == "notimpl":
        ret = NOTIMPL
    elif mode == "boolraise":
        ret = call(name("BB"))
    else:
        ret = None
    if ret is None:
        body.append(g.method("__lt__", q, ["self", "other"],
                             [["log", q], ["raise", call(name("ValueError"), lit("cmp"))]]))
    else:
        body.append(g.method("__lt__", q, ["self", "other"],
                             [["log", q], ["ret", ret]]))
    T.cls(g, "C", body=body)
    T.cls(g, "CGt", body=[g.method("__gt__", "CGt.__gt__", ["self", "other"],
                                   [["log", "CGt.__gt__"],
                                    ["ret", ["cmp", ">", attr(name("self"), "v"),
                                             attr(name("other"), "v")]]])])
    T.cls(g, "Plain")
    objs = []
    for i in range(r.randrange(0, 4)):
        g.main.append(["assign", f"c{i}", call(name("C"))])
        g.main.append(["setattr", name(f"c{i}"), "v", lit(r.choice([0, 1, 2, 3, -1]))])
        objs.append(name(f"c{i}"))
    g.main.append(["assign", "g0", call(name("CGt"))])
    g.main.append(["setattr", name("g0"), "v", lit(1)])
    g.main.append(["assign", "p0", call(name("Plain"))])
    elems = objs + [lit(0), lit(1), lit(2), lit("s"), name("g0"), name("p0")]
    if r.random() < 0.7 and objs:
        elems = objs + [lit(0), lit(2)]
    g.main.append(["assign", "a", ["list", [r.choice(elems) for _ in range(r.randrange(0, 5))]]])
    g.main.append(["assign", "x", r.choice(elems + [call(name("C"))])])
    for _ in range(r.randrange(1, 4)):
        fn = r.choice(["bisect_left", "bisect_right"])
        add_bisect_probe(g, fn)


def fam_insort(g):
    r = g.rng
    # Ins: custom sequence with insert method that logs, appends or raises.
    imode = r.choice(["ok", "raise", "ret", "none"])
    ibody = [["log", "Ins.insert"]]
    if imode == "ok":
        ibody.append(["ret", call(attr(attr(name("self"), "items"), "append"), name("x"))])
    elif imode == "raise":
        ibody.append(["raise", call(name("ValueError"), lit("ins"))])
    elif imode == "ret":
        ibody.append(["ret", lit(42)])
    else:
        ibody.append(["ret", NONE])
    T.cls(g, "Ins", body=[
        g.method("__len__", "Ins.__len__", ["self"],
                 [["log", "Ins.__len__"], ["ret", call(name("len"), attr(name("self"), "items"))]]),
        g.method("__getitem__", "Ins.__getitem__", ["self", "i"],
                 [["log", "Ins.__getitem__"],
                  ["ret", ["sub", attr(name("self"), "items"), name("i")]]]),
        g.method("insert", "Ins.insert", ["self", "i", "x"], ibody)])
    T.cls(g, "NoIns", body=[
        g.method("__len__", "NoIns.__len__", ["self"], [["ret", lit(0)]]),
        g.method("__getitem__", "NoIns.__getitem__", ["self", "i"],
                 [["raise", call(name("IndexError"), lit("e"))]])])
    T.cls(g, "BadIns", body=[["assign", "insert", lit(5)]])
    # A list subclass whose insert is overridden (PyList_CheckExact is false).
    T.cls(g, "LSub", bases=[name("list")], body=[
        g.method("insert", "LSub.insert", ["self", "i", "x"],
                 [["log", "LSub.insert"],
                  ["ret", call(attr(name("self"), "append"), name("x"))]])])
    g.main.append(["assign", "a", ["list", [lit(0), lit(1), lit(2), lit(3)]]])
    g.main.append(["assign", "x", lit(r.choice([0, 1, 2, 3, 5, -1]))])
    key = None
    if r.random() < 0.35:
        make_key(g)
        key = name("kf")
    fn = r.choice(["insort_left", "insort_right"])
    for _ in range(r.randrange(1, 4)):
        which = r.random()
        if which < 0.35:
            g.probe(call(name(fn), name("a"), name("x"), kw=([("key", key)] if key else [])))
            g.probe(name("a"))
        elif which < 0.55:
            g.main.append(["assign", "ins", call(name("Ins"))])
            g.main.append(["setattr", name("ins"), "items", ["list", [lit(0), lit(2), lit(4)]]])
            g.probe(call(name(fn), name("ins"), name("x"), kw=([("key", key)] if key else [])))
            g.probe(attr(name("ins"), "items"))
        elif which < 0.7:
            g.main.append(["assign", "ni", call(name("NoIns"))])
            g.probe(call(name(fn), name("ni"), name("x")))
        elif which < 0.8:
            g.main.append(["assign", "bi", call(name("BadIns"))])
            g.probe(call(name(fn), name("bi"), name("x"), lit(0), lit(0)))
        elif which < 0.9:
            g.main.append(["assign", "ls", call(name("LSub"), ["list", [lit(0), lit(2), lit(4)]])])
            g.probe(call(name(fn), name("ls"), name("x"), kw=([("key", key)] if key else [])))
            g.probe(name("ls"))
        else:
            g.probe(call(name(fn), ["tuple", [lit(0), lit(1)]], name("x")))


def fam_mixed(g):
    r = g.rng
    if r.random() < 0.5:
        fam_lists(g)
    else:
        fam_cmp(g)
    fam_seq(g)


FAMILIES = [fam_lists, fam_lists, fam_conv, fam_seq, fam_cmp, fam_insort, fam_mixed]


def gen_case(rng):
    g = T.G(rng)
    rng.choice(FAMILIES)(g)
    return {"mod": "bisect", "fn": "scenario", "codes": g.codes, "main": g.main}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
