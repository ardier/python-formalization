"""Focused differential test for the changed Modules/_functoolsmodule.c rows:
partial_new, partial_call, partial_setvectorcall, keyobject_call, _functools_cmp_to_key_impl,
_functools_reduce_impl, lru_cache_new, cache_info, lru_cache_reduce/copy/deepcopy, dealloc.

Usage: ROWS_ONLY=<fn> python3 difftest/functools_rows_diff.py --cases N --seed S
"""
import collections
import copy
import functools
import operator
import os
import sys
import weakref

import common

import _functools

ONLY = os.environ.get("ROWS_ONLY", "keyobject_call")


def py_res(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


PH = functools.Placeholder


class TupSub(tuple):
    def __new__(cls, raw, it):
        return tuple.__new__(cls, raw)

    def __init__(self, raw, it):
        self.it = it

    def __iter__(self):
        return iter(self.it)

    def __len__(self):
        return len(self.it)

    def __bool__(self):
        return bool(self.it)

    def __getitem__(self, i):
        return self.it[i]


def set_state(p, func, raw_ph, items, kw):
    raw = [PH] * raw_ph + [0]
    p.__setstate__((func, TupSub(raw, items), dict(kw) if kw else None, None))


def base_call(args, kw):
    return [0, list(args), [[k, v] for k, v in kw.items()]]


class Base:
    def __call__(self, *args, **kw):
        return base_call(args, kw)


BASE = Base()


class RaisingIter:
    def __init__(self, xs, exc):
        self.xs, self.exc = xs, exc

    def __iter__(self):
        return self

    def __next__(self):
        if self.xs:
            return self.xs.pop(0)
        raise self.exc


class Info:
    def __init__(self, *a):
        self.a = list(a)


class BadInfo:
    def __init__(self, *a):
        raise ValueError("ci")


class BadBool:
    def __bool__(self):
        raise RuntimeError("bool")


class Drop:
    LOG = []

    def __del__(self):
        Drop.LOG.append("drop")


class CB:
    def __init__(self, name, raises):
        self.name, self.raises = name, raises

    def __call__(self, ref):
        Drop.LOG.append(self.name)
        if self.raises:
            raise ValueError(self.name)


def _unraisable(u):
    Drop.LOG.append("U:" + str(u.exc_value))


IDX_CLASSES = {}


def idx_class(name, kind, n):
    key = (name, kind, n)
    if key not in IDX_CLASSES:
        if kind == "error":
            def __index__(self):
                raise ValueError("idx")
        else:
            def __index__(self):
                return n
        IDX_CLASSES[key] = type(name, (), {"__index__": __index__})
    return IDX_CLASSES[key]()


class _A:
    def __hash__(self):
        return 7

    def __eq__(self, other):
        return isinstance(other, (_A, _B))


class _B:
    def __hash__(self):
        return 7

    def __eq__(self, other):
        return isinstance(other, (_A, _B))


# ---------------------------------------------------------------- generators

def gen_partial_new(rng):
    inner_kind = rng.choice(["partial", "partial", "partial", "partial_dict", "none"])
    callable_ = rng.random() < 0.95
    inner_len = rng.randint(0, 3)
    inner_args = [rng.choice([rng.randint(0, 5), "PH"]) for _ in range(inner_len)]
    if inner_args and rng.random() < 0.8:
        inner_args[-1] = rng.randint(0, 5)
    actual_ph = inner_args.count("PH")
    inner_ph = actual_ph if inner_kind == "partial_dict" else actual_ph + rng.choice([0, 0, 1, 2])
    inner_kw = {rng.choice(["a", "b", "c"]): rng.randint(0, 5) for _ in range(rng.randint(0, 2))}
    args = [rng.choice([rng.randint(0, 5), "PH"]) for _ in range(rng.randint(0, 3))]
    kw = {}
    if rng.random() < 0.85:
        if args and rng.random() < 0.1:
            args[-1] = "PH"
        for _ in range(rng.randint(0, 2)):
            kw[rng.choice(["a", "b", "c", "d"])] = rng.randint(0, 5)
        if rng.random() < 0.05:
            kw[rng.choice(["a", "b"])] = "PH"
    return {"mod": "corelibs", "fn": "functools.rows_partial_new", "base": 0,
            "nofunc": rng.random() < 0.05, "callable": callable_, "innerKind": inner_kind,
            "inner_args": inner_args, "inner_kw": [[k, v] for k, v in inner_kw.items()],
            "inner_ph": inner_ph, "args": args, "kw": [[k, v] for k, v in kw.items()],
            "merge": "ok", "call_args": [101, 102, 103, 104, 105, 106, 107, 108]}


def run_partial_new(c):
    base = BASE

    args = [PH if x == "PH" else x for x in c["args"]]
    kw = {k: (PH if v == "PH" else v) for k, v in c["kw"]}
    inner_kw = dict(c["inner_kw"])
    inner_args = [PH if x == "PH" else x for x in c["inner_args"]]
    if not c["callable"]:
        func = 5
    elif c["innerKind"] == "none":
        func = base
    else:
        inner = functools.partial(base)
        set_state(inner, base, c["inner_ph"], inner_args, inner_kw)
        if c["innerKind"] == "partial_dict":
            inner.__dict__["x"] = 1
        func = inner

    if c.get("nofunc"):
        return py_res(lambda: functools.partial())
    def go():
        r = functools.partial(func, *args, **kw)
        if c["innerKind"] in ("partial", "partial_dict") and c["callable"]:
            fn = "partial" if r.func is func else "base"
        else:
            fn = "base"
        out_args = ["PH" if x is PH else x for x in r.args]
        out_kw = [[k, v] for k, v in r.keywords.items()]
        call = py_res(lambda: r(*c["call_args"]))
        return {"fn": fn, "args": out_args, "kw": out_kw, "call": call}
    return py_res(go)


def gen_partial_call(rng):
    pargs = [rng.choice([rng.randint(0, 5), "PH"]) for _ in range(rng.randint(0, 4))]
    if pargs and rng.random() < 0.8:
        pargs[-1] = rng.randint(0, 5)
    actual = pargs.count("PH")
    ph = actual + rng.choice([0, 0, 1, 2])
    pkw = [[k, rng.randint(0, 5)] for k in rng.sample(["a", "b", "c"], rng.randint(0, 2))]
    nargs = rng.randint(ph, ph + 3)
    args = [rng.randint(10, 20) for _ in range(nargs)]
    kw = [[k, rng.randint(30, 40)] for k in rng.sample(["a", "b", "c", "d"], rng.randint(0, 2))]
    return {"mod": "corelibs", "fn": "functools.rows_partial_call", "base": 0,
            "pargs": pargs, "pkw": pkw, "ph": ph, "args": args, "kw": kw, "merge": "ok"}


def run_partial_call(c):
    base = BASE

    p = functools.partial(base)
    pargs = [PH if x == "PH" else x for x in c["pargs"]]
    set_state(p, base, c["ph"], pargs, dict(c["pkw"]))
    kw = dict(c["kw"])
    return py_res(lambda: p(*c["args"], **kw))


def gen_partial_setvectorcall(rng):
    return {"mod": "corelibs", "fn": "functools.rows_partial_setvectorcall",
            "fnKind": rng.choice(["func", "obj", "raise"]),
            "args": [rng.randint(0, 9) for _ in range(rng.randint(0, 4))],
            "kw": [[k, rng.randint(0, 9)] for k in rng.sample(["a", "b", "c"], rng.randint(0, 2))]}


def run_partial_setvectorcall(c):
    def base(*args, **kw):
        return base_call(args, kw)

    class Obj:
        def __call__(self, *args, **kw):
            return base_call(args, kw)

    def raiser(*args, **kw):
        raise ValueError("x")

    fn = {"func": base, "obj": Obj(), "raise": raiser}[c["fnKind"]]
    p = functools.partial(fn, 7)
    kw = dict(c["kw"])
    return py_res(lambda: p(*c["args"], **kw))


def gen_keyobject_call(rng):
    pos = [rng.randint(0, 9) for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]
    keys = rng.sample(["obj", "x", "y"], rng.choice([0, 0, 1, 1, 2]))
    kw = [[k, rng.randint(0, 9)] for k in keys]
    return {"mod": "corelibs", "fn": "functools.rows_keyobject_call", "pos": pos, "kw": kw}


def run_keyobject_call(c):
    K = functools.cmp_to_key(lambda a, b: a - b)
    k = K(0)
    kw = dict(c["kw"])
    return py_res(lambda: k(*c["pos"], **kw).obj)


def gen_cmp_to_key(rng):
    return {"mod": "corelibs", "fn": "functools.rows_cmp_to_key",
            "x": rng.randint(0, 9), "y": rng.randint(0, 9),
            "op": rng.choice(["lt", "le", "eq", "ne", "gt", "ge"])}


def run_cmp_to_key(c):
    K = functools.cmp_to_key(lambda a, b: a - b)
    k = K(c["y"])
    ops = {"lt": operator.lt, "le": operator.le, "eq": operator.eq, "ne": operator.ne,
           "gt": operator.gt, "ge": operator.ge}
    try:
        obj_none = K.obj is None
    except AttributeError:
        obj_none = True
    cmp_r = py_res(lambda: ops[c["op"]](K, k))
    call_r = py_res(lambda: K(c["x"]).obj)
    chain_r = py_res(lambda: K(c["x"])(c["y"]).obj)
    sig = getattr(K, "__text_signature__", None)
    return {"ok": [obj_none, cmp_r, call_r, chain_r, sig]}


class MyStopIteration(StopIteration):
    pass


class MyTypeError(TypeError):
    pass


class MyTypeError(Exception):
    pass


class MyStopIteration(Exception):
    pass


class FakeTypeError(Exception):
    pass


class BadIter:
    def __init__(self, cls):
        self.cls = cls

    def __iter__(self):
        raise self.cls("mine")


# Names deliberately unrelated to their base classes: the model must test the MRO
# (PyErr_ExceptionMatches), not a name suffix.
ERR_CLASSES = {
    "ValueError": ValueError,
    "Done": type("Done", (StopIteration,), {}),
    "Zed": type("Zed", (StopIteration,), {}),
    "BadIter": type("BadIter", (TypeError,), {}),
    "MyTypeError": MyTypeError,
    "FakeTypeError": FakeTypeError,
    "MyStopIteration": MyStopIteration,
}


def gen_reduce(rng):
    initial = rng.choice(["null", "int", "int", "sent"])
    xs = [] if initial == "sent" else [rng.randint(0, 9) for _ in range(rng.randint(0, 6))]
    err = rng.choice(list(ERR_CLASSES))
    cls = ERR_CLASSES[err]
    return {"mod": "corelibs", "fn": "functools.rows_reduce", "xs": xs,
            "iter": rng.choice(["ok", "ok", "ok", "raising", "raising", "baditer"]),
            "errName": err, "errMsg": "mine",
            "errMro": [c.__name__ for c in cls.__mro__],
            "initial": initial, "initval": rng.randint(0, 9),
            "kind": rng.choice(["add", "sub"]),
            "keep": rng.choice(["never", "always", "even", "gt"]),
            "bad": rng.choice([None, None, None, 5])}


def run_reduce(c):
    trace = []
    stored = []
    bad = c["bad"]
    kind = c["kind"]
    cond = c["keep"]

    def keep_f(a, b):
        if cond == "always":
            return True
        if cond == "even":
            return (a + b) % 2 == 0
        if cond == "gt":
            return a > b
        return False

    def f(*args):
        trace.append(list(args))
        if keep_f(args[0], args[1]):
            stored.append(args)
        if bad is not None and args[1] == bad:
            raise ValueError("f")
        return args[0] + args[1] if kind == "add" else args[0] - args[1]

    cls = ERR_CLASSES[c["errName"]]
    if c["iter"] == "raising":
        seq = RaisingIter(list(c["xs"]), cls(c["errMsg"]))
    elif c["iter"] == "baditer":
        seq = BadIter(cls)
    else:
        seq = list(c["xs"])
    if c["initial"] == "null":
        r = py_res(lambda: _functools.reduce(f, seq))
    elif c["initial"] == "int":
        r = py_res(lambda: _functools.reduce(f, seq, c["initval"]))
    else:
        r = py_res(lambda: _functools.reduce(f, seq, functools._initial_missing))
        if r.get("ok") is functools._initial_missing:
            r = {"ok": "SENT"}
    return {"ok": {"result": r, "trace": trace, "stored": [[x for x in t] for t in stored]}}


def gen_lru_new(rng):
    maxkind = rng.choice(["none", "index", "index", "index", "other"])
    idxkind = rng.choice(["int", "int", "int", "error"])
    n = rng.choice([0, 0, 1, 2, 3, -1, -5, 128, 2 ** 63 - 1, 2 ** 63, -2 ** 63 - 1, 2 ** 70, -2 ** 70])
    return {"mod": "corelibs", "fn": "functools.rows_lru_new",
            "typed": rng.choice(["ok_true", "ok_false", "ok_false", "error"]),
            "callable": rng.random() < 0.9,
            "maxkind": maxkind, "idxname": rng.choice(["Idx", "MyIdx"]),
            "idx": idxkind, "n": n,
            "other": rng.choice(["str", "float", "list", "strnum"])}


def run_lru_new(c):
    typed = {"ok_true": True, "ok_false": False, "error": BadBool()}[c["typed"]]
    calls = [0]

    def f(x):
        calls[0] += 1
        return x

    func = f if c["callable"] else 5
    if c["maxkind"] == "none":
        maxsize = None
    elif c["maxkind"] == "other":
        maxsize = {"str": "x", "float": 1.5, "list": [1], "strnum": "3"}[c["other"]]
    else:
        maxsize = idx_class(c["idxname"], c["idx"], c["n"])

    def go():
        w = _functools._lru_cache_wrapper(func, maxsize, typed, Info)
        ci = w.cache_info().a
        mx = ci[2]
        if mx is None:
            mode, maxval = "infinite", -1
        elif mx == 0:
            mode, maxval = "uncached", 0
        else:
            mode, maxval = "bounded:%d" % mx, mx
        if mode == "uncached":
            t = None
        else:
            calls[0] = 0
            w(_A())
            w(_B())
            t = calls[0] == 2
        return {"typed": t, "mode": mode, "maxsize": maxval}
    return py_res(go)


def gen_cache_info(rng):
    return {"mod": "corelibs", "fn": "functools.rows_cache_info",
            "maxsize": rng.choice([None, None, 0, 1, 2, 3, -1]),
            "keys": [rng.randint(0, 3) for _ in range(rng.randint(0, 7))],
            "callInfo": rng.choice(["ok", "ok", "raise"])}


def run_cache_info(c):
    mx = c["maxsize"]
    info_cls = BadInfo if c["callInfo"] == "raise" else Info
    w = _functools._lru_cache_wrapper(lambda x: x, mx, False, info_cls)
    for k in c["keys"]:
        w(k)
    r = py_res(lambda: w.cache_info().a)
    if "ok" in r:
        a = r["ok"]
        r = {"ok": [a[0], a[1], None if a[2] is None else a[2], a[3]]}
    return r


def gen_lru_reduce_copy(rng):
    return {"mod": "corelibs", "fn": "functools.rows_lru_reduce_copy",
            "q": rng.choice(["", "", "Q1", "f"]), "seed": rng.randint(0, 99)}


def run_lru_reduce_copy(c):
    w = _functools._lru_cache_wrapper(lambda x: x, 2, False, Info)
    if c["q"] != "":
        w.__qualname__ = c["q"]
    r = py_res(lambda: w.__reduce__())
    same = copy.copy(w) is w
    deep = copy.deepcopy(w) is w
    return {"ok": [r, same, deep]}


PDROP_LOG = []


class PDrop:
    def __init__(self, name):
        self.name = name

    def __call__(self, *a, **k):
        return None

    def __del__(self):
        PDROP_LOG.append(self.name)


class PCB:
    def __init__(self, name, raises):
        self.name, self.raises = name, raises

    def __call__(self, ref):
        PDROP_LOG.append(self.name)
        if self.raises:
            raise ValueError(self.name)


def _punraisable(u):
    PDROP_LOG.append("U:" + str(u.exc_value))


def gen_partial_dealloc(rng):
    m = rng.choice([0, 0, 1, 2, 3, 5])
    return {"mod": "corelibs", "fn": "functools.rows_partial_dealloc",
            "weakrefs": [{"name": f"c{i}", "raises": rng.random() < 0.3} for i in range(m)]}


def run_partial_dealloc(c):
    PDROP_LOG.clear()
    old = sys.unraisablehook
    sys.unraisablehook = _punraisable
    try:
        p = functools.partial(PDrop("fn"), PDrop("args"), k=PDrop("kw"))
        p.d = PDrop("dict")
        wrs = [weakref.ref(p, PCB(x["name"], x["raises"])) for x in c["weakrefs"]]
        del p, wrs
        return {"ok": list(PDROP_LOG)}
    finally:
        sys.unraisablehook = old


def gen_lru_dealloc(rng):
    m = rng.choice([0, 0, 1, 2, 3, 5])
    return {"mod": "corelibs", "fn": "functools.rows_lru_dealloc",
            "weakrefs": [{"name": f"c{i}", "raises": rng.random() < 0.3} for i in range(m)]}


def run_lru_dealloc(c):
    Drop.LOG.clear()
    old = sys.unraisablehook
    sys.unraisablehook = _unraisable
    try:
        w = _functools._lru_cache_wrapper(lambda x: Drop(), 2, False, Info)
        w(1)
        wrs = [weakref.ref(w, CB(x["name"], x["raises"])) for x in c["weakrefs"]]
        del w, wrs
        return {"ok": list(Drop.LOG)}
    finally:
        sys.unraisablehook = old


def gen_placeholder(rng):
    return {"mod": "corelibs", "fn": "functools.placeholder", "twin": "c",
            "name": rng.choice(["X", "Sub"]), "nargs": rng.choice([0, 0, 1])}


def run_placeholder(c):
    m = functools
    a = m._PlaceholderType()
    b = m.Placeholder

    def sub():
        type(m._PlaceholderType)(c["name"], (m._PlaceholderType,), {})
    r = py_res(lambda: m._PlaceholderType(*[1] * c["nargs"]) is a)
    if "exc" in r and "positional argument" in r["msg"]:
        r["msg"] = "~takes 1 positional argument"
    return {"ok": [a is b, repr(a), a.__reduce__(), py_res(sub), r]}


def gen_lru_call(rng):
    return {"mod": "corelibs", "fn": "functools.rows_lru_call",
            "maxsize": rng.choice([None, None, 0, -1, 1, 2, 3]),
            "key": rng.randint(0, 5), "raise": rng.random() < 0.2}


def run_lru_call(c):
    def f(x):
        if c["raise"]:
            raise ValueError("f")
        return x
    mx = c["maxsize"]
    w = _functools._lru_cache_wrapper(f, mx, False, Info)
    r1 = py_res(lambda: w(c["key"]))
    ci1 = w.cache_info().a
    mxout = -1 if ci1[2] is None else ci1[2]
    r2 = py_res(lambda: w(c["key"]))
    ci2 = w.cache_info().a
    return {"ok": [r1, ci1[0], ci1[1], mxout, ci1[3], r2, ci2[0], ci2[1], ci2[3]]}


GENS = {
    "partial_new": gen_partial_new,
    "partial_call": gen_partial_call,
    "partial_setvectorcall": gen_partial_setvectorcall,
    "keyobject_call": gen_keyobject_call,
    "cmp_to_key": gen_cmp_to_key,
    "reduce": gen_reduce,
    "lru_new": gen_lru_new,
    "cache_info": gen_cache_info,
    "lru_reduce_copy": gen_lru_reduce_copy,
    "lru_dealloc": gen_lru_dealloc,
    "partial_dealloc": gen_partial_dealloc,
    "lru_call": gen_lru_call,
    "placeholder": gen_placeholder,
}
RUNS = {
    "partial_new": run_partial_new,
    "partial_call": run_partial_call,
    "partial_setvectorcall": run_partial_setvectorcall,
    "keyobject_call": run_keyobject_call,
    "cmp_to_key": run_cmp_to_key,
    "reduce": run_reduce,
    "lru_new": run_lru_new,
    "cache_info": run_cache_info,
    "lru_reduce_copy": run_lru_reduce_copy,
    "lru_dealloc": run_lru_dealloc,
    "partial_dealloc": run_partial_dealloc,
    "lru_call": run_lru_call,
    "placeholder": run_placeholder,
}


def gen_case(rng):
    return GENS[ONLY](rng)


def run_python(case):
    if "rows_" in case["fn"]:
        return RUNS[case["fn"].split("rows_", 1)[1]](case)
    return run_placeholder(case)


if __name__ == "__main__":
    common.main(gen_case, run_python)
