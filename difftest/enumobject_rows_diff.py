"""Differential test: the `Objects/enumobject.c` row models in
lean/PyLean/Bytecode/EnumRows.lean against CPython 3.15.2.

Families (select one with ONLY=<fn>):
  enum_check, enum_reduce, rev_new, rev_vectorcall, rev_next, rev_len,
  rev_reduce, rev_setstate.
"""

import os
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import common

ONLY = os.environ.get("ONLY")
M = sys.maxsize
EXC = {"ValueError": ValueError, "RuntimeError": RuntimeError, "TypeError": TypeError,
       "KeyError": KeyError, "IndexError": IndexError, "StopIteration": StopIteration}


class Done(IndexError):
    pass


class MyIndexError(Exception):
    pass


class FakeIndexError(Exception):
    pass


EXC["MyIndexError"] = MyIndexError
EXC["Done"] = Done
EXC["FakeIndexError"] = FakeIndexError


class StrSub(str):
    pass


def exc_of(e):
    return {"exc": type(e).__name__, "msg": str(e)}


# ---------------------------------------------------------------- enum_check

def make_kw(text, mode, strtext, exc, msg):
    if mode == "exact":
        return text
    if mode == "sub":
        return StrSub(text)
    if mode == "custom":
        class C(str):
            def __str__(self):
                return strtext
        return C(text)
    cls = EXC[exc]

    class R(str):
        def __str__(self):
            raise cls(msg)
    return R(text)


_VEC = None


def py_vectorcall(callable_, pos, kwnames, kwvals):
    global _VEC
    if _VEC is None:
        import ctypes
        f = ctypes.pythonapi.PyObject_Vectorcall
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.py_object), ctypes.c_size_t,
                      ctypes.py_object]
        _VEC = f
    import ctypes
    args = list(pos) + list(kwvals)
    arr = (ctypes.py_object * max(len(args), 1))(*args) if args else (ctypes.py_object * 1)()
    return _VEC(callable_, arr, len(pos), tuple(kwnames))


def run_enum_check(c):
    kw = make_kw(c["kwtext"], c["strmode"], c.get("strtext", ""), c.get("exc", "ValueError"),
                 c.get("msg", "boom"))
    if c["name"] == "start":
        pos, kwvals = [[1, 2]], [0]
    else:
        pos, kwvals = [], [[1, 2]]
    try:
        res = py_vectorcall(enumerate, pos, (kw,), kwvals)
        return {"ok": "enumerate" if isinstance(res, enumerate) else type(res).__name__}
    except Exception as e:
        return exc_of(e)


# ---------------------------------------------------------------- enum_reduce

class EndlessIt:
    def __iter__(self):
        return self

    def __next__(self):
        return 0


def run_enum_reduce(c):
    start = int(c["start"])
    n = c["n"]
    it = EndlessIt()
    e = enumerate(it, start)
    for _ in range(n):
        next(e)
    red = e.__reduce__()
    return {"ok": [red[0] is enumerate, len(red), len(red[1]), red[1][0] is it, str(red[1][1])]}


# ---------------------------------------------------------------- rev_new / rev_vectorcall

class Seq:
    def __init__(self, n):
        self.n = n

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        if i < 0 or i >= self.n:
            raise IndexError("out")
        return i


class SeqLen:
    def __init__(self, mode, exc="ValueError", msg="len"):
        self.mode, self.exc, self.msg = mode, exc, msg

    def __len__(self):
        if self.mode == "bool":
            return True
        if self.mode == "raise":
            raise EXC[self.exc](self.msg)
        if self.mode == "neg":
            return -1
        if self.mode == "str":
            return "x"
        if self.mode == "float":
            return 1.5
        if self.mode == "huge":
            return 2 ** 63
        return 0

    def __getitem__(self, i):
        raise IndexError("out")


def make_rev_new_obj(c):
    kind = c["kind"]
    n = c["n"]
    exc, msg = c.get("exc", "ValueError"), c.get("msg", "len")
    if kind == "seq" or kind == "subclass_reversed":
        return Seq(n)
    if kind.startswith("seq_len_"):
        return SeqLen(kind[len("seq_len_"):], exc, msg)
    if kind == "notseq":
        class NotSeq:
            def __len__(self):
                return 0
        return NotSeq()
    if kind == "custom_ret_int":
        class C:
            def __reversed__(self):
                return 42
        return C()
    if kind == "custom_ret_str":
        class C:
            def __reversed__(self):
                return "abc"
        return C()
    if kind == "custom_ret_none":
        class C:
            def __reversed__(self):
                return None
        return C()
    if kind == "custom_raise":
        cls = EXC[exc]

        class C:
            def __reversed__(self):
                raise cls(msg)
        return C()
    if kind == "custom_none":
        class CustomNone:
            __reversed__ = None
        return CustomNone()
    if kind == "custom_prop_raise":
        class P:
            @property
            def __reversed__(self):
                raise RuntimeError("prop")
        return P()
    if kind == "instance_attr":
        class A:
            pass
        a = A()
        a.__reversed__ = lambda: 42
        return a
    if kind == "list":
        return [1, 2, 3]
    if kind == "dict":
        return {1: 2}
    if kind == "range":
        return range(3)
    if kind == "str":
        return "ab"
    if kind == "tuple":
        return (1, 2, 3)
    if kind == "set":
        return {1, 2}
    if kind == "int":
        return 5
    if kind == "none":
        return None
    raise AssertionError(kind)


def norm_new(r, seqtok):
    if isinstance(r, reversed):
        red = r.__reduce__()
        idx = red[2] if len(red) == 3 else -1
        return ["made", type(r).__name__, str(idx), seqtok]
    if r is None:
        return ["other", "None"]
    if isinstance(r, bool):
        return ["other", str(int(r))]
    if isinstance(r, int):
        return ["other", str(r)]
    if isinstance(r, str):
        return ["other", r]
    return ["other", "type:" + type(r).__name__]


def run_rev_new(c):
    obj = make_rev_new_obj(c)
    if c["kind"] == "subclass_reversed":
        class R(reversed):
            pass
        tp = R
    else:
        tp = reversed
    try:
        r = tp(obj)
        return {"ok": norm_new(r, c["seqtok"])}
    except Exception as e:
        return exc_of(e)


def run_rev_vectorcall(c):
    seq = Seq(c["n"])
    args = [seq] * c["nargs"]
    kws = c["kws"]
    try:
        if kws is not None and len(kws) > 0:
            res = reversed(*args, **{k: 0 for k in kws})
        elif c.get("emptykw") and c["nargs"] == 1:
            res = py_vectorcall(reversed, args, (), [])
        else:
            res = reversed(*args)
        return {"ok": norm_new(res, "seq")}
    except Exception as e:
        return exc_of(e)


# ---------------------------------------------------------------- rev_next

def run_rev_next(c):
    script = c["script"]
    n = c["n"]

    class S:
        def __len__(self):
            return n

        def __getitem__(self, i):
            if i < 0 or i >= n:
                raise IndexError("out")
            e = script[i]
            if isinstance(e, int):
                return e
            raise EXC[e["exc"]](e["msg"])

    it = reversed(S())
    out = []
    for op in c["ops"]:
        if op == "next":
            try:
                out.append(["ok", str(next(it))])
            except StopIteration:
                out.append(["stop"])
            except Exception as e:
                out.append(["exc", type(e).__name__, str(e)])
        elif op == "hint":
            try:
                out.append(["hint", it.__length_hint__()])
            except Exception as e:
                out.append(["exc", type(e).__name__, str(e)])
        else:
            red = it.__reduce__()
            if len(red) == 3:
                out.append(["live", red[2]])
            else:
                out.append(["done"])
    return {"ok": out}


# ---------------------------------------------------------------- rev_len

class SeqLen2:
    def __init__(self, n0):
        self.n = n0
        self.mode = ("ok", n0)
        self.exc, self.msg = "ValueError", "len"
        self.calls = 0

    def __len__(self):
        self.calls += 1
        m = self.mode
        if m[0] == "ok":
            return m[1]
        if m[0] == "bool":
            return True
        if m[0] == "raise":
            raise EXC[self.exc](self.msg)
        if m[0] == "neg":
            return -1
        if m[0] == "str":
            return "x"
        if m[0] == "float":
            return 1.5
        if m[0] == "huge":
            return 2 ** 63
        raise AssertionError(m)

    def __getitem__(self, i):
        if i < 0 or i >= self.n:
            raise IndexError("out")
        return i


def test_mode(c):
    mode = c.get("mode", c.get("lenmode"))
    return (mode, c.get("k", 0))


def run_rev_len(c):
    kind = c["rokind"]
    if kind == "empty_seq":
        seq = SeqLen2(0)
        it = reversed(seq)
    elif kind == "exhausted":
        seq = SeqLen2(1)
        it = reversed(seq)
        next(it)
        try:
            next(it)
        except StopIteration:
            pass
    else:
        seq = SeqLen2(c["n"])
        it = reversed(seq)
        it.__setstate__(c["idx"])
    seq.mode = test_mode(c)
    seq.exc, seq.msg = c.get("exc", "ValueError"), c.get("msg", "len")
    seq.calls = 0
    try:
        inner = {"ok": it.__length_hint__()}
    except Exception as e:
        inner = exc_of(e)
    return {"ok": [inner, seq.calls]}


# ---------------------------------------------------------------- rev_reduce

def run_rev_reduce(c):
    kind = c["kind"]
    n = c["n"]
    seq = Seq(n)
    if kind == "subclass":
        class R(reversed):
            pass
        it = R(seq)
    else:
        it = reversed(seq)
    if kind == "live" and c.get("idx") is not None:
        it.__setstate__(c["idx"])
    if kind == "exhausted":
        for _ in range(n + 1):
            try:
                next(it)
            except StopIteration:
                break
    red = it.__reduce__()
    if len(red) == 3:
        return {"ok": ["live", type(it).__name__, len(red), len(red[1]), red[1][0] is seq, red[2]]}
    return {"ok": ["done", type(it).__name__, len(red), len(red[1]), red[1][0] == ()]}


# ---------------------------------------------------------------- rev_setstate

def run_rev_setstate(c):
    kind = c["rokind"]
    if kind == "empty":
        seq = SeqLen2(0)
        it = reversed(seq)
    elif kind == "exhausted":
        seq = SeqLen2(1)
        it = reversed(seq)
        next(it)
        try:
            next(it)
        except StopIteration:
            pass
    else:
        seq = SeqLen2(c["n"])
        it = reversed(seq)
    seq.mode = test_mode(c)
    seq.exc, seq.msg = c.get("exc", "ValueError"), c.get("msg", "len")
    seq.calls = 0
    argkind = c["argkind"]
    arg = int(c["arg"])
    idx_calls = 0
    if argkind == "int":
        argobj = arg
    elif argkind == "bool":
        argobj = bool(arg)
    elif argkind == "intsub":
        class IS(int):
            pass
        argobj = IS(arg)
    elif argkind == "str":
        argobj = "x"
    elif argkind == "float":
        argobj = 1.5
    elif argkind == "none":
        argobj = None
    else:
        class Idx:
            def __index__(self):
                nonlocal idx_calls
                idx_calls += 1
                return arg
        argobj = Idx()
    try:
        r = it.__setstate__(argobj)
        assert r is None
        outcome = {"ok": None}
    except Exception as e:
        outcome = exc_of(e)
    red = it.__reduce__()
    state = ["live", red[2]] if len(red) == 3 else ["done"]
    return {"ok": [outcome, seq.calls, idx_calls, state]}


# ---------------------------------------------------------------- generation

def gen_case(r):
    fn = ONLY or r.choice(["enum_check", "enum_reduce", "rev_new", "rev_new",
                           "rev_vectorcall", "rev_next", "rev_len", "rev_reduce",
                           "rev_setstate"])
    c = {"mod": "bytecode", "fn": fn}
    if fn == "enum_check":
        name = r.choice(["start", "iterable"])
        text = r.choice(["start", "x", "start ", "START", "starts", "", "st\u00e4rt",
                         "iterable", "iterabl", "Iterable"])
        mode = r.choice(["exact", "exact", "sub", "sub", "custom", "custom", "raise"])
        c.update(name=name, kwtext=text, strmode=mode,
                 strtext=r.choice(["K!", "start", "x", "", "st\u00e4rt"]),
                 exc=r.choice(["RuntimeError", "ValueError"]), msg=r.choice(["boom", "str"]))
        return c
    if fn == "enum_reduce":
        start = r.choice([0, 1, -1, 2, M - 2, M - 1, M, M + 1, -M - 2, -M - 1, -M,
                          2 ** 64, -2 ** 64, 10 ** 20, r.randint(-1000, 1000)])
        c.update(start=str(start), n=r.randint(0, 8))
        return c
    if fn == "rev_new":
        kind = r.choice(["seq", "seq", "seq_len_bool", "seq_len_raise", "seq_len_neg",
                         "seq_len_str", "seq_len_float", "seq_len_huge", "notseq",
                         "custom_ret_int", "custom_ret_str", "custom_ret_none", "custom_raise",
                         "custom_none", "custom_prop_raise", "instance_attr", "list", "dict",
                         "range", "str", "tuple", "set", "int", "none", "subclass_reversed"])
        n = r.randint(0, 5)
        seqtok = "seq" if kind in ("seq", "subclass_reversed") or kind.startswith("seq_len_") \
            else {"str": "str", "tuple": "tuple"}.get(kind, "none")
        c.update(kind=kind, n=n, seqtok=seqtok,
                 exc=r.choice(["ValueError", "RuntimeError"]), msg=r.choice(["len", "boom"]))
        return c
    if fn == "rev_vectorcall":
        nargs = r.choice([0, 0, 1, 1, 1, 1, 2, 3])
        kws = r.choice([None, None, None, [], ["seq"], ["x"], ["seq", "x"], ["x", "seq"]])
        emptykw = (r.random() < 0.15) and (kws is None or kws == [])
        c.update(nargs=nargs, kws=kws, emptykw=emptykw, n=r.randint(0, 5))
        return c
    if fn == "rev_next":
        n = r.randint(0, 6)
        script = []
        for _ in range(n):
            if r.random() < 0.45:
                script.append(r.choice([0, 1, 2, 7, -1, 10]))
            else:
                e = r.choice([
                    {"exc": "IndexError", "msg": "out"},
                    {"exc": "StopIteration", "msg": "st"},
                    {"exc": "MyIndexError", "msg": "sub"},
                    {"exc": "Done", "msg": "done"},
                    {"exc": "FakeIndexError", "msg": "fake"},
                    {"exc": "ValueError", "msg": "v"},
                    {"exc": "RuntimeError", "msg": "r"},
                    {"exc": "TypeError", "msg": "t"}])
                e["mro"] = [c.__name__ for c in EXC[e["exc"]].__mro__]
                script.append(e)
        ops = [r.choice(["next", "next", "next", "hint", "reduce"]) for _ in range(r.randint(1, 9))]
        c.update(n=n, script=script, ops=ops)
        return c
    if fn == "rev_len":
        rokind = r.choice(["live", "live", "live", "empty_seq", "exhausted"])
        if rokind == "live":
            n = r.randint(1, 8)
            idx = r.randint(0, n - 1)
        elif rokind == "empty_seq":
            n, idx = 0, 0
        else:
            n, idx = 1, 0
        mode = r.choice(["ok", "ok", "ok", "bool", "raise", "neg", "str", "float", "huge"])
        c.update(mode=mode, k=r.randint(0, 12), exc=r.choice(["ValueError", "RuntimeError"]),
                 msg=r.choice(["len", "boom"]), rokind=rokind, n=n, idx=idx)
        return c
    if fn == "rev_reduce":
        kind = r.choice(["live", "live", "empty", "exhausted", "subclass"])
        if kind == "live":
            n = r.randint(1, 5)
            idx = r.choice([None, None, r.randint(0, n - 1)])
        elif kind == "empty":
            n, idx = 0, None
        elif kind == "exhausted":
            n, idx = r.randint(1, 5), None
        else:
            n, idx = r.randint(0, 5), None
        c.update(kind=kind, n=n, idx=idx)
        return c
    # rev_setstate
    argkind = r.choice(["int", "int", "bool", "intsub", "str", "float", "none", "index"])
    if argkind in ("bool",):
        arg = r.choice([0, 1])
    elif argkind in ("int", "intsub", "index"):
        arg = r.choice([0, 1, -1, 2, -5, M - 1, M, M + 1, -M - 1, -M, -M - 2,
                        2 ** 64, -2 ** 64, r.randint(-50, 50)])
    else:
        arg = 0
    rokind = r.choice(["live", "live", "empty", "exhausted"])
    n = r.randint(1, 6) if rokind == "live" else (0 if rokind == "empty" else 1)
    lenmode = r.choice(["ok", "ok", "ok", "bool", "raise", "neg", "str", "float", "huge"])
    c.update(argkind=argkind, arg=str(arg), rokind=rokind, n=n, lenmode=lenmode,
             k=r.randint(0, 10), exc=r.choice(["ValueError", "RuntimeError"]),
             msg=r.choice(["len", "boom"]))
    return c


def run_python(c):
    return {
        "enum_check": run_enum_check,
        "enum_reduce": run_enum_reduce,
        "rev_new": run_rev_new,
        "rev_vectorcall": run_rev_vectorcall,
        "rev_next": run_rev_next,
        "rev_len": run_rev_len,
        "rev_reduce": run_rev_reduce,
        "rev_setstate": run_rev_setstate,
    }[c["fn"]](c)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
