"""Differential test of `builtin_id_impl` (Python/bltinmodule.c:1424-1435): the Lean model vs
CPython 3.15.2.

`id`'s result is the address of its argument -- `PyLong_FromVoidPtr(v)` -- which is a real
process address on the CPython side and the model's own address on the Lean side, so both
traces canonise it to `<id>`. Everything else is compared exactly.

Two case shapes, both `{"mod": "bltin", "fn": "builtin_id_impl"}`:

* a `typeobj` scenario (`"codes"`, `"main"`): classes, instances and probes; a top-level probe
  `id(...)` runs the model (`IdImpl.idModel`). Arguments cover every object kind, the int
  boundaries, empty containers, classes, functions, an instance whose `__repr__`, `__eq__`,
  `__hash__` and `__len__` all log and raise (they may not appear in the trace: `id` runs no
  user code), and wrong argument counts/keywords.
* an audit case (`"arg"`, `"hooks"`): one call in a world whose audit hooks observe the
  `builtins.id` event (`event`, tuple shape, item type, and whether the audited int is the one
  `id` returns) and then either return or raise. The first raising hook aborts the call with
  its exception -- the `PySys_Audit(...) < 0` branch of :1429.

Usage: python3.15 row_diff.py [--cases N] [--seed S]
"""

import re
import sys

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name

# The id int holds a pointer (`PyLong_FromVoidPtr`), so every id in a trace is a non-negative
# int of any magnitude (the CPython side prints the real address, the Lean side the model's;
# both are replaced by `<id>`). These are the int *arguments*: every sign and word-size
# boundary, and ints far beyond 64 bits.
INT_EDGES = [0, 1, -1, 2, -2, 7, 255, 256, 2**31 - 1, 2**31, 2**32 - 1, 2**32,
             2**63 - 1, 2**63, 2**64 - 1, 2**64, 10**100, -(2**63), -(2**63) - 1,
             -(2**64), -(10**100)]


def iv(n):
    """An `int` literal of any size (`typeobj_diff.parseLit`'s "bigint")."""
    return lit(["bigint", str(n)])


# The exception classes an audit hook may raise. `KeyError` is left out: `str(KeyError("m"))`
# is `"'m'"`, not `m`, which `errText` would not reproduce.
HOOK_EXC = {
    "BaseException": BaseException, "Exception": Exception, "TypeError": TypeError,
    "ValueError": ValueError, "RuntimeError": RuntimeError, "LookupError": LookupError,
    "IndexError": IndexError, "AttributeError": AttributeError,
    "OverflowError": OverflowError, "ZeroDivisionError": ZeroDivisionError,
    "MemoryError": MemoryError,
}

MAX_HOOKS = 6

# `sys.addaudithook` cannot be undone, so the hooks are installed once and do nothing unless
# an audit case is being run.
_state = {"hooks": None, "trace": None, "expected": None}


def _make_hook(k):
    def hook(ev, args):
        specs = _state["hooks"]
        if specs is None or k >= len(specs):
            return
        n = len(args)
        item = type(args[0]).__name__ if n == 1 else "<none>"
        eq = n == 1 and args[0] == _state["expected"]
        _state["trace"].append(
            f"hook{k}:event={ev}:n={n}:tup={type(args).__name__}:item={item}:eq={eq}")
        spec = specs[k]
        if spec["act"] == "raise":
            raise HOOK_EXC[spec["exc"]](spec["msg"])
    return hook


for _k in range(MAX_HOOKS):
    sys.addaudithook(_make_hook(_k))


def _arg_value(spec):
    kind = spec["kind"]
    if kind == "none":
        return None
    if kind == "bool":
        return spec["v"]
    if kind == "int":
        return spec["v"]
    if kind == "str":
        return spec["s"]
    return object()


def _run_audit(case):
    """One `id` call with the case's hooks installed: the hooks' log lines and the outcome."""
    trace = []
    arg = _arg_value(case["arg"])
    # The id this call returns, read while disarmed (this `id` call raises the event too).
    expected = id(arg)
    _state.update(hooks=case["hooks"], trace=trace, expected=expected)
    try:
        id(arg)
        trace.append("ret=<id>")
    except BaseException as e:
        trace.append(f"ret=!{type(e).__name__}: {e}")
    finally:
        _state.update(hooks=None, trace=None, expected=None)
    return {"ok": trace}


def _id_probe_tags(main):
    """The tags of the top-level statements that are probes of a call of `id`."""
    return [s[1] for s in main
            if s[0] == "probe" and s[2][0] == "call" and s[2][1] == ["name", "id"]]


_INT = re.compile(r"-?[0-9]+\Z")


def _normalise(tags, line):
    """`p3=<address>` -> `p3=<id>`; an exception line (`p3=!TypeError: ...`) is kept."""
    for tag in tags:
        prefix = tag + "="
        if line.startswith(prefix):
            value = line[len(prefix):]
            if _INT.match(value):
                return prefix + "<id>"
    return line


def _scenario(rng):
    g = T.G(rng)
    pool = [NONE, lit(True), lit(False)]
    pool += [lit(v) for v in (0, 1, -1, 2, "s", "")]
    pool += [iv(v) for v in INT_EDGES]
    pool += [lit("\u00e9" * rng.choice([1, 40, 80])), lit("a" * rng.choice([1, 200])),
             ["tuple", []], ["tuple", [lit(1), lit("a")]],
             ["list", []], ["list", [lit(1)]], ["dict", []],
             ["dict", [[lit(1), lit(2)]]],
             T.fl(0.0), T.fl(-0.0), T.fl(1.5), T.fl(1e308), T.fl(-2.5e-10)]
    # A class and an instance: id of a class, of an instance, of an attribute, of a method.
    if rng.random() < 0.6:
        body = [["assign", "x", rng.choice([lit(1), lit("s"), NONE])]]
        if rng.random() < 0.4:
            body.append(g.method("f", "C.f", ["self"], [["ret", lit(0)]]))
        T.cls(g, "C", body=body)
        g.main.append(["probes", g.next_tag(), [["assign", "o", call(name("C"))]]])
        pool += [name("C"), name("o"), attr(name("o"), "x"), attr(name("o"), "f")]
    # `id` never runs user code, so none of these may appear in the trace.
    if rng.random() < 0.28:
        dunders = []
        for dn, ret in (("__repr__", "repr"), ("__eq__", "eq"), ("__hash__", "hash"),
                        ("__len__", "len")):
            ps = ["self"] + (["other"] if dn == "__eq__" else [])
            dunders.append(g.method(dn, f"D.{dn}", ps,
                                    [["log", f"D.{dn}"],
                                     ["raise", call(name("ValueError"), lit(ret))]]))
        T.cls(g, "D", body=dunders)
        g.main.append(["probes", g.next_tag(), [["assign", "p", call(name("D"))]]])
        pool += [name("p")]
    # Builtin objects: functions and classes the model has.
    pool += [name("len"), name("repr"), name("object"), name("type"), name("abs")]
    for _ in range(rng.randrange(1, 5)):
        k = rng.random()
        if k < 0.70:
            g.probe(call(name("id"), rng.choice(pool)))
        elif k < 0.80:
            g.probe(call(name("id")))                            # 0 given
        elif k < 0.90:
            g.probe(call(name("id"), rng.choice(pool), rng.choice(pool)))   # 2 given
        else:
            kw = [rng.choice([("x", rng.choice(pool)), ("obj", rng.choice(pool)),
                              ("v", rng.choice(pool))])]
            args = [rng.choice(pool)] if rng.random() < 0.5 else []
            g.probe(call(name("id"), *args, kw=kw))              # keyword, with or without
    return {"mod": "bltin", "fn": "builtin_id_impl", "codes": g.codes, "main": g.main}


def _audit(rng):
    kind = rng.choice(["obj", "obj", "int", "str", "none", "bool"])
    arg = {"kind": kind}
    if kind == "int":
        arg["v"] = rng.choice([0, 1, -1, 7, 2**31 - 1, -(2**31), 2**63 - 1, -(2**63)])
    elif kind == "str":
        arg["s"] = rng.choice(["", "a", "\u00e9" * 3, "\U0001F600"])
    elif kind == "bool":
        arg["v"] = rng.choice([True, False])
    hooks = []
    for _ in range(rng.choice([0, 0, 1, 1, 2, 2, 3, 4])):
        if rng.random() < 0.62:
            hooks.append({"act": "observe"})
        else:
            hooks.append({"act": "raise", "exc": rng.choice(sorted(HOOK_EXC)),
                          "msg": rng.choice(["boom", "", "x=y", "audit failed",
                                             "\u00e9chec", "id"])})
    return {"mod": "bltin", "fn": "builtin_id_impl", "arg": arg, "hooks": hooks}


def gen_case(rng):
    # Edge-heavy: every boundary of the C body (the audit success path, the audit failure path
    # of the `if` at :1429, and the clinic argument checks; `id` NULL is a MemoryError that is
    # not modelled), every object kind, empty inputs, huge ints, and objects whose dunders
    # raise -- `id` never runs user code, so those dunders cannot appear in the trace.
    if rng.random() < 0.35:
        return _audit(rng)
    return _scenario(rng)


def run_python(case):
    if "main" in case:
        out = T.run_python(dict(case, fn="scenario"))
        if "ok" in out:
            tags = _id_probe_tags(case["main"])
            out = {"ok": [_normalise(tags, line) for line in out["ok"]]}
        return out
    return _run_audit(case)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
