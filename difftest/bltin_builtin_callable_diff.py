"""Differential test of `builtin_callable` (Python/bltinmodule.c:527-531): the Lean model vs CPython 3.15.2.

Scenarios (typeobj_diff's tree format): classes with and without __call__, __call__ = None (the slot is
still set), __call__ added to or deleted from a class after creation, a metaclass with __call__,
subclasses inheriting it, instances and the classes themselves, functions, bound methods, builtins and
plain values; callable() with a wrong argument count.

Usage: python3 difftest/bltin_builtin_callable_diff.py [--cases N] [--seed S]
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name


def gen_case(rng):
    g = T.G(rng)
    r = rng
    g.main.append(["probes", g.next_tag(), [g.method("f", "f", ["x"], [["ret", name("x")]])]])
    classes = []
    for cn in ["A", "B", "C"][: r.randrange(1, 4)]:
        body = []
        k = r.random()
        if k < 0.4:
            body.append(g.method("__call__", f"{cn}.__call__", ["self"], [["log", f"{cn}.__call__"], ["ret", lit(1)]]))
        elif k < 0.55:
            body.append(["assign", "__call__", NONE])
        elif k < 0.65:
            body.append(["assign", "__call__", lit(3)])
        bases = [name(r.choice(classes))] if classes and r.random() < 0.4 else []
        T.cls(g, cn, bases=bases, body=body or None)
        classes.append(cn)
        g.main.append(["probes", g.next_tag(), [["assign", "o" + cn, call(name(cn))]]])
    if r.random() < 0.3:
        T.cls(g, "M", bases=[name("type")], body=[g.method("__call__", "M.__call__", ["cls"], [["ret", lit(5)]])])
        T.cls(g, "K", kw=[("metaclass", name("M"))])
        classes.append("K")
    vals = [name(c) for c in classes] + [name("o" + c) for c in classes if c != "K"] + [
        name("f"), name("len"), name("type"), name("object"), lit(0), lit("s"), NONE, lit(True),
        ["tuple", []], ["list", [lit(1)]], attr(name("f"), "__call__"), attr(lit(1), "__add__"),
        call(name("object"))]
    for _ in range(r.randrange(4, 10)):
        k = r.random()
        if k < 0.12 and classes:
            c = r.choice([c for c in classes if c != "K"] or classes)
            if r.random() < 0.6:
                g.probes(["setattr", name(c), "__call__", name("f")])
            else:
                g.probes(["delattr", name(c), "__call__"])
        elif k < 0.95:
            g.probe(call(name("callable"), r.choice(vals)))
        else:
            g.probe(call(name("callable"), *[r.choice(vals) for _ in range(r.choice([0, 2]))]))
    return {"mod": "bltin", "fn": "builtin_callable", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
