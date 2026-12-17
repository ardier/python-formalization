"""Differential test of `builtin_isinstance_impl` (Python/bltinmodule.c:3130-3140): the Lean
model vs. the running CPython 3.15.2.

A case is a `typeobj` scenario (difftest/typeobj_diff.py) whose top-level `isinstance(...)`
probes run the Lean model `PyLean.Bltin.IsinstanceImpl.builtinIsinstance`; the rest of the
scenario (classes, instances, `__class__` assignment) runs as `TypeObj.runScenario` runs it.

Edge coverage: the positional-count boundaries of `_PyArg_CheckPositional` (0, 1, 3, 4
arguments, and keywords, which `isinstance` refuses), an empty tuple, tuples of classes,
tuples holding a non-type, non-class second arguments (the `check_class` TypeError), huge
ints, and metaclasses whose `__instancecheck__` returns a non-bool, returns junk or raises.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "examples"))

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name


def iv(n):
    """An int literal: small ints directly, bigints as ["bigint", str]."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_isinstance(g):
    r = g.rng
    # A class hierarchy A <- B, C (some bases skipped).
    made = []
    for cn in ("A", "B", "C"):
        if made and r.random() < 0.15:
            continue
        bases = [r.choice(made)] if made and r.random() < 0.55 else []
        T.cls(g, cn, bases)
        made.append(cn)
    # Instances of each class.
    objs = []
    for i, cn in enumerate(made):
        v = f"o{i}"
        g.main.append(["assign", v, call(name(cn))])
        objs.append(name(v))
    # A metaclass M, sometimes with an __instancecheck__ that returns junk or raises.
    k = r.random()
    mbody = []
    if k < 0.30:
        ret = r.choice([lit(True), lit(False), lit(1), lit(0), NONE, lit("s"), lit(""),
                        iv(2**70), iv(-2**70), T.fl(1.5), T.fl(0.0),
                        ["tuple", []], ["tuple", [lit(1)]], ["list", [lit(1)]], ["dict", []]])
        mbody.append(g.method("__instancecheck__", "M.__instancecheck__", ["self", "obj"],
                              [["log", "M.__instancecheck__"], ["ret", ret]]))
    elif k < 0.45:
        mbody.append(g.method("__instancecheck__", "M.__instancecheck__", ["self", "obj"],
                              [["log", "M.__instancecheck__"],
                               ["raise", call(name(r.choice(["ValueError", "TypeError", "KeyError",
                                                              "RuntimeError", "AttributeError",
                                                              "IndexError"])), lit("ic"))]]))
    T.cls(g, "M", ["type"], mbody or None)
    T.cls(g, "D", (), None, kw=[["metaclass", name("M")]])
    objs.append(name("D"))
    g.main.append(["assign", "od", call(name("D"))])
    objs.append(name("od"))
    # An instance whose __class__ is reassigned within the hierarchy.
    g.main.append(["assign", "zc", call(name(made[0]))])
    if r.random() < 0.7:
        g.probes(["setattr", name("zc"), "__class__", name(r.choice(made))])
    objs.append(name("zc"))
    # Probe operands.
    ints = [lit(0), lit(1), lit(-1), lit(True), lit(False), iv(2**64), iv(-2**70),
            iv(2**31), iv(2**31 - 1), iv(2**100), iv(-2**100)]
    classes = [name(cn) for cn in made] + [name("D"), name("M"), name("int"), name("str"),
               name("bool"), name("object"), name("type"), name("float"), name("list"),
               name("tuple"), name("dict")]
    tuples = [["tuple", []], ["tuple", [name(made[0])]],
              ["tuple", [name(made[0]), name(made[-1])]],
              ["tuple", [name("int"), name("str")]], ["tuple", [lit(1)]],
              ["tuple", [name(made[0]), lit(1)]], ["tuple", [name("D")]],
              ["tuple", [name("object"), name("int")]], ["tuple", [name("M")]],
              ["tuple", [name("bool"), name("int"), name("str")]]]
    others = [NONE, lit("s"), lit(""), ["list", [lit(1)]], ["dict", []], T.fl(1.5),
              ["tuple", [NONE]], lit(2)]
    operands = objs + ints + classes + tuples + others
    for _ in range(r.randrange(6, 16)):
        x = r.choice(operands)
        y = r.choice(operands)
        k = r.random()
        if k < 0.07:
            n = r.choice([0, 1, 3, 4])
            args = [r.choice(operands) for _ in range(n)]
            g.probe(call(name("isinstance"), *args))
        elif k < 0.12:
            # Any keyword is refused; the name only has to be a valid identifier.
            g.probe(call(name("isinstance"), x, y,
                         kw=[(r.choice(["z", "obj", "kw", "x", "cls"]), lit(1))]))
        else:
            g.probe(call(name("isinstance"), x, y))


def gen_case(rng):
    g = T.G(rng)
    fam_isinstance(g)
    return {"mod": "bltin", "fn": "builtin_isinstance_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
