#!/usr/bin/env python3
"""Build the packet for one Python/bltinmodule.c row, for a model working sandboxed on it alone.

Usage: tools/qwen-pf/make-packet.py <row name> <packet dir>

The packet holds everything the model sees (nothing else of the repository is mounted):
  TASK.md        what to write and the bar it must pass (from AGENTS.md and coverage/REVIEW_PROMPT.md)
  source.c       the C function from CPython 3.15.2 with its line numbers, and the docstring above it
  callees.md     for each C function the body calls: where the Lean library already models it
  row.tsv        the coverage/methods row
  examples/      finished rows (lean/PyLean/Bltin/*.lean, difftest/bltin_diff.py) to copy patterns from
  Row.lean       skeleton: model, property, theorem, registry entries and difftest handler, all `sorry`
  row_diff.py    skeleton of the difftest generator against CPython 3.15.2
The model writes only Row.lean and row_diff.py; tools/qwen-pf/accept.sh checks them outside the sandbox.
"""

import csv
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PF = Path("/mnt/scratch1/ardi/pyformal/python-formalization")
SRC = PF / "vendor/cpython-3.15/Python/bltinmodule.c"
CLINIC = PF / "vendor/cpython-3.15/Python/clinic/bltinmodule.c.h"
TSV = ROOT / "coverage/methods/Python__bltinmodule.c.tsv"
LEAN = ROOT / "lean/PyLean"
EXAMPLES = ["lean/PyLean/Bltin.lean", "lean/PyLean/Bltin/Ord.lean", "lean/PyLean/Bltin/Obj.lean",
            "lean/PyLean/Bltin/MinMax.lean", "lean/PyLean/Bltin/MinMaxProps.lean",
            "lean/PyLean/Bltin/Diff.lean", "lean/PyLean/Bltin/Scenario.lean", "difftest/bltin_diff.py", "difftest/common.py",
            "difftest/typeobj_diff.py"]
SKIP_CALLS = {"if", "while", "for", "switch", "return", "sizeof", "assert", "Py_INCREF", "Py_DECREF",
              "Py_XDECREF", "Py_XINCREF", "Py_CLEAR", "Py_SETREF", "Py_NewRef", "Py_XNewRef",
              "defined", "Py_UNUSED", "_PyCFunction_CAST"}


def camel(name):
    parts = re.sub(r"^builtin_+", "", name).split("_")
    return "".join(p[:1].upper() + p[1:] for p in parts if p) or "Row"


def row_of(name):
    with TSV.open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if r["name"] == name:
                return r
    sys.exit(f"no row {name} in {TSV}")


def source(r):
    lines = SRC.read_text(errors="replace").splitlines()
    lo, hi = int(r["line"]), int(r["endline"])
    # The clinic input block or PyDoc_STRVAR above the function carries its docstring.
    start = lo - 1
    while start > 0 and lo - start < 60 and not lines[start - 1].startswith("/*[clinic input]") \
            and "PyDoc_STRVAR" not in lines[start - 1]:
        start -= 1
    start = max(start - 1, 0) if lo - start < 60 else lo - 1
    text, body = "\n".join(f"{i + 1:5d}  {lines[i]}" for i in range(start, hi)), lines[lo - 1:hi]
    # A clinic *_impl runs only after its generated wrapper parsed the arguments; the wrapper's checks and error
    # messages (e.g. _PyArg_CheckPositional's "delattr expected 2 arguments, got 1") are part of the behaviour.
    wrap = wrapper(r["name"][:-5]) if r["name"].endswith("_impl") else None
    if wrap:
        text += ("\n\n// Generated argument parsing that runs BEFORE the function above (Python/clinic/bltinmodule.c.h):\n"
                 "// mirror its checks and error messages too, with clinic/bltinmodule.c.h:<line> citations.\n" + wrap[0])
        body = body + wrap[1]
    return text, body


def wrapper(name):
    lines = CLINIC.read_text(errors="replace").splitlines()
    for i, l in enumerate(lines):
        if l.startswith(name + "(") and i > 0 and lines[i - 1].startswith("static"):
            j = next((k for k in range(i, len(lines)) if lines[k] == "}"), None)
            if j is None:
                return None
            return "\n".join(f"c.h:{k + 1:5d}  {lines[k]}" for k in range(i - 1, j + 1)), lines[i:j + 1]
    return None


def callee_hints(body):
    names = []
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", "\n".join(body[1:])):
        n = m.group(1)
        if n not in SKIP_CALLS and n not in names and not n.isupper():
            names.append(n)
    out = []
    for n in names:
        try:
            hits = subprocess.run(["grep", "-rn", "--include=*.lean", f"`{n}`", str(LEAN)],
                                  capture_output=True, text=True, timeout=60).stdout.splitlines()
        except subprocess.TimeoutExpired:
            hits = []
        if not hits:  # a helper documented by its C name without backticks (checkPositional mirrors _PyArg_CheckPositional)
            try:
                hits = subprocess.run(["grep", "-rnw", "--include=*.lean", n, str(LEAN)],
                                      capture_output=True, text=True, timeout=60).stdout.splitlines()
            except subprocess.TimeoutExpired:
                hits = []
        defs = [h for h in hits if "/--" in h or "def " in h][:4] or hits[:3]
        out.append(f"## `{n}`\n" + ("\n".join("- " + h.replace(str(ROOT) + "/", "")[:300] for h in defs)
                                     if defs else "- not modelled in the library: model it in Row.lean, or take its outcome as an input and say so"))
    return "\n\n".join(out)


TASK = """# Model `{name}` (Python/bltinmodule.c:{line}-{endline}, CPython 3.15.2)

Write `Row.lean` and `row_diff.py` in this directory; nothing else is read back.
Check Lean with `pf-check.sh Row.lean` (elaborates it against the built library at /model/lean).
`python3.15` is CPython 3.15.2: smoke-test `row_diff.py`'s Python side with it.

## The bar (an independent review applies it; see examples/ for rows that meet it)
1. MIRROR: a Lean function that follows THIS C body (source.c): its branches, checks, loops, calls and
   error messages, in the same order, with `Python/bltinmodule.c:<line>` citations on the lines that do
   them. Use the library's model of each callee (callees.md) rather than restating it. Not a docstring
   paraphrase, not a hand-written spec, not a bare variable for the result. Failure paths are part of
   the body: an exception from a callback, `__index__`, `__eq__` or an iterator must propagate the
   way C propagates it. Python objects and user code: use the `TypeObj` object model (`Rt`, `World`,
   `M`), as examples/Obj.lean and examples/MinMax.lean do. Loops take fuel; running out is `.fuel`.
2. PROPERTY: `def <Name> : Prop` stating what the docstring (source.c), the documentation, or an
   obvious invariant promises, over ALL allowed inputs (every world, every `rt`); hypotheses only for
   documented preconditions or type invariants. It must pin the behaviour: if `fun _ => error` or
   "always the first" would also satisfy it, it is too weak. No `rfl` on a one-line definition.
   One meaningful property per function is the target.
3. PROVEN: `theorem <name>_proven : <Name>`. Forbidden anywhere: sorry, admit, native_decide,
   bv_decide, axiom, implemented_by, extern, unsafe, partial. Never weaken a statement to prove it:
   if it is false of CPython, say so in a comment and state the true one.
4. REGISTRY: `def entries : List Entry` with one entry per property; `pyFns` lists "{name}" and every
   other bltinmodule.c function the property covers; `source` cites the docstring line or the doc page.
5. DIFFTEST: `def handler : Handler` answering `"fn": "{name}"` cases, and `row_diff.py` generating
   edge-heavy cases (0, +-1, every boundary of every `if`, empty inputs, huge ints, objects whose
   dunders raise or return the wrong type). The runner requires 50,000 cases with 0 mismatches, at
   least 10,000 of them with `"fn": "{name}"`.
   For a model over `TypeObj`, a case can be a `typeobj` scenario (classes, instances, probes) in
   which top-level probes of the builtin run your model:
   `| "{name}" => some (Scenario.runJson (fun n => if n == "<python name>" then some <model> else none) j)`
   with `import PyLean.Bltin.Scenario`, where `<model> : Rt -> List Val -> Kw -> M Val` (examples/Diff.lean
   does this for min/max). `row_diff.py` then builds the scenario with `typeobj_diff.G` as
   examples/bltin_diff.py's `fam_minmax` does, returns `{{"mod": "bltin", "fn": "{name}", "codes": ..,
   "main": ..}}`, and its `run_python` calls `typeobj_diff.run_python(dict(case, fn="scenario"))`.
   Smoke-test the Python side with `PYTHONPATH=examples python3.15 -c '...'` (the Lean side runs only
   in the runner).

Imports: any `PyLean.*` module except `PyLean`, `PyLean.All`, `PyLean.Bltin`, `PyLean.Bltin.Diff` and
`PyLean.Bltin.Rows*` (they import the rows).

Keep the namespace `PyLean.Bltin.{camel}` and the names `entries` and `handler`.
"""

SKELETON = """import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
-- add the library modules whose models you call (see callees.md)

/-!
`{name}`, Python/bltinmodule.c:{line}-{endline}, CPython 3.15.2.
-/

namespace PyLean.Bltin.{camel}

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `{name}`, Python/bltinmodule.c:{line}-{endline}. -/
def model : Unit := sorry

/-- What the docstring promises, over all inputs. -/
def Spec : Prop := sorry

theorem spec_proven : Spec := sorry

def entries : List Entry := [
  {{ id := "bltin-{slug}", pyFile := "Python/bltinmodule.c"
    pyFns := ["{name}"]
    statement := "TODO: the property in plain English, quantified over all inputs."
    source := "docstring, Python/bltinmodule.c:{line}"
    status := .proven, prop := ``Spec, thm := some ``spec_proven }}
]

/-- Difftest cases `{{"mod": "bltin", "fn": "{name}", ...}}`. -/
def handler : Handler := fun fn _j =>
  match fn with
  | "{name}" => some (.error "TODO")
  | _ => none

end PyLean.Bltin.{camel}
"""

DIFF = '''"""Differential test of `{name}` (Python/bltinmodule.c:{line}-{endline}): the Lean model vs CPython 3.15.2.

Usage: python3 difftest/bltin_{name}_diff.py [--cases N] [--seed S]
"""

import common


def gen_case(rng):
    # Edge-heavy: every boundary of every `if` in the C body, empty inputs, huge ints,
    # objects whose dunders raise or return the wrong type.
    return {{"mod": "bltin", "fn": "{name}"}}


def run_python(case):
    return common.py_result(lambda: None)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
'''


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    name, out = sys.argv[1], Path(sys.argv[2])
    r = row_of(name)
    out.mkdir(parents=True, exist_ok=False)
    text, body = source(r)
    fmt = dict(name=name, line=r["line"], endline=r["endline"], camel=camel(name),
               slug=re.sub(r"^builtin-+", "", name.replace("_", "-")))
    (out / "TASK.md").write_text(TASK.format(**fmt))
    (out / "source.c").write_text(f"// Python/bltinmodule.c, CPython 3.15.2 (coverage/SOURCE_COMMIT)\n{text}\n")
    (out / "callees.md").write_text("# Callees of " + name + " and their models in lean/PyLean\n\n" + callee_hints(body) + "\n")
    with (out / "row.tsv").open("w") as f:
        w = csv.DictWriter(f, fieldnames=list(r), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerow(r)
    ex = out / "examples"
    ex.mkdir()
    for p in EXAMPLES:
        shutil.copy(ROOT / p, ex / Path(p).name)
    (out / "Row.lean").write_text(SKELETON.format(**fmt))
    (out / "row_diff.py").write_text(DIFF.format(**fmt))
    print(out)


if __name__ == "__main__":
    main()
