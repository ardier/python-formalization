#!/bin/bash
# Accept one Python/bltinmodule.c row a model wrote in its packet, or reject it. Runs outside the model's sandbox.
# usage: CPUS=<cpus> tools/qwen-pf/accept.sh <row name> <packet dir>
# Steps (any failure rejects and restores the tree):
#   1. the packet's Row.lean and row_diff.py: regular files, size, imports only PyLean.*, namespace
#      PyLean.Bltin.<Camel>, no forbidden token (sorry admit native_decide bv_decide axiom implemented_by extern
#      unsafe partial ofReduceBool, and no #eval/run_cmd/elab/macro/syntax/initialize: elaboration must not run code),
#      only .proven entries, pyFns only names of Python/bltinmodule.c rows, the row itself among them;
#   2. install as lean/PyLean/Bltin/Rows/<Camel>.lean and difftest/bltin_<row>_diff.py, regenerate Rows.lean;
#   3. lake build (library and pydiff), in bubblewrap: the Lean file is model output;
#   4. lake env lean Audit.lean: 0 failing;
#   5. the difftest against CPython 3.15.2 in bubblewrap: seed 1 with 50,000 cases and seed 2 with 20,000, 0 mismatches,
#      and at least 10,000 cases of the row's own fn in the first run;
#   6. the coverage row -> modelled with its entry ids (the changed-in-3.15 note dropped), coverage/registry.tsv
#      exported, scripts/check_coverage.py passes;
#   7. commit (no push).
set -euo pipefail
row=${1:?row name}; pk=$(realpath "${2:?packet dir}")
[[ $row =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] || { echo "REJECT $row: bad row name"; exit 2; }
root=$(git -C "$(dirname "$(realpath "$0")")" rev-parse --show-toplevel)
cd "$root"
: "${CPUS:?set CPUS}"
NAME=${QWEN_PF_NAME:-$(basename "$root")}
PY315=${PY315:-/home/nfs0/ardi.madadi/.local/share/uv/python/cpython-3.15.2-linux-x86_64-gnu/bin/python3.15}
BR=/mnt/scratch1/ardi/tharkun-ops/bern-run
mkdir -p .scratch
exec 9> .scratch/qwen-pf-accept.lock
flock 9   # one acceptance at a time: lake builds are sequential
log=.scratch/accept-$row.log; : > "$log"
camel=$(python3 - "$row" <<'EOF'
import re, sys
parts = re.sub(r"^builtin_+", "", sys.argv[1]).split("_")
print("".join(p[:1].upper() + p[1:] for p in parts if p) or "Row")
EOF
)
lean_dst=lean/PyLean/Bltin/Rows/$camel.lean
py_dst=difftest/bltin_${row}_diff.py
tsv=coverage/methods/Python__bltinmodule.c.tsv
installed=0
restore() {
    if [[ $installed == 1 ]]; then
        rm -f "$lean_dst" "$py_dst"
        python3 tools/qwen-pf/gen-rows.py
        git checkout -q -- "$tsv" coverage/registry.tsv lean/PyLean/Bltin/Rows.lean 2>/dev/null || true
    fi
}
reject() { echo "REJECT $row: $*" | tee -a "$log"; restore; exit 1; }
lk() {  # run a command from lean/ with the offline toolchain, in bubblewrap
    CPUS=$CPUS "$BR" -b -n "$NAME" -w "$root" -- env ELAN_HOME=/mnt/scratch1/ardi/lean/elan \
        PATH=/mnt/scratch1/ardi/lean/elan/bin:/usr/bin:/bin bash -c 'cd lean && exec "$@"' lk "$@"
}

# 1. Static checks.
for f in Row.lean row_diff.py; do
    [[ -f $pk/$f && ! -L $pk/$f ]] || reject "missing or not a regular file: $f"
    (( $(stat -c %s "$pk/$f") < 400000 )) || reject "$f over 400 KB"
done
[[ -e $lean_dst || -e $py_dst ]] && reject "row already installed: $lean_dst"
python3 - "$pk/Row.lean" "$camel" "$row" "$tsv" <<'EOF' || reject "static check failed (see above)"
import csv, re, sys
path, camel, row, tsv = sys.argv[1:]
src = open(path, encoding="utf-8").read()
# Drop comments and string literals, then scan the code.
code = re.sub(r'"(\\.|[^"\\])*"', '""', src)
depth, out, i = 0, [], 0
while i < len(code):
    if code.startswith("/-", i):
        depth += 1; i += 2; continue
    if depth and code.startswith("-/", i):
        depth -= 1; i += 2; continue
    if not depth:
        out.append(code[i])
    i += 1
code = re.sub(r"--[^\n]*", "", "".join(out))
bad = []
for tok in ["sorry", "admit", "native_decide", "bv_decide", "axiom", "implemented_by", "extern", "unsafe",
            "partial", "ofReduceBool", "opaque", "elab", "macro", "macro_rules", "syntax", "initialize",
            "builtin_initialize", "run_cmd", "run_elab", "run_meta", "decreasing_by"]:
    if re.search(r"(?<![\w.'])" + re.escape(tok) + r"(?![\w'])", code):
        bad.append(tok)
if re.search(r"#eval|#exit|#print\s+axioms|@\[\s*(extern|implemented_by|csimp)", code):
    bad.append("#eval/#exit/@[extern|implemented_by|csimp]")
if bad:
    sys.exit(f"forbidden: {sorted(set(bad))}")
imports = re.findall(r"^import\s+(\S+)", src, re.M)
if not imports or any(not m.startswith("PyLean.") for m in imports):
    sys.exit(f"imports must all be PyLean.*: {imports}")
if any(m.startswith("PyLean.Bltin.Rows") or m in ("PyLean", "PyLean.All", "PyLean.Bltin", "PyLean.Bltin.Diff")
       for m in imports):
    sys.exit("a row may not import PyLean, PyLean.All, PyLean.Bltin, PyLean.Bltin.Diff or another row")
if not re.search(rf"^namespace PyLean\.Bltin\.{camel}\s*$", src, re.M) or \
        not re.search(rf"^end PyLean\.Bltin\.{camel}\s*$", src, re.M):
    sys.exit(f"namespace must be PyLean.Bltin.{camel}")
for need in (r"\bdef entries\s*:\s*List Entry", r"\bdef handler\s*:\s*Handler"):
    if not re.search(need, code):
        sys.exit(f"missing {need}")
if re.search(r"status\s*:=\s*\.(open|refuted)", code):
    sys.exit("only .proven entries are accepted here (a refutation needs a bugs/ record and a human)")
names = {r["name"] for r in csv.DictReader(open(tsv), delimiter="\t")}
fns = [f for block in re.findall(r"pyFns\s*:=\s*\[([^\]]*)\]", src) for f in re.findall(r'"([^"]+)"', block)]
if row not in fns:
    sys.exit(f"no entry lists {row} in pyFns")
if not set(fns) <= names:
    sys.exit(f"pyFns outside Python/bltinmodule.c rows: {sorted(set(fns) - names)}")
ids = re.findall(r'\bid\s*:=\s*"([^"]+)"', src)
if not ids or any(not re.fullmatch(r"bltin-[a-z0-9-]+", i) for i in ids):
    sys.exit(f"entry ids must be bltin-<slug>: {ids}")
print("static checks passed:", ", ".join(ids))
EOF

# 2. Install.
installed=1
cp "$pk/Row.lean" "$lean_dst"; cp "$pk/row_diff.py" "$py_dst"
python3 tools/qwen-pf/gen-rows.py

# 3-4. Build and audit.
lk lake build >> "$log" 2>&1 || { tail -40 "$log"; reject "lake build failed"; }
lk lake env lean Audit.lean > .scratch/audit-$row.out 2>&1 || { tail -20 .scratch/audit-$row.out; reject "Audit.lean failed"; }
grep -q " 0 failing" .scratch/audit-$row.out || { tail -20 .scratch/audit-$row.out; reject "audit reports failures"; }
grep -E "properties:" .scratch/audit-$row.out | tee -a "$log"

# 5. Difftest against CPython 3.15.2, in bubblewrap.
d1=.scratch/diff-$row-1.out; d2=.scratch/diff-$row-2.out
CPUS=$CPUS "$BR" -b -n "$NAME" -w "$root" -- "$PY315" "$py_dst" --cases 50000 --seed 1 > "$d1" 2>&1 \
    || { tail -30 "$d1"; reject "difftest seed 1 failed"; }
grep -q "^python 3.15.2: 50000/50000 agree" "$d1" || { tail -5 "$d1"; reject "difftest seed 1: not 50000/50000 on 3.15.2"; }
n=$(awk -v r="$row" '$1 == r { split($2, a, "/"); print a[2] }' "$d1")
(( ${n:-0} >= 10000 )) || reject "difftest seed 1 ran ${n:-0} cases of fn $row (need 10000)"
CPUS=$CPUS "$BR" -b -n "$NAME" -w "$root" -- "$PY315" "$py_dst" --cases 20000 --seed 2 > "$d2" 2>&1 \
    || { tail -30 "$d2"; reject "difftest seed 2 failed"; }
grep -q "^python 3.15.2: 20000/20000 agree" "$d2" || reject "difftest seed 2: not 20000/20000"
grep -h "agree" "$d1" "$d2" | tee -a "$log"

# 6. Coverage.
lk lake env lean Report.lean > .scratch/registry-$row.tsv 2>> "$log" || reject "Report.lean failed"
grep -P '^[^\t\[ ]+\t(proven|refuted|open)\t' .scratch/registry-$row.tsv > coverage/registry.tsv  # drop bern-run's own lines
python3 - "$tsv" "$row" "$lean_dst" <<'EOF' || reject "coverage update failed"
import csv, re, sys
tsv, row, lean = sys.argv[1:]
src = open(lean).read()
ids = [i for i, fns in re.findall(r'\bid\s*:=\s*"([^"]+)"[^}]*?pyFns\s*:=\s*\[([^\]]*)\]', src, re.S)
       if f'"{row}"' in fns]
rows = list(csv.DictReader(open(tsv), delimiter="\t"))
fields = list(rows[0])
for r in rows:
    if r["name"] == row:
        r["status"], r["entry"] = "modelled", ",".join(ids)
        r["note"] = re.sub(r"^changed-in-3\.15:\s*\S*.*$", "", r["note"]).strip()
with open(tsv, "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader(); w.writerows(rows)
print(row, "->", ",".join(ids))
EOF
python3 scripts/check_coverage.py > .scratch/coverage-$row.out 2>&1 || { tail -20 .scratch/coverage-$row.out; reject "check_coverage.py failed"; }

# 7. Commit.
git add "$lean_dst" "$py_dst" lean/PyLean/Bltin/Rows.lean "$tsv" coverage/registry.tsv
git commit -qm "Bltin: model $row (Python/bltinmodule.c), accepted by tools/qwen-pf/accept.sh

$(grep -h "agree" "$d1" "$d2" | sed 's/^/difftest /')
$(grep -h "properties:" .scratch/audit-$row.out | sed 's/^.*\(properties:\)/audit \1/')"
echo "ACCEPT $row $(git rev-parse --short HEAD)" | tee -a "$log"
