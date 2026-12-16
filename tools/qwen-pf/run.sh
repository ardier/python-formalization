#!/bin/bash
# Qwen runs the rest of Python/bltinmodule.c, one row per packet (manager starts this; the lane only built it).
# Modelled on /mnt/scratch1/ardi/tharkun-ops/tools/run-qwen-lean.sh: Qwen 4 35B on Helvetia's LM Studio through opencode,
# sandboxed in bwrap with only its packet (read-write /task), the built Lean library read-only (/model/lean), the toolchain,
# CPython 3.15.2 and pf-check.sh; no network beyond the model endpoint the runner config names, no repository, no home.
# Every check runs here, outside the model: tools/qwen-pf/accept.sh. Stops on QWEN-LEAN-PAUSED / QWEN-PF-PAUSED or when
# the model is not loaded. Usage: CPUS=<cpus> tools/qwen-pf/run.sh [queue.tsv]   (rows with stage "model" whose
# coverage row is still todo, in queue order)
set -uo pipefail
ops=/mnt/scratch1/ardi/tharkun-ops
root=$(git -C "$(dirname "$(realpath "$0")")" rev-parse --show-toplevel)
cd "$root"
Q=${1:-tools/qwen-pf/queue.tsv}
: "${CPUS:?set CPUS}"
PYDIR=${PYDIR:-/home/nfs0/ardi.madadi/.local/share/uv/python/cpython-3.15.2-linux-x86_64-gnu}
TOOLS=/mnt/scratch1/ardi/lean/elan/toolchains/leanprover--lean4---v4.35.0
check() {
    [[ -e $ops/QWEN-LEAN-PAUSED || -e $ops/QWEN-PF-PAUSED ]] && { echo "Qwen runner is paused"; exit 3; }
    curl -s --max-time 20 http://127.0.0.1:11234/api/v0/models | python3 -c 'import json,sys; sys.exit(0 if any(m["id"]=="qwen/qwen4-35b-a3b" and m.get("state")=="loaded" for m in json.load(sys.stdin)["data"]) else 1)' \
        || { echo "Helvetia LM Studio: qwen/qwen4-35b-a3b not reachable or not loaded: stopping"; exit 4; }
}
[[ -f lean/.lake/build/lib/lean/PyLean/Bltin.olean ]] || { echo "build the library first (lake build)"; exit 2; }
mkdir -p .scratch/qwen-pf
failures=0
tail -n +2 "$Q" | while IFS=$'\t' read -r order row line endline tier stage note; do
    [[ $stage == model ]] || continue
    st=$(awk -F'\t' -v r="$row" '$4 == r { print $6 }' coverage/methods/Python__bltinmodule.c.tsv)
    [[ $st == todo ]] || { echo "$row: $st (skipped)"; continue; }
    check
    pk=$(mktemp -d "$root/.scratch/qwen-pf/$row.XXXXXX")
    rmdir "$pk"; python3 tools/qwen-pf/make-packet.py "$row" "$pk" >/dev/null || { echo "$row: packet failed"; continue; }
    prompt="Read TASK.md, source.c, callees.md and the examples. Write Row.lean and row_diff.py in this directory.
Check Lean with pf-check.sh Row.lean until it elaborates without errors and without sorry."
    echo "$(date +%H:%M) $row"
    taskset -c "$CPUS" bwrap --unshare-pid --die-with-parent --clearenv \
        --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind /lib64 /lib64 \
        --ro-bind /etc/resolv.conf /etc/resolv.conf --ro-bind /etc/hosts /etc/hosts \
        --dev /dev --proc /proc --tmpfs /tmp --dir /tmp/home \
        --ro-bind "$root/lean" /model/lean --ro-bind "$TOOLS" /toolchain --ro-bind "$PYDIR" /opt/py \
        --ro-bind "$root/tools/qwen-pf/pf-check.sh" /opt/check/pf-check.sh \
        --ro-bind "$HOME/.opencode/bin" /opt/runner \
        --ro-bind "$HOME/.local/share/oc-qwen/opencode.json" /opt/config/opencode.json \
        --bind "$pk" /task --chdir /task --setenv HOME /tmp/home --setenv TMPDIR /tmp \
        --setenv OPENCODE_CONFIG /opt/config/opencode.json --setenv PYTHONDONTWRITEBYTECODE 1 \
        --setenv PATH /opt/check:/opt/py/bin:/opt/runner:/usr/bin:/bin \
        timeout -k 5 3600 opencode run --standalone -m lmstudio/qwen/qwen4-35b-a3b "$prompt" </dev/null > "$pk.log" 2>&1
    check
    if CPUS=$CPUS tools/qwen-pf/accept.sh "$row" "$pk" >> "$pk.log" 2>&1; then
        echo "ACCEPT $row $(git rev-parse --short HEAD)"
    else
        echo "REJECT $row: $(grep -h '^REJECT' "$pk.log" | tail -1)"
    fi
done
echo "QWEN-PF-EXIT $(date +%H:%M)"
