#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --strict -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONNOUSERSITE=1
unset PYTHONOPTIMIZE
compiler=${CXX:-g++}

# Original witness, blow-ups and edge mutations.
python3 -I verify.py
python3 -I verify.py --self-test
"$compiler" -std=c++17 -O3 verify_independent.cpp -o "$tmp/original"
"$tmp/original"

reject() {
    local status=0
    "$@" > "$tmp/fault" 2>&1 || status=$?
    if [[ $status != 10 ]] || ! grep -q '^VIOLATION:' "$tmp/fault"; then
        cat "$tmp/fault" >&2
        echo "Expected a certificate violation (exit 10) from $*" >&2
        exit 1
    fi
    echo "Rejected $*"
}

# The two small verifiers regenerate their constants. Only write to copies.
cmp routes/martini.txt data/k18_og7_4col.txt
for dir in check routes benchmarks; do
    mkdir "$tmp/$dir"
    cp "$dir"/{verify.py,constants.json} "$tmp/$dir/"
    if [[ $dir == routes ]]; then cp routes/martini.txt "$tmp/routes/"; fi
    run=(python3 -I "$tmp/$dir/verify.py")
    timeout 10 "${run[@]}" | tee "$tmp/$dir/output"
    cmp "$dir/constants.json" "$tmp/$dir/constants.json"
    python3 -I - "$dir" "$tmp/$dir/output" <<'PY'
import hashlib, json, sys
from pathlib import Path
directory = Path(sys.argv[1])
receipt = json.loads((directory / 'gate0_receipt.json').read_text())
output = Path(sys.argv[2]).read_bytes()
digest = hashlib.sha256((directory / 'verify.py').read_bytes()).hexdigest()
if (receipt['status'] != 'pass' or receipt['exit_code'] != 0 or receipt['timed_out']
        or receipt['script_sha256'] != digest or receipt['stdout_bytes'] != len(output)
        or receipt['stdout_sha256'] != hashlib.sha256(output).hexdigest()):
    raise SystemExit(f"Gate-0 receipt mismatch in {directory}")
PY
    "${run[@]}" --self-test | tee "$tmp/control"
    grep -q '^CONTROL_OK' "$tmp/control"
    if [[ $dir != benchmarks ]]; then
        reject "${run[@]}" --self-test --bad
        reject "${run[@]}" --self-test --tight
    else
        grep -q '^CONTROL_OK: all 8 planted faults detected$' "$tmp/control"
    fi
done

"$compiler" -std=c++17 -O2 routes/replay.cpp -o "$tmp/replay"
(
    cd routes
    "$tmp/replay" > "$tmp/certificate"
    tail -n 1 "$tmp/routes/output" | cmp - "$tmp/certificate"
    reject "$tmp/replay" --bad
    "$tmp/replay" --self-test | grep -x CONTROL_OK
)
echo "Gate-0 and legacy checks passed"

# Keep dependency caches but rebuild all project modules from source.
test ! -L .lake
rm -rf .lake/build
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    lake exe cache get
fi
python3 -I -u audit_lean.py
sha256sum --strict --quiet -c SHA256SUMS
echo "Verification passed"
