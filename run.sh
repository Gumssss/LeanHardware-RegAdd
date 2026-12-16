#!/usr/bin/env bash
# A new run never sees an earlier Imported.olean or certificate.
set -eo pipefail
cd "$(dirname "$0")"
source env.bash
bash prepare.sh
mkdir -p runs
work="$(mktemp -d "$root/runs/reg_add.XXXXXX")"
echo "Run: $work"
export LEAN_PATH="$work/02_spec:$work/04_import/good:$work/05_proof:$framework/.lake/build/lib/lean"
for file in 01_intent/*.txt 01_intent/decisions.md 02_spec/*.lean 03_rtl/reg_add.v \
            04_import/{Export.lean,roundtrip.ys} 05_proof/Alignment.lean \
            06_trace/{Trace.lean,tb.v,compare.py} 07_counterexample/{Reject.lean,wrong.v}; do
    mkdir -p "$work/$(dirname "$file")"
    cp "$file" "$work/$file"
done
cd "$work"
mkdir -p .build
# Some builds of Icarus pass absolute paths through a shell without quoting.
if [[ "$root" == *" "* && -d "$tools/oss-cad-suite/lib/ivl" ]]; then
    ln -s "$tools/oss-cad-suite/lib/ivl" .build/ivl
fi
cp "$root/.build/version.log" versions.txt
lean -o 02_spec/Diagnosis.olean 02_spec/Diagnosis.lean | tee 02_spec/diagnosis.log
lean -o 02_spec/FrozenSpec.olean 02_spec/FrozenSpec.lean | tee 02_spec/spec.log
shasum -a 256 01_intent/clarified.txt 02_spec/*.lean > 02_spec/frozen.sha256

python3 -m v2lean.import_refinement 03_rtl/reg_add.v reg_add 04_import/good --no-build
cmp 03_rtl/reg_add.v 04_import/good/original.v
lean --run 04_import/Export.lean > 04_import/export.json
yosys -Q -T -s 04_import/roundtrip.ys > 04_import/roundtrip.log
lean -o 05_proof/Alignment.olean 05_proof/Alignment.lean | tee 05_proof/axioms.log
python3 06_trace/compare.py | tee 06_trace/summary.log

python3 -m v2lean.import_refinement 07_counterexample/wrong.v reg_add 07_counterexample/bad --no-build
cmp 07_counterexample/wrong.v 07_counterexample/bad/original.v
LEAN_PATH="$work/02_spec:$work/07_counterexample/bad:$framework/.lake/build/lib/lean" \
    lean 07_counterexample/Reject.lean | tee 07_counterexample/reject.log
shasum -a 256 -c 02_spec/frozen.sha256
python3 - <<'PY'
from pathlib import Path
import re
expected = {
    '02_spec/spec.log': ['reset_wins', 'add_mod', 'handoff', 'cycle_to_transaction'],
    '05_proof/axioms.log': ['interface_checked', 'port_law', 'register_law',
                            'rtl_to_cycle', 'after_edge', 'rtl_to_transaction'],
    '07_counterexample/reject.log': ['violates'],
}
for path, names in expected.items():
    log = Path(path).read_text()
    for name in names:
        if f"'RegAdd.{name}' does not depend on any axioms" in log.splitlines():
            continue
        result = re.search(rf"'RegAdd\.{name}' depends on axioms: \[([^\]]*)\]", log)
        if not result or set(result[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
            raise SystemExit(f"Unverified axiom dependencies for {name} in {path}")
PY
shasum -a 256 02_spec/*.lean 03_rtl/reg_add.v 04_import/good/Imported.lean \
    05_proof/Alignment.lean 07_counterexample/{wrong.v,bad/Imported.lean,Reject.lean} > sources.sha256
echo 'PASS: frozen specification, RTL refinement, transaction trace, roundtrip, simulation, negative control' | tee PASS.txt
