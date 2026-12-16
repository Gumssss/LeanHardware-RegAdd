# Sourced by the runner from the repository root.
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tools="$root/.tools"
framework="$root/.build/framework"
export PATH="$tools/bin:$tools/lean/bin:$tools/oss-cad-suite/bin:$PATH"
export PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$framework/method/stage1:$framework/method/stage2:$framework/method/stage2/refinement:$framework"
export LEAN_PATH="$root/02_spec:$root/04_import/good:$root/05_proof:$root/07_counterexample:$framework/.lake/build/lib/lean"
