#!/usr/bin/env bash
set -eo pipefail
cd "$(dirname "$0")"
source env.bash
commit=eeb562f8443da693dda0511b36f0bfd155055aa1
upstream=https://github.com/hkust-zhiyao/LeanHardware.git
mkdir -p .build
for tool in python3 lean lake yosys iverilog vvp shasum; do
  command -v "$tool" >/dev/null || { echo "Missing $tool. See README.md and run bash scripts/setup.sh." >&2; exit 1; }
done
python3 -c 'import sys; assert sys.version_info >= (3,11), "Python 3.11+ required"'
lean --version | grep -q 'version 4\.29\.0,' || { echo 'Lean 4.29.0 required. Run bash scripts/setup.sh.' >&2; exit 1; }
# Keep the upstream code separate from the case and never modify a sibling checkout.
cache="$root/.build/upstream.git"
if [[ ! -d "$cache" ]]; then git init --bare -q "$cache"; fi
if ! git --git-dir="$cache" cat-file -e "$commit^{commit}" 2>/dev/null; then
  git --git-dir="$cache" fetch --no-tags --depth=1 "$upstream" "$commit"
fi
if [[ ! -f "$framework/.revision" || "$(cat "$framework/.revision")" != "$commit" ]]; then
  mkdir -p "$framework"
  git --git-dir="$cache" archive "$commit" method lakefile.toml lean-toolchain | tar -xf - -C "$framework"
  echo "$commit" >"$framework/.revision"
fi
(cd "$framework" && lake build) >.build/lake.log 2>&1 || { tail -40 .build/lake.log; exit 1; }
{
  echo "$commit"
  lean --version
  yosys -V
  python3 --version
  iverilog -V 2>/dev/null | sed -n '1p'
} >.build/version.log
