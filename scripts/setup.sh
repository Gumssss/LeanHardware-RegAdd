#!/usr/bin/env bash
# Download local tools for the two supported host configurations.
set -euo pipefail
cd "$(dirname "$0")/.."
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    lean=lean-4.29.0-darwin_aarch64
    lean_sha=74309b8f2312f0e8608e0281fd47b08d213bcd53f3c2099fcd10ce3a1a46f0c8
    suite=oss-cad-suite-darwin-arm64-20250318.tgz
    suite_sha=df891629bc6fabcac91fce806192b81a1f953cd70a198fff7e7099d404941a4c ;;
  Linux-x86_64)
    lean=lean-4.29.0-linux
    lean_sha=089f7e513ed3e9436d191f4986330c0b53809c86b5997f5eb7f25550c374fa48
    suite=oss-cad-suite-linux-x64-20250318.tgz
    suite_sha=f499fb02b8ed94c578b910da5f461056da6304ac21233b27aa501ff8055ab1e3 ;;
  *) echo "Use Linux x86_64 (including WSL2) or Apple Silicon macOS. Other hosts can provide tools on PATH." >&2; exit 1 ;;
esac
for t in git tar curl shasum; do command -v "$t" >/dev/null || { echo "Missing $t" >&2; exit 1; }; done
mkdir -p .tools/bin .tools/downloads
export PATH="$PWD/.tools/bin:$PATH"
if ! python3 -c 'import sys; sys.exit(sys.version_info < (3,11))' 2>/dev/null; then
  command -v uv >/dev/null || { echo 'Install Python 3.11+ or uv first.' >&2; exit 1; }
  py="$(uv python find 3.12 2>/dev/null || { uv python install 3.12 >&2; uv python find 3.12; })"
  ln -sf "$py" .tools/bin/python3
  hash -r
fi
download_checked() {
  local url="$1" dest="$2" sha="$3"
  if [[ ! -f "$dest" ]] || ! echo "$sha  $dest" | shasum -a 256 -c - >/dev/null; then
    curl --fail --location --retry 3 --proto '=https' --proto-redir '=https' -o "$dest.part" "$url"
    echo "$sha  $dest.part" | shasum -a 256 -c -
    mv "$dest.part" "$dest"
  fi
}
if [[ ! -x .tools/lean/bin/lean || ! -f .tools/.lean-"$lean_sha" ]]; then
  archive=".tools/downloads/$lean.tar.zst"
  download_checked "https://github.com/leanprover/lean4/releases/download/v4.29.0/$lean.tar.zst" "$archive" "$lean_sha"
  if command -v zstd >/dev/null; then
    zstd -dc "$archive" | tar -xf - -C .tools
  else
    py=python3
    if ! python3 -c 'import zstandard' 2>/dev/null; then
      python3 -m venv .tools/decompress
      py=.tools/decompress/bin/python
      "$py" -m pip install 'zstandard==0.25.0'
    fi
    "$py" -c 'import sys,zstandard; zstandard.ZstdDecompressor().copy_stream(open(sys.argv[1],"rb"),sys.stdout.buffer)' "$archive" | tar -xf - -C .tools
  fi
  ln -sfn "$lean" .tools/lean
  touch ".tools/.lean-$lean_sha"
fi
if [[ ! -x .tools/oss-cad-suite/bin/yosys || ! -f .tools/.cad-"$suite_sha" ]]; then
  download_checked "https://github.com/YosysHQ/oss-cad-suite-build/releases/download/2025-03-18/$suite" ".tools/downloads/$suite" "$suite_sha"
  tar -xzf ".tools/downloads/$suite" -C .tools
  touch ".tools/.cad-$suite_sha"
fi
source env.bash
lean --version
yosys -V
python3 --version
echo 'Ready. Run bash run.sh'
