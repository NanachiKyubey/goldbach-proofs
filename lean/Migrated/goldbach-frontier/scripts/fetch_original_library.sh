#!/usr/bin/env bash
# Fetches the 481 library modules that this project imports from the original Lean development
# of the Riemann Hypothesis and GRH (Levent Alpöge, 20 November 2026), as mirrored unchanged at
#   https://github.com/leanprover-community/riemann-hypothesis  commit 40e56bab026552e089d7afcfeff08d2defb9c005
# into lean/vendor/release-lib/, and checks every file against MANIFEST.sha256.
# These files are not redistributed in this repository: that release carries no licence file.
#
# Usage: scripts/fetch_original_library.sh [--check-only]
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEST="$ROOT/lean/vendor/release-lib"
MANIFEST="$DEST/MANIFEST.sha256"
BASE="https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/40e56bab026552e089d7afcfeff08d2defb9c005/src"
check_only=0; [[ "${1:-}" == "--check-only" ]] && check_only=1
missing=0; bad=0; fetched=0
while read -r sum path; do
  [[ -n "$path" ]] || continue
  file="$DEST/$path"
  if [[ ! -f "$file" ]]; then
    if (( check_only )); then missing=$((missing+1)); continue; fi
    mkdir -p "$(dirname "$file")"
    curl --fail --silent --show-error --location --retry 4 --retry-delay 2 -o "$file.part" "$BASE/$path"
    mv "$file.part" "$file"; fetched=$((fetched+1))
  fi
  if [[ "$(sha256sum "$file" | cut -d' ' -f1)" != "$sum" ]]; then
    echo "digest mismatch: $path" >&2; bad=$((bad+1))
  fi
done < "$MANIFEST"
echo "fetched=$fetched missing=$missing mismatched=$bad total=$(grep -c . "$MANIFEST")"
(( bad == 0 && missing == 0 ))
