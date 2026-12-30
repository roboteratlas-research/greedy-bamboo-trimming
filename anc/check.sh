#!/bin/bash
# Lean 4.29.0. No lake, Mathlib or network downloads.
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
base="$(mktemp -d "${TMPDIR:-/tmp}/peaks-lean.XXXXXXXX")"
export LEAN_PATH="$base"
cleanup() {
    for f in Wiederkehr Eingriff Bambus Entscheidung Dynamik Acht Spitze Maximum; do
        if [[ -f "$base/$f.olean" && ! -L "$base/$f.olean" ]]; then rm -f "$base/$f.olean"; fi
    done
    rmdir "$base"
}
trap cleanup EXIT
"$LEAN" --version
for f in Wiederkehr Eingriff Bambus Entscheidung Dynamik Acht Spitze Maximum; do
    printf 'Checking Lean/%s.lean\n' "$f"
    "$LEAN" -s64000 -j1 -o "$base/$f.olean" "$PWD/Lean/$f.lean"
done
if grep -nE '(^|[^[:alnum:]_])(admit|sorry|axiom|unsafe)([^[:alnum:]_]|$)' Lean/{Wiederkehr,Eingriff,Bambus,Entscheidung,Dynamik,Acht,Spitze,Maximum}.lean; then
    echo 'Inspect the highlighted token.' >&2
    exit 1
fi
echo 'Recurrence, bounds and witnesses checked. The tree scans use native_decide.'
