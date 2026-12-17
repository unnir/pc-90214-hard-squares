#!/usr/bin/env bash
# Run in a Lean 4.33.1 environment with Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for name in PathLemma Pencil Images; do
    echo "Checking $name.lean"
    lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean" | tee "$work/$name.log"
    if grep -Fq 'sorryAx' "$work/$name.log"; then
        exit 1
    fi
done
