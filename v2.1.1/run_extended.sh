#!/bin/bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
compare_output() {
    name=$1
    shift
    python3 "$@" > "$tmpdir/$name.txt"
    diff -u "$name.txt" "$tmpdir/$name.txt"
    printf '%s passed\n' "$name"
}
compare_output normalization check_normalization.py
compare_output subdivision check_subdivision.py
compare_output selective check_selective.py
compare_output exact check_exact.py
compare_output outputs test_outputs.py
compare_output outputs_exact test_outputs.py --exact-degree
