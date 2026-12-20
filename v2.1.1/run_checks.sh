#!/bin/bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
case "$*" in
  "") set -- --pdf ;;
  --tex-only) set -- ;;
  *) echo "Usage: bash run_checks.sh [--tex-only]" >&2; exit 2 ;;
esac
g++ -O3 -Wall -Wextra -pedantic -std=c++17 check_rooted.cpp -o check_rooted
python3 check_appendix.py "$@"
python3 check.py
./check_rooted < trees.txt
python3 test_rooted.py
python3 check_replies.py
python3 check_all_a.py trees.txt
python3 build.py --self-test
python3 rotation.py
python3 verify_post_edges.py
python3 check_exact.py
