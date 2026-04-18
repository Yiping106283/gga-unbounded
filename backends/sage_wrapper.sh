#!/bin/bash
# Wrapper that replaces "sage -python3 groebner_basis.py" with our sympy version.
# The OCaml binary calls: sage -python3 /path/to/groebner_basis.py
# We intercept this and run: python3 /path/to/groebner_basis_sympy.py

SCRIPT_DIR="$(cd "$(dirname "$(readlink -f "$0" 2>/dev/null || realpath "$0" 2>/dev/null || echo "$0")")" && pwd)"

# sage -python3 <script> -> python3 <our_replacement>
if [ "$1" = "-python3" ]; then
    shift  # remove -python3
    shift  # remove the original groebner_basis.py path
    exec python3 "$SCRIPT_DIR/groebner_basis_sympy.py" "$@"
else
    echo "sage wrapper: unexpected arguments: $@" >&2
    exit 1
fi
