#!/bin/sh
# Prepares check/work (git ignores this folder): unpacks the lists, writes the lists of arrangement numbers that the programs read, compiles the C++ programs.
# usage: sh check/setup.sh [PYTHON]      PYTHON: a python3 with the packages of requirements.txt (default: python3).  A second call does no harm.
# needs: xz, zlib, GMP and a C++17 compiler with OpenMP (macOS: brew install gmp libomp xz;  Debian, Ubuntu: apt install g++ libgmp-dev zlib1g-dev xz-utils)
set -e
SIX=$(cd "$(dirname "$0")/.." && pwd); W=$SIX/check/work; F=$SIX/check/first; T=$SIX/check/second/tools
PY=$(command -v "${1:-python3}") || { echo "no python: ${1:-python3}"; exit 1; }
case "$PY" in /*) ;; *) PY=$(cd "$(dirname "$PY")" && pwd)/$(basename "$PY");; esac        # the programs run in other folders: an absolute path (a link is kept, a virtual environment needs it)
"$PY" -c 'import sys; sys.exit(sys.version_info < (3, 12))' || { echo "Python 3.12 or newer is needed; $PY is $("$PY" --version 2>&1)"; exit 1; }
"$PY" -c 'import flint, numpy, scipy, sympy, mpmath; print("python packages: ok")' || { echo "packages are missing: $PY -m pip install -r requirements.txt"; exit 1; }
mkdir -p "$W/data" "$W/bin"
printf '#!/bin/sh\nexec "%s" "$@"\n' "$PY" > "$W/python"; chmod +x "$W/python"
# 1. lists
for n in 2 3 4 5; do cp "$SIX/arrangements/arr_$n.txt" "$W/data/"; done
[ -e "$W/data/arr_6.txt" ] || { xz -dc "$SIX/arrangements/arr_6.txt.xz" > "$W/data/arr_6.tmp"; mv "$W/data/arr_6.tmp" "$W/data/arr_6.txt"; }
"$PY" "$SIX/check/lists.py"
# 2. programs
CXX=${CXX:-c++}; O="-O2 -std=c++17 -w"; OMP="-fopenmp"; INC=""; LIB=""
if [ "$(uname)" = Darwin ]; then B=$(brew --prefix 2>/dev/null || echo /opt/homebrew); OMP="-Xclang -fopenmp"; INC="-I$F/compat -I$B/include -I$B/opt/libomp/include"; LIB="-L$B/lib -L$B/opt/libomp/lib -lomp"; fi
for t in enum autos inherit flow verify verify_int angdump; do $CXX $O $OMP $INC -o "$W/bin/$t" "$F/$t.cpp" $LIB -lgmpxx -lgmp; done
cp "$W/bin/angdump" "$W/bin/angdump3"; cp "$W/bin/angdump" "$W/bin/angdump4"                       # the names that the programs call
for t in tool flow2 ineq; do $CXX $O $OMP $INC -o "$W/bin/$t" "$T/$t.cpp" $LIB; done
$CXX $O -o "$W/bin/jsplit" "$SIX/check/second/prod/jsplit.cpp" -lz
$CXX $O $OMP $INC -I"$T" -o "$W/bin/geotest" "$SIX/check/second/flow/tests/geotest.cpp" $LIB          # only for check/second/tests.sh
for t in angdump3 angdump4; do [ -e "$W/$t" ] || ln -s "bin/$t" "$W/$t"; done
echo "ready: $W"
