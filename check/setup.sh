#!/bin/sh
# Links used by all programs of the second check: /tmp/six-circles/{six-circle-arrangements,independent,independent-check,a6-verify,bin,scratch}.
# usage: sh independent/setup.sh [PYTHON]     PYTHON: a python3 with the packages of requirements.txt (default: python3)
# needs xz, zlib, GMP and a C++17 compiler with OpenMP (on macOS: Homebrew gmp and libomp).  Works in a fresh clone; a second call does no harm.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); REPO=${REPO:-$(cd "$HERE/.." && pwd)}; PY=$(command -v "${1:-python3}"); P=/tmp/six-circles
# a fresh clone: unpack data/*.xz, make the links of src/ and build the repository's program angdump4, which defines the labels of circles and crossings used in the certificates
for f in data/arr_6.txt data/wit_6.txt src/data src/work_qlp/certs src/angdump4; do [ -e "$REPO/$f" ] || { bash "$REPO/src/setup_clone.sh"; break; }; done
# certificates above 100 MB are stored in pieces: put them together (about 3 GB)
for f in "$REPO"/certs/prod/*.part00; do w=${f%.part00}; [ -e "$w" ] || { cat "$w".part[0-9][0-9] > "$w.tmp"; mv "$w.tmp" "$w"; }; done
mkdir -p $P/bin $P/scratch
for l in "$REPO:six-circle-arrangements" "$HERE/independent-check:independent-check" "$HERE/a6-verify:a6-verify" "$HERE:independent"; do t=$P/${l##*:}; rm -f "$t"; ln -s "${l%:*}" "$t"; done
printf '#!/bin/sh\nexec "%s" "$@"\n' "$PY" > $P/bin/python3.13; chmod +x $P/bin/python3.13
$P/bin/python3.13 -c "import flint, numpy, scipy, sympy, mpmath; print('python packages ok')"
# C++ programs
OMP=""; [ -d /opt/homebrew/opt/libomp ] && OMP="-Xclang -fopenmp -I/opt/homebrew/opt/libomp/include -L/opt/homebrew/opt/libomp/lib -lomp" || OMP="-fopenmp"
CXX=${CXX:-c++}; I=$P/independent-check
for f in tool flow2 ineq; do $CXX -O2 -std=c++17 $OMP -o $I/$f $I/$f.cpp; done
mkdir -p $P/a6-verify/keyflow/bin $P/a6-verify/keyflow/out; cp $I/tool $P/a6-verify/keyflow/bin/tool; cp $I/tool $P/a6-verify/frame_qlp/tool
$CXX -O2 -std=c++17 -o $P/a6-verify/prod/jsplit $P/a6-verify/prod/jsplit.cpp -lz
echo "links and programs are ready in $P"
