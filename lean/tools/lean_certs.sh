#!/bin/bash
# Certificates of the class prod checked in Lean: they are written as Lean modules into lean/CircleCount/ProdCert/Data (git ignores that folder), and every module is built.
# usage: bash lean/tools/lean_certs.sh ID ...      or: all      env PYTHON (python3), MAXMB (200: above this size one module for each case)
# First: cd lean ; lake exe cache get ; lake build CircleCount.ProdCert.Sound CircleCount.ProdCert.SoundBox CircleCount.ProdCert.SoundSplit
# "all" writes about 8 GB of modules, needs about 25 GB more for the build products, and takes several hours.  At the end leancount.py says how many certificates are checked completely.
set -u
T=$(cd "$(dirname "$0")" && pwd); L=$(dirname "$T"); P=$L/../proofs/prod; OUT=$L/CircleCount/ProdCert/Data; PY=${PYTHON:-python3}; MAXMB=${MAXMB:-200}; X="$PY $T/export_cert_lean.py"; mkdir -p "$OUT"
[ "${1:-}" = all ] && set -- $(ls "$P" | sed -n 's/^\([0-9]*\)\.json\.gz\(\.part00\)\{0,1\}$/\1/p' | sort -n)
[ $# -gt 0 ] || { sed -n 2,6p "$0"; exit 1; }
for i in "$@"; do
  $X "$OUT" "$i"                                                                                         # cases by cones                    -> C<id>.lean
  $X --boxes "$OUT" "$MAXMB" "$i" | tee "$OUT/.last"; grep -q "^$i skipped" "$OUT/.last" && $X --boxes-split "$OUT" "$MAXMB" "$i"      # cases by charts -> B<id>.lean or B<id>_<n>.lean
  $X --trees "$OUT" "$MAXMB" "$i" | tee "$OUT/.last"; grep -q "^$i skipped above" "$OUT/.last" && $X --trees-split "$OUT" "$MAXMB" "$i"  # charts with trees -> S<id>.lean or S<id>_<n>.lean
done
rm -f "$OUT/.last"; $X --index "$OUT"                                                                    # All.lean
cd "$L" || exit 1; export PATH=$HOME/.elan/bin:$PATH
for i in "$@"; do for f in $(ls CircleCount/ProdCert/Data/[CBS]"$i".lean CircleCount/ProdCert/Data/[BS]"$i"_*.lean 2>/dev/null); do
  m=$(basename "$f" .lean); t=$(date +%s); if lake build "CircleCount.ProdCert.Data.$m" > "$OUT/$m.log" 2>&1; then s=ok; rm -f "$OUT/$m.log"; else s=FAIL; fi
  echo "$m $s wall=$(($(date +%s) - t))s size=$(wc -c < "$f" | tr -d ' ')" | tee -a "$OUT/build.log"
done; done
"$PY" "$T/leancount.py"
