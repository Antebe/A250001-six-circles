#!/bin/bash
# Regenerate the Lean data of the product-relaxation certificates and check them in Lean, one module at a time.
#   run from src/:   bash lean_certs.sh [MAXMB]        (MAXMB: size cap of a box-data module, default 200)
# Writes lean/CircleCount/ProdCert/Data/{C<id>,B<id>,S<id>,All}.lean (generated, git-ignored) and logs one line per module to
# lean/CircleCount/ProdCert/Data/build.log: module, ok / FAIL, wall time, Lake's time for the module, max RSS, size.  See lean/CERTS.md.
set -u
MAXMB=${1:-200}
PY=${PYTHON:-python3}
OUT=../lean/CircleCount/ProdCert/Data
mkdir -p $OUT
ids=$(ls ../certs/prod | sed -n 's/^\([0-9]*\)\.json\.gz$/\1/p' | sort -n)
nice -n 15 $PY export_cert_lean.py $OUT $ids                     # cases by cones   -> C<id>.lean
nice -n 15 $PY export_cert_lean.py --boxes $OUT $MAXMB $ids | tee $OUT/export_boxes.log      # cases by charts -> B<id>.lean
big=$(awk '$2 == "skipped" {print $1}' $OUT/export_boxes.log)    # above the cap: one module per case, B<id>_<n>.lean
if [ -n "$big" ]; then nice -n 15 $PY export_cert_lean.py --boxes-split $OUT $MAXMB $big | tee -a $OUT/export_boxes.log; fi
# cases whose chart boxes carry trees (split, cut, flip) -> S<id>.lean (S<id>_<n>.lean above the cap); only files with cases by charts
# that are not checked in B<id> (or that the box export skipped) can have them
tids=$(awk '$2 == "skipped" || /"cases_other": [1-9]/ {print $1}' $OUT/export_boxes.log | sort -un)
: > $OUT/export_trees.log
if [ -n "$tids" ]; then nice -n 15 $PY export_cert_lean.py --trees $OUT $MAXMB $tids | tee $OUT/export_trees.log; fi
bigt=$(awk '$2 == "skipped" && $4 == "above" {print $1}' $OUT/export_trees.log)
if [ -n "$bigt" ]; then nice -n 15 $PY export_cert_lean.py --trees-split $OUT $MAXMB $bigt | tee -a $OUT/export_trees.log; fi
nice -n 15 $PY export_cert_lean.py --index $OUT                  # All.lean
export PATH=$HOME/.elan/bin:$PATH
if [ "$(uname)" = Darwin ]; then TIMEOPT=-l; else TIMEOPT=-v; fi        # max RSS: BSD time -l (bytes), GNU time -v (KB)
cd ../lean
nice -n 15 lake build CircleCount.ProdCert.Sound CircleCount.ProdCert.SoundBox CircleCount.ProdCert.SoundSplit
: > CircleCount/ProdCert/Data/build.log
for f in $(ls -Sr CircleCount/ProdCert/Data/[CBS]*.lean); do
  m=$(basename $f .lean)
  t0=$(date +%s)
  out=$( { /usr/bin/time $TIMEOPT nice -n 15 lake build CircleCount.ProdCert.Data.$m 2>&1; } 2>&1 )
  t1=$(date +%s)
  if [ $TIMEOPT = -l ]; then rss=$(echo "$out" | grep "maximum resident" | awk '{print int($1 / 1048576)}')
  else rss=$(echo "$out" | grep -i "maximum resident" | awk '{print int($NF / 1024)}'); fi
  lt=$(echo "$out" | grep -o "Built CircleCount.ProdCert.Data.$m ([0-9.]*m\?s)" | grep -o "([0-9.]*m\?s)")
  if echo "$out" | grep -q "error"; then st=FAIL; else st=ok; fi
  echo "$m $st wall=$((t1-t0))s lake=$lt rss=${rss}MB size=$(wc -c < $f | tr -d ' ')" | tee -a CircleCount/ProdCert/Data/build.log
done
nice -n 15 lake build CircleCount.ProdCert.Data.All
