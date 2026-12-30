#!/bin/sh
# The second check of a(6) from beginning to end, with the programs in this folder only (and the data and certificates of the repository).
# usage: sh independent/setup.sh [PYTHON] ; sh independent/run_second_check.sh [JOBS] [STEP ...]        logs and summary: /tmp/six-circles/scratch/second
# steps: list enumerate drawings count angles hyp lorentz qlp prod tangent collapse box endstates trees keyflow flow     (default: all of them, in this order)
# one more step only on request: published (downloads 270 MB from the homepage of Felsner and Scheucher and compares their lists and drawings with ours)
P=/tmp/six-circles; R=$P/six-circle-arrangements; D=$R/data; A=$P/a6-verify; I=$P/independent-check; PY="$P/bin/python3.13 -B"; J=${1:-4}; [ $# -gt 0 ] && shift
O=$P/scratch/second; mkdir -p "$O"; S="$O/summary.txt"; export PYTHONDONTWRITEBYTECODE=1
ids() { awk '$1 == 6 {print $2}' "$D/$1_nonreal_6.txt"; }
say() { case "$2" in $3) v=ok;; *) v=DIFFERENT;; esac; printf '%-10s %-10s %s\n' "$1" "$v" "$2" | tee -a "$S"; }      # step, result, expected result (a shell pattern)
want() { [ -z "$STEPS" ] && return 0; case " $STEPS " in *" $1 "*) return 0;; esac; return 1; }
STEPS="$*"; [ "$STEPS" = all ] && STEPS=""
cd "$O" || exit 1; [ -z "$STEPS" ] && : > "$S"

if want list; then                                              # the list: every code is a connected arrangement of six pseudocircles, all different
  for n in 2 3 4 5 6; do "$I/tool" codes "$D/arr_$n.txt" $n > canon_$n.txt; "$I/tool" auts "$D/arr_$n.txt" > auts_$n.txt; done
  say list "$(awk '$8 != "ok" {b++} {if ($1 in s) d++; s[$1] = 1; f += $6} END {printf "%d codes, %d invalid, %d repeated, sum of the orbit numbers %d", NR, b + 0, d + 0, f}' canon_6.txt)" "609423 codes, 0 invalid, 0 repeated, sum of the orbit numbers 17237691"
fi
if want enumerate; then                                         # the lists made again by the insertion of one curve (own program), each from the list before
  (cd "$I/enumeration" && for n in 3 4 5 6; do $PY full.py $n "$J" || break; done) > enumerate.txt 2>&1; say enumerate "$(grep -c 'SETS EQUAL: True' enumerate.txt) of 4 lists made again: $(awk '/SETS EQUAL/ {printf "%s ", $10}' enumerate.txt)" "4 of 4 lists made again: 3 21 984 609423 "
fi
case " $STEPS " in *" published "*)
  U=https://www3.math.tu-berlin.de/diskremath/pseudocircles; mkdir -p published
  for f in pseudocircles/connected/all3.mod2s6 pseudocircles/connected/all4.mod2s6 pseudocircles/connected/all5.mod2s6 pseudocircles/connected/all6.mod2s6 circles/intersecting/arr4_8_of_8.txt \
    circles/intersecting/arr5_277_of_278.txt circles/intersecting/arr6_digonfree_2128_of_2131.txt circles/biconnected/bicon_5_all.txt; do g=published/${f##*/}; [ -s "$g" ] || curl -fsSL -o "$g" "$U/$f"; done
  mkdir -p published/undrawable; for f in $(curl -fsSL "$U/?show=nomorecircles" | grep -oE 'nomorecircles/[A-Za-z0-9_./]+[.]mod2s6"' | tr -d '"' | sort -u); do g=published/undrawable/${f##*/}; [ -s "$g" ] || curl -fsSL -o "$g" "$U/$f"; done
  for n in 3 4 5 6; do $PY "$I/enumeration/compare_fs.py" published/all$n.mod2s6 $n "$D/arr_$n.txt" published/work "$J"; done > published.txt 2>&1
  $PY "$I/enumeration/published_drawings.py" published "$D" "$I/results/my_undrawn.txt" published/work > published_drawings.txt 2>&1
  (cd "$I/enumeration" && $PY published_undrawable.py "$O/published/undrawable" "$D" "$I/results/my_undrawn.txt" "$O/published/work") > published_undrawable.txt 2>&1
  say published "$(grep -c ': EQUAL' published.txt) of 4 lists equal; $(grep -c 'contradictions: 0' published_drawings.txt) of 4 classes of drawings without contradiction; $(tail -1 published_undrawable.txt)" "4 of 4 lists equal; 4 of 4 classes of drawings without contradiction; 15 of 15 published undrawable *";;
esac
if want drawings; then                                          # all drawings with ball arithmetic -> maps -> canonical forms
  for n in 3 4 5 6; do (cd "$I" && $PY run_geom.py $n "$O/seq_$n.txt" "$J" 2>> "$O/geom.err"); "$I/tool" seqs seq_$n.txt > dcanon_$n.txt; done
  $PY - <<'EOF' > drawings.txt
canon = [l.split() for l in open('canon_6.txt')]; pos = {c[0]: i for i, c in enumerate(canon)}; S = set()
for l in open('dcanon_6.txt'):
    i, _, _, h = l.rstrip('\n').split(';')
    if pos.get(h) == int(i): S.add(int(i))
open('drawn.txt', 'w').write('\n'.join(map(str, sorted(S)))); print(len(S), 'arrangements have a verified drawing, sum of their orbit numbers', sum(int(canon[i][5]) for i in S))
und = {int(l.split()[0]) for l in open('/tmp/six-circles/independent-check/results/my_undrawn.txt')}; print('drawn and excluded lists are complementary:', S == set(range(len(canon))) - und)
EOF
  say drawings "$(tr '\n' ';' < drawings.txt)" "600662 arrangements have a verified drawing, sum of their orbit numbers 16985679;*complementary: True;"
fi
if want count; then $PY "$I/count.py" > count.txt; say count "$(tail -1 count.txt | cut -c1-137)" "circles*'14', '173', '16951', '313978'?*"; fi
if want angles; then "$I/ineq" codes "$D/arr_6.txt" "$I/results/my_undrawn.txt" > ineq.txt; $PY "$P/independent/verify_angles.py" ineq.txt > angles.txt 2>&1; say angles "$(tail -1 angles.txt)" "angle certificates correct: 7842 of 7842"; fi
if want hyp; then (cd "$I" && $PY hyp_check.py certs) > hyp.txt; say hyp "$(tail -1 hyp.txt)" "21 of 21 *"; fi
if want lorentz; then ids lorentz > lorentz.ids; $PY "$A/lorentz/mine/check.py" 6 -1 "$R/certs/lorentz" - < lorentz.ids > lorentz.txt 2>&1; say lorentz "$(grep -c ' CONFIRMED' lorentz.txt) of $(wc -l < lorentz.ids | tr -d ' ') confirmed" "116 of 116 confirmed"; fi
if want qlp; then
  ids qlp | sed 's/$/ 0,1,2,3,4,5/' > qlp.jobs
  (cd "$R/src" && NCW=1/4,1,4 PYTHONPATH=. $PY "$A/frame_qlp/repo_dump.py" "$O/qlp_dump.jsonl" < "$O/qlp.jobs") > qlp_dump.log 2>&1      # only the transcription of the row numbers
  (cd "$A/frame_qlp" && $PY mycheck.py "$O/qlp_dump.jsonl") > qlp.txt 2>&1; say qlp "$(tail -1 qlp.txt)" "*66 of 66 confirmed"
fi
if want prod; then
  mkdir -p "$A/prod/tmp"; rm -f prod_*.jsonl; ids prod | xargs -P "$J" -n 1 sh -c 'cd '"$A"'/prod && '"$PY"' mycheck.py $0 > '"$O"'/prod_$0.jsonl 2>&1'
  say prod "$(cat prod_*.jsonl | $PY -c "import sys, json; r = [json.loads(l) for l in sys.stdin if l.startswith('{')]; print(sum(bool(x.get('ok', x.get('verified'))) for x in r), 'of', len(r), 'verified')")" "173 of 173 verified"
fi
# the next six steps use one core each and do not depend on each other: they run side by side if JOBS is 4 or more
step_tangent() { ids tangent | sed 's/^/6 /' | $PY "$A/tangent_collapse/tools/tanchk.py" > tangent.txt 2> tangent.log; say tangent "$(tail -1 tangent.log)" "*65 of 65 confirmed"; }
step_collapse() { ids collapse | sed 's/^/6 /' | $PY "$A/tangent_collapse/tools/colchk.py" > collapse.txt 2> collapse.log; say collapse "$(tail -1 collapse.log)" "*18 of 18 confirmed"; }
step_box() { (cd "$A/tangent_collapse/box" && $PY boxchk.py ALL) > box.txt 2>&1; say box "$(grep -c ' CONFIRMED' box.txt) of 62 confirmed" "62 of 62 confirmed"; }
step_endstates() { (cd "$A/endstates" && mkdir -p out tmp && export CERTS="$R/certs/touchpt" CERTS5="$R/certs/fivept" && $PY check_touch.py && $PY check_five.py) > endstates.txt 2>&1
  say endstates "$(grep -c '^lemma.*CONFIRMED' endstates.txt) of 24 and $(grep -c '^[0-9]* CONFIRMED' endstates.txt) of 5 confirmed" "24 of 24 and 5 of 5 confirmed"; }
step_trees() { (cd "$A/treestates" && mkdir -p out && $PY trees.py q 7 "$O/trees.jsonl") > trees.txt 2>&1; say trees "$(tail -1 trees.txt)" "60 nodes confirmed, 0 not, QQ*"; }
step_keyflow() { mkdir -p "$A/keyflow/out"; rm -f "$A/keyflow/out/own_check.json"; (cd "$A/keyflow" && $PY own_check.py) > keyflow.txt 2>&1; say keyflow "$(grep -c ' OK ' keyflow.txt) of 35 accepted" "35 of 35 accepted"; }
for s in tangent collapse box endstates trees keyflow; do
  if want $s; then if [ "$J" -ge 4 ]; then step_$s & else step_$s; fi; fi
done
wait
if want flow; then
  "$I/flow2" sets "$D/arr_6.txt" "$D/arr_5.txt" "$I/results/my_undrawn.txt" > "$A/consolidate/sets.txt"
  (cd "$A/consolidate" && SECOND="$O" $PY consolidate.py) > flow.txt 2>&1; say flow "$(grep 'confirmed in total' flow.txt)" "confirmed in total: 8761 of 8761"
fi
echo; cat "$S"; good=$(awk '$2 == "ok"' "$S" | wc -l | tr -d ' '); bad=$(grep -c DIFFERENT "$S")
if [ -z "$STEPS" ]; then
  if [ "$good" = 16 ] && [ "$bad" = 0 ]; then $PY - <<'EOF'
import re
a = int(re.search(r"n = 0\.\.6: \[.*?'(\d+)'\]", open('count.txt').read().splitlines()[-1]).group(1)); b = int(re.search(r'orbit numbers (\d+)', open('drawings.txt').read()).group(1))
print(f'\nALL 16 STEPS OK:  a(6) = {a} (at most five circles in one component) + {b} (connected) = {a + b}')
EOF
  else printf '\nNOT CONFIRMED: %s of 16 steps ok, %s different\n' "$good" "$bad"; exit 1; fi
fi
[ "$bad" = 0 ]
