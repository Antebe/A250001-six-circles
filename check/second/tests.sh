#!/bin/sh
# Tests of the second set of programs on real circles: what the lemmas and the programs say about an arrangement has to be true for its drawings.  Not a part of the proof.
# usage: sh check/setup.sh ; sh check/second/tests.sh [SIZE (1)] [TEST ...]      SIZE: multiplies the number of samples.  Logs: check/work/tests.  The table in README.md says what each test does.
SIX=$(cd "$(dirname "$0")/../.." && pwd); W=$SIX/check/work; D=$W/data; C=$SIX/check/second; PY="$W/python -B"; N=${1:-1}; [ $# -gt 0 ] && shift; WANT="$*"; O=$W/tests; mkdir -p "$O"; bad=0
[ -e "$D/wit_6.txt" ] || { xz -dc "$SIX/drawings/as-found/wit_6.txt.xz" > "$D/wit_6.tmp"; mv "$D/wit_6.tmp" "$D/wit_6.txt"; }      # the drawings as they were found (decimal numbers)
awk 'BEGIN {srand(1)} rand() < .0004' "$D/wit_6.txt" > "$O/sample.txt"; awk '{print $1}' "$O/sample.txt" > "$O/sample_ids.txt"                                       # about 240 drawings
head -$((6 * N)) "$O/sample_ids.txt" > "$O/few_ids.txt"; head -$((60 * N)) "$O/sample_ids.txt" > "$O/some_ids.txt"; sed "s/$/ x/" "$D/undrawn.txt" > "$O/classes.txt"
t() {  # name, words that the last lines have to contain (a shell pattern), command
  name=$1; pat=$2; shift 2; case " $WANT " in "  "|*" $name "*) ;; *) return;; esac
  s=$(date +%s); (cd "$W" && "$@") > "$O/$name.log" 2>&1; x=$?; r=$(tail -${L:-1} "$O/$name.log" | tr '\n' ' ' | cut -c1-200)
  case "$(tail -40 "$O/$name.log")" in $pat) v=ok;; *) v=LOOK; bad=1;; esac; [ $x = 0 ] || { v="LOOK (exit $x)"; bad=1; }
  grep -qE "VIOLAT|WRONG|NOT IN |NOT FOUND|MISS|FAILS|DIFFERENT |Traceback|(false|violations|violated|wrong fact|wrong) [1-9]" "$O/$name.log" && { v="LOOK"; bad=1; }
  printf '%-22s %-5s %4ss  %s\n' "$name" "$v" $(($(date +%s) - s)) "$r"
}
cat > "$O/flow.sh" <<'END'
"$1" "$2" "$3" "$4" "$5" "$6" 1 | awk '{print} /^[SOIPVLE] / {m += $2; c += $14 + $15 + $16 + $17 + $18 + $19} /^A UNRESOLVED/ {u++}
END {printf "motions of real circles: %d, against the lists of the rules: %d, two events too close together to decide: %d\n", m, c, u}'
END
t flow "*against the lists of the rules: 0,*" sh "$O/flow.sh" "$W/bin/geotest" "$D/arr_6.txt" "$D/arr_5.txt" "$D/wit_6.txt" "$O/classes.txt" $((200 * N))
t angle "*violated 0*" $PY "$C/angle/tests/angle_control.py" 1 $((1000 * N)) "$W/second/seq_6.txt"
t hyp "*violations 0*" $PY "$C/hyp/hyp_check.py" num $((500 * N)) 1 "$W/second/seq_6.txt"
t lorentz_signs "*'viol': 0,*" $PY "$C/lorentz/tests/test_signs.py" "$O/sample_ids.txt" "$O/sample.txt"
t lorentz_theory "*normalisation*" $PY "$C/lorentz/tests/sign_theory.py"
t orientation "*R1 signs {-1: *} R2 signs {-1: *}*" $PY "$C/qlp/tests/orient_mc.py" $((20000 * N)) 1
t orientation_exact "*'R1': \[1\], 'R2': \[1\]*" $PY "$C/prod/tests/orient_test.py"
t qlp "*FINAL*'not_in_my_list': 0,*'row_failures': 0, 'orient_fail': 0, 'key_fail': 0*" $PY "$C/qlp/tests/reality.py" "$O/sample.txt" "$O/qlp.jsonl" 1
t prod "*'problems': 0}*" $PY "$C/prod/tests/test_draw.py" "$O/some_ids.txt" "$O/prod.jsonl"
t tangent "*RESULT*" $PY "$C/tangent_collapse/tests/tanreal.py" $((20 * N)) 1
t collapse "*RESULT*EVENTS*" $PY "$C/tangent_collapse/tests/colsim.py" $((20 * N)) 1
t box "*" $PY "$C/box/tests/boxreal.py" random $((10 * N)) 1
t endstates_facts "*positions with a wrong fact 0 undecided*" $PY "$C/endstates/tests/test_facts.py" 1 $((20 * N))
t endstates_charts "*END positions*wrong 0 undecided*" $PY "$C/endstates/tests/test_charts.py" 1 $((2 * N))
t endstates_rules "*'points'*" $PY "$C/endstates/tests/test_refute.py" 1 $((50 * N))
t endstates_pairs "*false 0*" $PY "$C/endstates/tests/test_pairs.py" 1 $((200 * N))
t endstates_hand "*false 0*" $PY "$C/endstates/tests/test_hand.py" 1 $((2000 * N))
t endstates_text "*formulas checked: 46*" $PY "$C/endstates/tests/tex_formulas.py"
t endstates_sides "*statements about sides: 88 all correct*" $PY "$C/endstates/tests/text_sides.py"
t trees '*"tests"*' $PY "$C/trees/tests/t_real.py" "$O/trees.jsonl" 1 $((20 * N))
t trees_next "*positions p*" $PY "$C/trees/tests/t_next.py" "$O/trees_next.jsonl" 1 $((5 * N))
t keyflow_motion "*not listed: 0 *" $PY "$C/keyflow/tests/t_motion.py" "$O/few_ids.txt" "$O/keyflow_motion.jsonl"
t keyflow_degen "*do not allow: 0*" $PY "$C/keyflow/tests/t_degen.py" "$O/few_ids.txt" "$O/keyflow_degen.jsonl" 1
t keyflow_orient "*Counter({('B', 1): *, ('A', 1): *})*" $PY "$C/keyflow/tests/t_orient.py"
echo; [ $bad = 0 ] && echo "all tests ok" || { echo "look at the logs in $O"; exit 1; }
