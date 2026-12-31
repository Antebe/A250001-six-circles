# Checking everything

Two sets of programs check the whole result, from the list of arrangements to the final number. They share the data and nothing else, with the exceptions named below.

| | first set, `first/` | second set, `second/` |
|---|---|---|
| origin | written while the proof was found, and used to accept each certificate | written afterwards from the text of the paper, with the aim to refute it |
| run | `sh check/first/run.sh 8 12` (8 jobs, 12 GB) | `sh check/second/run.sh 6` (6 jobs) |
| time on 12 cores, 16 GB | about 2 hours | about 1 hour |
| last line | `AUDIT COMPLETE: a(6) = 17299657` | `ALL 18 STEPS OK: a(6) = 313978 + 16985679 = 17299657` |

Before the first run: `sh check/setup.sh /path/to/python3`. It needs Python 3.12 or newer with the packages in `requirements.txt`, a C++17 compiler with OpenMP, GMP, zlib and xz. It unpacks the lists and compiles the programs into `check/work/`, which git
ignores; names like `data/arr_6.txt` in the programs mean the unpacked files there. Nothing is downloaded and nothing outside the repository is read. The `Dockerfile` in this folder lists the same things for Debian Linux. The quick steps can also run on a computer of GitHub: *Actions > check > Run workflow*.

One certificate (prod 100854) needs about 21 GB of memory in the first set; with less memory the computer swaps and it takes longer.

## The steps of the second set

Each step prints `ok` or `DIFFERENT`; one step alone: `sh check/second/run.sh 6 lorentz`. The logs are in `check/work/second/`.

| step | what is checked | expected |
|---|---|---|
| `list` | every code is a connected arrangement of six pseudocircles, no two are the same | 609423, 0 invalid, 0 repeated |
| `enumerate` | the lists for 3 to 6 curves made again by inserting a curve in every possible way | the same sets |
| `drawings` | every line of the tables: circles, orders of the crossings, map, canonical form | 600662 |
| `count` | the counting formula for the arrangements with at most five circles in one piece | 313978 |
| `five` | the four undrawable arrangements of five circles | 4 of 4 |
| `inherit` | which of the 609,423 contain one of these four | 4652, as stored |
| `angle` | angle sums of triples of circles | 7842 of 7842 |
| `hyp`, `lorentz`, `qlp`, `prod`, `tangent`, `collapse` | the certificates of these classes | 21, 116, 66, 173, 65, 18 |
| `box`, `endstates`, `trees`, `keyflow` | the class keyflow: single keys, impossible end positions, algebra of the motions, the graph of motions | 62, 24 + 5, 60, 35 |
| `flow` | everything together: from the certificates confirmed in this run, the motion rules exclude the rest | 8761 of 8761 |
| `published` (only on request) | comparison with the lists, drawings and undrawable arrangements that Felsner and Scheucher publish; downloads 270 MB | no contradiction |

**Where the second set uses the first one.** `angdump` (it names the circles and crossings; the result is compared with the list). For `qlp` the first program translates row numbers into inequalities, and each inequality is then checked again.
`keyflow/own_check.py` calls first programs for the box certificates, the algebra of the trees and the end positions; exactly these parts are checked again, without them, in the steps `box`, `trees` and `endstates`.

In the step `collapse` polynomial identities are tested modulo two random primes with 61 bits. The first set expands them exactly.

## Negative controls and tests

    check/work/python check/damage.py second 10        # or: first 10

changes certificates in one random place, or offers them for a drawable arrangement next to the right one. They have to be refused. A few changes are accepted because they do no harm: the same inequality under another
name; a strict sign or a piece that the proof does not need; a field that only the search programs used; or another valid inequality, for which the checker computes the factors itself. Each accepted change is printed and has to be looked at.
No certificate may be accepted for a drawable arrangement.

    sh check/second/tests.sh 1                         # 2 to 4 minutes; a larger number means more samples

compares what the lemmas and programs say with real circles. The numbers in section 16.3 of the paper come from long runs of these tests.

| test | question |
|---|---|
| `flow` | motions of real circles: is the first change on the list of the motion rule? |
| `angle`, `hyp` | do the inequalities hold at real drawings? |
| `lorentz_signs`, `lorentz_theory`, `orientation`, `orientation_exact` | do the signs of the determinants hold at real drawings? |
| `qlp`, `prod`, `tangent`, `box` | is a real drawing in the list of cases, and are all inequalities of its case true? |
| `collapse` | the three steps of the motion of section 13, carried out with real circles |
| `trees`, `trees_next`, `keyflow_motion`, `keyflow_degen`, `keyflow_orient` | the motions of section 14 with real circles, also with triple points and tangent circles |
| `endstates_*` | facts, rules and displayed formulas of appendix D |

## Reports

Each folder of the second set has a `REPORT.md`: what was read, which gaps were found, what was tested. They were written on 28 and 29 December 2026; program names in them that do not exist here belong to tests that were not kept. All gaps were gaps in the text and are closed in the
present paper. No wrong certificate and no false exclusion was found.

The programs and the reports were written by AI agents (Claude) under the direction of the author. They are not a review by an outside mathematician.

## Logs of complete runs

| log | what | result |
|---|---|---|
| [26 December, first set](logs/2026-12-26-first-programs.txt) | fresh clone of the working repository, 1 h 44 min | complete |
| [29 December, second set](logs/2026-12-29-second-programs.txt) | fresh clone of the working repository, 61 min; it had 16 steps then | all ok |
| [31 December, first set](logs/2026-12-31-first-programs.txt) | fresh clone of this repository, no network, no access to the folders of the work, 2 h 4 min | complete |
| [31 December, second set](logs/2026-12-31-second-programs.txt) | the same, 67 min | all 18 steps ok |
| [31 December, Linux](logs/2026-12-31-linux.txt) | the quick steps of the second set on a computer of GitHub, 57 min | all ok |
| [31 December, Lean](logs/2026-12-31-lean.txt) | the count, 7,842 exclusions, 63 certificates of the class `prod` | all accepted |
| [31 December, damage](logs/2026-12-31-damage.txt) | negative control for both sets | 508 of 520 refused, the other 12 do no harm |
