# Six circles counted by motion

The entry A250001 of the OEIS calls two arrangements the same if one can be moved into the other, all circles staying circles and the crossing pattern not changing. Counted in this
way there are **at least 17,299,816** arrangements of six circles, 159 more than by crossing pattern (17,299,657). The proofs are in section 17 of the paper. That the number is exact is a conjecture.

| arrangement on the sphere | faces | reason | gain |
|---|---|---|---|
| 208945, 209181 | 30, 30 | two drawings that no motion connects | 60 |
| 507840, 507844 | 32, 32 | the same | 64 |
| 92634, 95335, 84467 | 26, 24, 28 | the arrangement has a symmetry, but no motion carries it out | 11 + 11 + 13 |

Checks of the finite parts, exact and without other packages:

    python3 check_split.py split.json                      # the four arrangements with two islands, 6 seconds
    python3 check_symmetries.py ../data/arr_6.txt.xz       # the three symmetric ones, 1 second

`verify_split.py split.json` is a second program for the first four, written separately (needs sympy and mpmath). `PROOF.md` has the proofs for the three symmetric arrangements with more
remarks than the paper; `SURVEY.md` describes the numerical search behind the conjecture.
