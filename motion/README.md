# Six circles counted by motion

**This folder is not needed for a(6) = 17,299,657.** It answers another question.

The entry A250001 of the OEIS calls two arrangements the same if one can be moved into the other *with all circles staying circles* and without a change of the crossing pattern. Its terms, up to a(5) = 16951, were computed by crossing pattern.
For six circles the two ways of counting differ: by motion there are **at least 17,299,816** arrangements, 159 more. The proofs are in section 17 of the [paper](../paper/six-circles-proof.pdf). Whether 17,299,816 is exact is not known; a numerical search
suggests it (remark at the end of that section).

| arrangement on the sphere | faces | reason | gain |
|---|---|---|---|
| 208945, 209181 | 30, 30 | two drawings that no motion connects | 60 |
| 507840, 507844 | 32, 32 | the same | 64 |
| 92634, 95335, 84467 | 26, 24, 28 | the arrangement has a symmetry, but no motion carries it out | 11 + 11 + 13 |

## Repeat it

The finite parts, with whole numbers and the Python standard library only:

    python3 motion/check_split.py motion/split.json                        # the four arrangements with two islands, 6 seconds
    python3 motion/check_symmetries.py arrangements/arr_6.txt.xz           # the three symmetric ones, 1 second

`motion/verify_split.py motion/split.json` is a second program for the first four, written separately (needs sympy).

| file | content |
|---|---|
| `split.json` | for each of the four arrangements two drawings with whole numbers, the sign that no motion can change, and the identity that proves it |
| `symmetric.json` | for each of the three symmetric arrangements a drawing with whole numbers |
