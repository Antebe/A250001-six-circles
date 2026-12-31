# The list of arrangements

An arrangement of *pseudocircles* is a set of closed curves of which any two are disjoint or cross exactly twice, with no point on three curves. Here are all **connected** ones on the sphere, up to homeomorphism
(mirror images count as the same): 1, 3, 21, 984 and **609,423** for 2, 3, 4, 5 and 6 curves. The question of this repository is which of them can be drawn with circles.

| file | content |
|---|---|
| `arr_2.txt` ... `arr_5.txt`, `arr_6.txt.xz` | one code per line. The **number of an arrangement** is its line, counted from 0 |
| `count_by_listing.py` | counts the arrangements whose pieces have at most five circles |
| `table_6.csv.xz` | for each of the 609,423: crossings, faces, symmetries, plane patterns, drawable (1 or 0) |

`xz -dc table_6.csv.xz | awk -F, '$6 == 1 {n++; s += $5} END {print n, s}'` prints `600662 16985679`: the number of drawable arrangements, and the number of connected arrangements of six circles in the plane.
The other 313,978 arrangements of the plane consist of pieces with at most five circles, and 16,985,679 + 313,978 = 17,299,657.

[`count_by_listing.py`](count_by_listing.py) finds the 313,978 by writing all these arrangements down, without a formula (5 seconds, Python standard library only). For up to five circles it gives the known numbers 1, 3, 14, 173, 16951.
The paper (section 3) and both sets of programs in `../check/` get the same number from a counting formula.

## The code

Number the crossings 0, 1, 2, ... At crossing v four pieces of curves begin; number their beginnings ("darts") counterclockwise 4v, 4v+1, 4v+2, 4v+3. Darts 4v+j and 4v+j+2 belong to the same curve.
The code names, for each dart in turn, the other end of its piece with two characters: the crossing and the place j. Crossings above 9 continue in ASCII order after `9`: `:` is 10, `;` is 11, `<` is 12, and so on.

Example: two crossing circles, `1013121100030201`. Dart 0 (crossing 0, place 0) leads to crossing 1, place 0; dart 1 to crossing 1, place 3; dart 2 to crossing 1, place 2; dart 3 to crossing 1, place 1; the second half says the same backwards.

One arrangement has many codes, because the crossings can be numbered in many ways. The lists contain one of them, chosen by a fixed rule (paper, section 4). To compare an arrangement of your own with the list, test whether the
two maps are isomorphic, or put both into a canonical form.

**Plane patterns.** On the sphere no face is special. In the plane one face is the outer one. So an arrangement on the sphere with F faces gives F patterns in the plane, or fewer if symmetries exchange faces.
That number is the column `plane_patterns`.

## How to repeat it

* *Make the list again:* every connected arrangement of n curves comes from one of n - 1 curves by inserting one curve (paper, Lemma 4.1). `sh check/second/run.sh 8 list enumerate` does this from two circles up to six and compares the
  sets. The first set of programs does it with `check/first/enum.cpp`.
* *Compare with a list by other people:* Felsner and Scheucher publish the same 609,423 arrangements, found with their own programs. `sh check/second/run.sh 8 published` downloads their files (270 MB) and compares: all four lists are equal.
