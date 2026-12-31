# The drawings

For each of the **600,662** connected arrangements of six circles that can be drawn: one drawing. For fewer circles: 3, 21 and 980 drawings with 3, 4 and 5 circles (4 of the 984 arrangements of five pseudocircles have none).

| file | content |
|---|---|
| `drawings_3.txt`, `drawings_4.txt`, `drawings_5.txt`, `drawings_6.txt.xz` | the tables: one line for each arrangement |
| `atlas_3_4_5.pdf` | pictures of all drawings with 3, 4 and 5 circles |
| `check_drawings.py` | checks the tables, see below |
| `draw.py` | makes a picture of any drawing: `python3 draw.py 6 208945 > 208945.svg`, or a PDF of several: `python3 draw.py 6 1000-1200 some.pdf` |
| `found_later.csv` | the 158 arrangements that were first drawn after 23 November 2026, with the day |
| `as-found/` | the drawings as the search programs wrote them (decimal numbers, several files, some arrangements more than once) |
| `make_table.py` | how the tables were made from `as-found/` |

## Format

A line is the number of the arrangement (its line in `arrangements/arr_<n>.txt`, counted from 0) and then x, y, r for each circle: centre and radius. **All numbers are whole numbers.** Example from the table for three circles:

    1 3 4 3 7 3 3 5 3 3

is arrangement 1, drawn with the circles (3, 4) radius 3, (7, 3) radius 3 and (5, 3) radius 3. For six circles most numbers have two to four digits, the most delicate drawing needs 29.

## What has to be checked

For every line, that the circles have the crossing pattern of the arrangement with that number. Everything can be decided with whole numbers:

1. Two circles with centres at distance d cross twice if (r - s)² < d² < (r + s)², and are disjoint if d² is outside this range. Equality (tangency) must not occur.
2. On each circle, the order of the crossing points. A crossing point has coordinates a + b√G with rational a, b and a whole number G, so each comparison is a question about the sign of such numbers.
   No two crossing points may coincide (no point on three circles).
3. These orders determine the map of the drawing (which crossing is joined to which). It has to be isomorphic to the code in the list; a mirror image is allowed.

If all 600,662 lines pass, then a(6) is at least 17,299,657. Nothing else is needed for the lower bound: not how the drawings were found, and none of the proofs in `../proofs/`.

    python3 drawings/check_drawings.py                  # all 600,662 drawings: 1 to 2 minutes on 8 cores

[`check_drawings.py`](check_drawings.py) is written to be read: 120 lines, whole numbers, the Python standard library and nothing else. It does steps 1 to 3 for every line, and counts the plane patterns. Its last line is `a(6) >= 16985679 + 313978 = 17299657`.
The second number is the result of [`../arrangements/count_by_listing.py`](../arrangements/count_by_listing.py).

The two large sets of programs check the tables in other ways: `check/second/` with exact numbers and ball arithmetic, `check/first/` in C++ with whole numbers (and it checks the files in `as-found/` as well).

**Remark on `as-found/`.** The lines 0, 1 and 4 (counted from 0) of `wit_6_sig7.txt` carry a wrong number (171083). The programs skip them; the arrangement has other drawings.
