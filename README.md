# The number of arrangements of six circles in the plane

**a(6) = 17,299,657**, the next term of [OEIS A250001](https://oeis.org/A250001) after 1, 3, 14, 173, 16951, counted by crossing pattern.

Two circles may be disjoint, one inside the other, or cross in two points; circles that touch and points on three circles are not allowed. Two arrangements are the same if a deformation of the plane (or a deformation and a reflection) takes one to the
other; the circles need not stay round on the way.

This repository contains the complete computer-assisted proof: every drawing, every certificate, the programs that check them, and the text.

| | | |
|---|---:|---|
| connected arrangements of six *pseudo*circles on the sphere | 609,423 | [`arrangements/`](arrangements/README.md) |
| of these with a drawing | 600,662 | [`drawings/`](drawings/README.md) |
| of these with a proof that no drawing exists | 8,761 | [`proofs/`](proofs/README.md) |
| arrangements in the plane from the 600,662, and from pieces with at most five circles | 16,985,679 + 313,978 | **= 17,299,657** |

**Status (31 December 2026).** Two separately written sets of programs confirm every step, and each lemma of the paper has been read with the aim to refute it. The programs, the second check and a large part of the text were made with AI tools (Claude)
under the direction of the author. **No mathematician outside the project has reviewed the proof yet.**

## Where to find what

| folder | content |
|---|---|
| [`paper/`](paper/six-circles-proof.pdf) | the proof as a text: [PDF](paper/six-circles-proof.pdf) and LaTeX |
| [`arrangements/`](arrangements/README.md) | the list of the 609,423 arrangements, and a table with the numbers needed for the count |
| [`drawings/`](drawings/README.md) | 600,662 drawings with whole numbers, a program that makes pictures, and an [atlas](drawings/atlas_3_4_5.pdf) for 3, 4 and 5 circles |
| [`proofs/`](proofs/README.md) | 8,761 proofs, one folder for each method, and an [index](proofs/index.csv) |
| [`lean/`](lean/README.md) | what is proved in the proof assistant Lean: the count, 7,842 of the exclusions, most identities of the largest class |
| [`check/`](check/README.md) | the programs that check all this, tests of these programs, and logs |
| [`motion/`](motion/README.md) | not needed for a(6): if the circles have to stay round during the deformation, there are more, at least 17,299,816 |
| [`TIMELINE.md`](TIMELINE.md) | how the proof grew, day by day |

## How to repeat it

Every part can be repeated without the others and without our programs. The descriptions in the folders say exactly what has to be checked.

| part | without our programs | with our programs | proves |
|---|---|---|---|
| list | insert a sixth curve into the 984 arrangements of five in every possible way, or compare with the [list of Felsner and Scheucher](https://www3.math.tu-berlin.de/diskremath/pseudocircles/) | steps `list`, `enumerate`, `published` | 609,423 |
| drawings | a line of the table is six circles with whole numbers: find the crossings, compare with the list | [`check_drawings.py`](drawings/check_drawings.py), 2 minutes; step `drawings` | a(6) ≥ 17,299,657, together with the count |
| count | write down all arrangements whose pieces have at most five circles, or use the formula in section 3 of the paper | [`count_by_listing.py`](arrangements/count_by_listing.py), 5 seconds; step `count` | 313,978 |
| proofs | read the lemma, then expand a sum and see that it is 0; the simplest class (angles) settles 7,842 of the 8,761 | steps `angle` ... `flow`, 1 hour | a(6) ≤ 17,299,657 |

All at once:

    git clone https://github.com/Antebe/A250001-six-circles.git ; cd A250001-six-circles          # about 7 GB to download, 14 GB on the disk
    python3.13 -m venv .venv ; .venv/bin/pip install -r requirements.txt                           # Python 3.12 or newer; also a C++ compiler, GMP, zlib, xz
    sh check/setup.sh .venv/bin/python3
    sh check/second/run.sh 6                                                                       # about 1 hour on 12 cores; last line: ALL 18 STEPS OK
    sh check/first/run.sh 8 12                                                                     # about 2 hours; last line: AUDIT COMPLETE

Only the lower bound, a(6) ≥ 17,299,657: two short programs that need nothing but Python, and none of the large files.

    git clone --filter=blob:none --no-checkout https://github.com/Antebe/A250001-six-circles.git ; cd A250001-six-circles
    git sparse-checkout set --no-cone '/*' '!/proofs/prod/' '!/proofs/collapse/' ; git checkout main
    python3 arrangements/count_by_listing.py ; python3 drawings/check_drawings.py                  # 2 minutes

**What has to be trusted at the end:** the lemmas of the paper (sections 3 to 14), and the programs; there are two sets, written separately, and both reach the same result. Section 16 of the paper lists this in detail.

**What is not here:** the programs that searched for the drawings and the certificates. Nothing in this repository depends on them: a drawing or a certificate is right or wrong, however it was found.

## Words

*By crossing pattern* or *by motion*: OEIS words the question with motions during which all circles stay circles. The published terms were computed by crossing pattern, as here. For six circles the two counts differ; section 17 of the paper and `motion/`
have the examples.

*Pseudocircles*: closed curves that behave like circles (any two are disjoint or cross twice). There are 17,552,169 arrangements of six pseudocircles in the plane (OEIS A288559).

## How to cite

Andre Shportko, *The number of arrangements of six circles in the plane*, 2026, with all drawings, certificates and programs: https://github.com/Antebe/A250001-six-circles

## Licence

* **Programs and their settings** (all `.py`, `.cpp`, `.h`, `.sh`, `.lean` files, and files like `Dockerfile` or `lakefile.toml`): [MIT](LICENSE-MIT).
* **Everything else** (the paper, the lists, the drawings, the proofs, the pictures and the texts): [CC BY 4.0](LICENSE-CC-BY-4.0).

In short: use, change and pass on all of it for any purpose, and name the author. The two files have the exact conditions.
