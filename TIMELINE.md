# How the proof grew

All dates from 23 November on are the dates of commits. For this file the numbers of every state were computed again from the lists stored in that commit, not copied from the messages: 110 states, and
in the 109 messages that name bounds, both bounds agree. The complete list, one line for each state, is [`proofs/timeline.csv`](proofs/timeline.csv). [`proofs/index.csv`](proofs/index.csv) has the day for each of
the 8,761 exclusions, and [`drawings/found_later.csv`](drawings/found_later.csv) for the 158 drawings that came after 23 November.

![Arrangements still undecided: 667 on 23 November 2026, 298 on 13 December, 35 on 25 December, 0 on 26 December](proofs/timeline.svg)

## In short

| when | what happened |
|---|---|
| June 2025 | OEIS A288559: 17,552,169 arrangements of six *pseudo*circles (A. Shportko, J. Wild). OEIS A250001: at most 17,419,623 arrangements of six circles |
| October 2026 | the list of 609,423 arrangements on the sphere, random search for drawings, inherited cases and first motion rules; 8 October: 1,525 angle certificates; 12 to 15 October: 111 lorentz certificates (\*) |
| 11 to 20 November | 21 hyp certificates (11 November), 66 qlp certificates (17 to 20 November) (\*) |
| 23 November | first commit: 600,504 drawings, 8,252 exclusions, 667 arrangements undecided |
| 26 November to 13 December | 158 more drawings, the last ones on 13 December: from then on nothing more was found to be drawable |
| 26 November to 24 December | 173 prod certificates (products of inequalities), the largest part of the computing time and of the data |
| 24 and 25 December | two new kinds of proofs: 18 collapse and 65 tangent certificates |
| 26 December, 20:21 | the last of the 35 keyflow certificates: 0 undecided, both bounds are 17,299,657 |
| 26 December, 21:25 to 23:09 | first complete check, from a fresh clone ([log](check/logs/2026-12-26-first-programs.txt)); 23:49 first version of the paper |
| 28 December | an arrangement with two drawings that no motion connects: by motions there are more than 17,299,657 |
| 28 and 29 December | second check with separately written programs ([log](check/logs/2026-12-29-second-programs.txt)), Lean proof for 7,842 exclusions, comparison with the data of Felsner and Scheucher, repaired paper |
| 31 December | this repository; both complete checks once more, from a fresh clone of it (logs in [`check/logs/`](check/logs/)) |

(\*) These dates are from the notes of the project, not from commits.

## Day by day

The columns show the state at the end of the day. "Undecided" means: neither a drawing nor a proof that there is none.

| day | new | drawn | excluded | undecided | a(6) at least | a(6) at most |
|---|---|---:|---:|---:|---:|---:|
| 2026-11-23 | first commit: what was found since October | 600,504 | 8,252 | 667 | 17,294,867 | 17,314,183 |
| 2026-11-26 | 103 drawings, 56 prod, 48 by motion rules | 600,607 | 8,356 | 460 | 17,297,983 | 17,311,125 |
| 2026-11-27 | 7 drawings, 2 prod, 6 by motion rules | 600,614 | 8,364 | 445 | 17,298,189 | 17,310,889 |
| 2026-11-28 | 4 prod, 15 by motion rules | 600,614 | 8,383 | 426 | 17,298,189 | 17,310,323 |
| 2026-11-29 | 3 prod, 39 by motion rules | 600,614 | 8,425 | 384 | 17,298,189 | 17,309,075 |
| 2026-12-01 | 3 prod, 9 by motion rules | 600,614 | 8,437 | 372 | 17,298,189 | 17,308,748 |
| 2026-12-02 | 1 prod, 2 by motion rules | 600,614 | 8,440 | 369 | 17,298,189 | 17,308,664 |
| 2026-12-04 | 3 prod, 2 by motion rules | 600,614 | 8,445 | 364 | 17,298,189 | 17,308,516 |
| 2026-12-05 | 2 prod, 8 by motion rules | 600,614 | 8,455 | 354 | 17,298,189 | 17,308,216 |
| 2026-12-06 | 1 prod, 1 by motion rules | 600,614 | 8,457 | 352 | 17,298,189 | 17,308,156 |
| 2026-12-13 | 48 drawings, 3 prod, 3 by motion rules | 600,662 | 8,463 | 298 | 17,299,657 | 17,307,984 |
| 2026-12-14 | 39 prod, 10 by motion rules | 600,662 | 8,512 | 249 | 17,299,657 | 17,306,579 |
| 2026-12-15 | 11 prod, 5 by motion rules | 600,662 | 8,528 | 233 | 17,299,657 | 17,306,129 |
| 2026-12-16 | 4 prod, 2 by motion rules | 600,662 | 8,534 | 227 | 17,299,657 | 17,305,968 |
| 2026-12-17 | 2 prod, 5 by motion rules | 600,662 | 8,541 | 220 | 17,299,657 | 17,305,764 |
| 2026-12-19 | 1 prod, 2 by motion rules | 600,662 | 8,544 | 217 | 17,299,657 | 17,305,674 |
| 2026-12-20 | 2 prod, 7 by motion rules | 600,662 | 8,553 | 208 | 17,299,657 | 17,305,406 |
| 2026-12-21 | 2 prod, 3 by motion rules | 600,662 | 8,558 | 203 | 17,299,657 | 17,305,268 |
| 2026-12-22 | 9 prod, 15 by motion rules | 600,662 | 8,582 | 179 | 17,299,657 | 17,304,587 |
| 2026-12-23 | 21 prod, 23 by motion rules | 600,662 | 8,626 | 135 | 17,299,657 | 17,303,351 |
| 2026-12-24 | 4 prod, 16 collapse, 4 by motion rules | 600,662 | 8,650 | 111 | 17,299,657 | 17,302,687 |
| 2026-12-25 | 2 collapse, 65 tangent, 9 by motion rules | 600,662 | 8,726 | 35 | 17,299,657 | 17,300,696 |
| 2026-12-26 | 35 keyflow | 600,662 | 8,761 | 0 | 17,299,657 | 17,299,657 |

Times are those of the computers that were used: UTC until 8 December, Pacific time (UTC-8) from 13 December.

## Computing

The total computing time was not recorded. What the notes and logs say:

* Until 8 December the search ran on a computer with 8 cores and 16 GB, from 13 December on one with 12 cores and 16 GB, day and night until 26 December.
* 225 log files of the second computer still exist. They record 1,496 single jobs (boxes of the certificates of the class prod and its relatives); their run times add up to about 1,000 hours. The jobs ran side by side,
  sometimes more of them than there are cores. All other work, for instance the search for drawings, comes on top of that.
* Checking is much faster than finding: about two hours for the first set of programs and one hour for the second, on 12 cores.

## How the history of this repository was made

The work was done in another, private repository with many thousands of files of the search. This one was put together on 31 December 2026. Its commits up to 29 December are the commits of the working repository, reduced to the
files that are kept here and moved to the present folders. Author, date and time are the original ones, and each message names the original commit. Messages were shortened where they spoke of files that are not here.
The commits of 31 December contain what is new: the present form of the tables of drawings, the index of the proofs, the paths in the programs, and the texts.

Two groups of files are younger than the results they belong to. The lorentz and angle certificates of October had stayed on the first computer; they were made again with the same programs on 26 December
(column `file_from` in `proofs/index.csv`). The tables `drawings/drawings_<n>.txt` were computed on 31 December from the drawings in `drawings/as-found/`, which have their original dates.
