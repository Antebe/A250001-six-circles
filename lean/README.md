# What is proved in Lean

[Lean](https://lean-lang.org) is a proof assistant: a small kernel checks every step. Three parts of the proof have been done in Lean 4 with Mathlib. The complete proof is not: the lemmas about motions and certificates, and the list of the arrangements, are
outside.

| part | theorem | what Lean establishes | what stays outside |
|---|---|---|---|
| the count | `CircleCount.a6_value` in [`Main.lean`](CircleCount/Main.lean) | if exactly the 600,662 arrangements with a drawing can be drawn, the number of arrangements of six circles is 17,299,657; the same formula gives 1, 3, 14, 173, 16951 for up to five circles | that the two lists (drawn, excluded) are right; the counting formula itself is a definition here |
| angles | `CircleCount.AngleCert.not_drawable_entries` | for 7,842 tables of regions: no six circles have this table | that the table belongs to the arrangement (three programs agree, see [`ANGLES.md`](ANGLES.md)) |
| products | soundness theorems in [`ProdCert/`](CircleCount/ProdCert), one module for each certificate | the identities of 166 of the 173 certificates of the class `prod` | that the list of cases is complete and the terms are positive at a drawing, see [`CERTS.md`](CERTS.md) |

[`Statement.lean`](CircleCount/Statement.lean) says in Lean what a(6) means. It contains definitions and the claim, not a proof. [`FiveCircles.lean`](CircleCount/FiveCircles.lean) proves that the four arrangements of five circles have no drawing.

## Repeat it

Needs [elan](https://github.com/leanprover/elan); Lean 4.34.1 and Mathlib v4.34.1 are then downloaded.

    cd lean
    lake exe cache get                                            # Mathlib, about 5 GB
    lake build                                                    # the count, the soundness theorems, five circles
    lake build CircleCount.AngleCert.All                          # the 7,842 exclusions by angles
    lake env lean tools/axioms.lean                               # which axioms the theorems use
    python3 tools/check_data.py                                   # is the data in the Lean files the data of this repository?

The theorems about the count use `native_decide` (two evaluations by compiled code); the exclusions by angles are evaluated by the kernel. There is no `sorry`.
