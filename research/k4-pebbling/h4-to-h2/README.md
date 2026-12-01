# Reproduction

Use Lean 4.33.1 and the built google-deepmind/formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From this directory run `bash check.sh /path/to/formal-conjectures`. The calculation uses kernel reduction. Depending on hardware, allow approximately 20–35 minutes.

The original conjecture is stated in the verbatim imported project statement. None of the derived theorems use its placeholder proof. FinalH4Audit.lean audits the exact H4 implication, the H3-to-H2 bridge, and the k=7 finite anchor. ModularConclusion.lean audits the exact final H4 theorem. The prior-identity subdirectory separately verifies with `rfl` that the H2 predicate reproduced in the bridge is the actual H2 of PR #166292. The two proposed reductions reuse an identical namespace and must be imported separately.

`PeerReduction.lean` is the original @whiteblueman snapshot at commit `4b5f2a8ac54ce5d73a2140bd5596053fc47dbece`, blob `f44655cd3e643eccf091ba94456651f1799eb6f4`. `cone.py` and `build_cert.py` reproduce the search and generate the H4T*.lean files. `python cone.py` followed by `python build_cert.py` regenerates the tables from scratch. The Lean kernel checks all tables supplied in the archive, so running the search is optional. Whiteblueman previously reported the k=7 base. SevenBase.lean independently reconstructs it with a collision-free index for totals up to 62.

The unresolved H3 is the uniform upper bound at total 7k+1 for every odd k≥9. See handoff.md for the precise dependency and a worked account.
