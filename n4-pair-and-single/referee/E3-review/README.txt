E3-coldreview-referee-2026-12-03.zip -- referee code and logs for the cold review of Theorem E3 / E3' (2026-12-03, Fable 5.2, fresh chat)
Reviewed package: review-E3-2026-12-03.zip (sha256 42ddc9a594bb57d5624008d0b58b359017e52a1f6b112fc7ea8e4f8f1052c3f1).
Report: topdeg-E3-coldreview-REPORT-2026-12-03.md (verdict: CONFIRMED, no error; wording corrections W1-W4).
e3ref.py        own encoder, written from the conventions in refenc.py's header (facet definition of a slot); shares no code with the bundle
r1_tables.py    every table, Lemma F, both covers, period checks: own encoder + MiniSat 2.2   -> logs/r1_tables.log, r1_tables.json
r2_direct.py    every lemma directly on the full transfer instance, V = 9..31               -> logs/r2_direct_V*.log, *.jsonl
r3_audit.py     clause-level audit of the author's models; order-type identity               -> logs/r3_audit.log
r4_cpsat.py     CP-SAT cross-check, V = 9..13; real-configuration control                    -> logs/r4_cpsat.log, r4_cpsat.jsonl
r5_text.py      record text (section 7 table, tallies) against the machine files             -> logs/r5_text.log
r6_controls.py  negative controls; relation-free F and U; chi -> -chi; orderings on real maps -> logs/r6_controls.log
logs/rerun_*    re-runs of the author's prove_branch.py, check_branch.py, search_cover.py (seeds 0-5)
Commands: see the "Reproduce" section of the report.  Needs python-sat, z3-solver (author's check only), ortools (r4 only).
