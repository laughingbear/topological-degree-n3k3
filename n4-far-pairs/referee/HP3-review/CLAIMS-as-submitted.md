# CLAIMS for cold review — cross-lemma structure (hand-proof attempt) and the third unit for two far pairs
# (2026-12-03 11:45–12:25 PT, Opus 5.5; nothing here is reviewed)

Records (in the project; read them): `claude/results/topdeg-cross-lemma-handproof-2026-12-03.md` (part A),
`claude/results/topdeg-third-unit-V13-2026-12-03.md` (part B). Background you need: `claude/results/topdeg-theoremL-CLAIMS-for-review-2026-12-03.md`
§0 (all definitions: sign functions, (R), GP, twists, fans with side +1, slots, ordering sums, pair-block orderings) and
`claude/results/topdeg-twopairs-C5-fable-2026-12-03.md` (Theorems C1, C5). Every claim below is a solver answer (CaDiCaL 1.5.3 via PySAT,
encoder `code/rad.py`); there are NO proof files for any of them. "Patterns" = sign functions with no (R) and no GP.

## Part A — the cross lemma of Theorem L (eight-point windows)
Setting: V = 21, (y,x,z,w) = (0,1,9,10), A = {18,19,20,0,1,2,3,4}, B = {6,...,13}; (R) on all 5-subsets and GP on all 6-subsets of A ∪ B.
Terms: for u ∈ {y,x} the slots j with j, j+1 ∈ B; for u ∈ {z,w} those with j, j+1 ∈ A (7 per fan); four states per fan
(∅, partner, other pair, both). CROSS = sum of the 112 terms. "u:j" = slot (j, j+1) of the fan of u.
- A1. Max CROSS: (R)+GP 40, patterns 44 (already reviewed as L1). Any one fan 11, any two fans 22, any three fans 33, all equal to
  the pattern maxima; the 12 slot groups touching the other pair alone: 12 (=); the other 16 groups alone: 32 (=).
  [logs/cross_struct1.json, cross_struct2.json; code A, cells 26–27]
- A2. Deletion-minimal slot-group sets: loss ≥ 1 needs 11 groups, loss 4 needs 20 (3 random orders each). [logs/cross_lossy_sets.json; cell 28]
- A3. **Per-ordering form.** In a pair-block ordering the four fans have the states (∅, partner, other pair, partner + other pair) in the
  order the vertices are listed, and CROSS = ½ Σ over the 8 orderings of the per-ordering sums (28 terms each). **In each of the 8 orderings
  the per-ordering sum is ≤ 10 with (R)+GP; patterns reach 12.** [logs/cross_perordering.json; cell 29]
- A4. In the ordering (y,x,z,w): every one, two fans at pattern maximum; three fans (y,z,w): 9 vs pattern 10, the others equal.
  [logs/cross_oneorder_struct.json; cell 30]
- A5. **One relation.** The five terms y:8, y:10 (state ∅) and w:19, w:20, w:0 (state {y,x,z}) live on the eight points
  {19,20,0,1,8,9,10,11}; their sum is ≤ 4 for patterns and ≤ 3 with (R)+GP on these eight points; a deletion-minimal core (6 orders)
  is ONE three-term GP relation: six-set {0,1,9,10,11,20} with pair (0,10); no (R). [logs/cross_8pt_core.json; code B]
- A6. 36 distinct deletion-minimal one-unit slot sets in that ordering (36 random orders); the smallest has three groups y:9, z:0, z:20
  (patterns 2, (R)+GP 1). [logs/cross_oneorder_decomp.json; cell 31]
- A7. **Negative findings (why no hand proof):** (i) relation-level deletion-minimal cores of "per-ordering sum ≥ 11" have 96, 103, 103
  relations (20–23 (R), 76–80 GP) [logs/cross_oneorder_core.json; code C]; (ii) for every pair of disjoint small lossy sets, max(set 1) +
  max(set 2) + max(rest) ≥ 14 [cross_oneorder_decomp.json]; (iii) at the pattern level neither "sum = 12" nor "sum ≥ 11" forces any of the
  36 small sets to its pattern maximum, and patterns with sum 12 exist with all 36 below their maxima [logs/cross_forced_sets.json; cells 34–35].
  Author's conclusion: the cross lemma stays computer-assisted; a hand proof needs a new idea.

## Part B — the third unit for two far adjacent pairs (true maximum f − 3; Theorem C5 proves f − 2)
V = 13, U = (0,1,5,6) and (0,1,6,7) (law 14); also V = 15 (0,1,6,7), (0,1,7,8) (law 18), V = 17 (0,1,8,9), V = 11 (0,1,5,6).
Demand in B1, B2, B4–B6: (R) on every 5-set (unless stated), all 8 pair-block orderings ≥ K (fxdecide.py "blocks" or code D/F).
- B1. Controls: with all GP, K = 11 SAT, K = 12 UNSAT, both V = 13 shapes. [logs/v13_third_ablation.json; code D, cell 36]
- B2. Dropping all GP relations through ONE free vertex v makes K = 12 SAT for every free v except v = 3 for (0,1,5,6), and v = 3, 4 for
  (0,1,6,7). [same log]
- B3. Extremal chirotopes (all GP + (R), one ordering ≥ 11, 40 random models per shape; all have S = 11 and N := Σ over the four fans and four
  states of all slots = 44, against Theorem C1's pattern maximum 52). Split of the 8 missing units into cross slots (z−1, z, w for P's fans;
  y−1, y, x for Q's), end-triple slots and the other ("middle") plain slots: (8,0,0) 26 models, (4,4,0) 36, (2,6,0) 14, (6,2,0) 3, (6,0,2) 1.
  [logs/v13_third_extremal.json; code E — please check the slot classification and the budget 26 per pair against Theorem C1's proof]
- B4. GP restricted to six-sets with ≥ 3 points of U, or containing a whole pair: third unit present (V = 13 K = 12 UNSAT; V = 15 K = 16 UNSAT);
  six-sets containing all of U: absent (SAT). [logs/third_unit_families.json; cell 38]
- B5. Deletion-minimal six-set families inside "≥ 3 points of U": 44 six-sets (V = 13 (0,1,6,7)), 64 (V = 15 (0,1,7,8)), on all points.
  [logs/third_unit_minfam.json; code F]
- B6. (R) + only the GP relations whose pair s is P or Q: f − 1 still reachable at V = 11, 13, 15, 17 (no unit beyond (R)).
  [logs/third_unit_contractions.json; cell 40 — NOTE: the loop tests K = law−1 first and stops at the first UNSAT, so "SAT down to law−4"
  only means law − 1 is SAT; check that this is what the claim needs]
- B7. Relation-level cores inside "≥ 3 points of U": 80 relations ((0,1,6,7)), 115–118 ((0,1,5,6)); pairs s of every kind.
  [logs/third_unit_relcore.json; cell 41]

## Part C — side data in the same period (solver answers)
- C1. Rule E (one adjacent pair + one single vertex, h = 3, odd V): deficit 2 iff both free arcs are even and ≥ 4, else 1. New rows:
  V = 17 (data/ps17_job020.jsonl), V = 19 (ps19_job020.jsonl), V = 21 (ps21_simular.jsonl; machine: Simular box, code em2_simular.py).
  Claimed total 39 cases V = 11–21, 0 failures (V = 11, 13 rows: em11/em13 tables in `claude/results/topdeg-additivity-data-2026-12-03.md`;
  V = 15 rows: logs/p2.log, this session's first run).
- C2. PC job 020 ablation rows (data/job020_SUMMARY.txt, code genfam_job020.py): as listed; claims about them are in
  `claude/results/topdeg-fable-checks-2026-12-03.md` (11:05 and 11:25 sections).

## Author's doubts (attack first)
1. A3: is "CROSS = ½ Σ_orderings" right, i.e. does each (fan, state) term occur in exactly two of the 8 orderings?
2. A5: the five terms are in two DIFFERENT states (y untwisted, w twisted by {y,x,z}); check that this combination occurs in one ordering
   (y,x,z,w) and that the eight-point restriction contains all brackets the five slots use.
3. B3: the end-triple and cross classification uses Theorem C1's slot lists at d = 4 (U = (0,1,5,6)); is C1 valid there (C1 needs d, d′ ≥ 4)?
4. B6: the stopping rule of the loop (see note). B2: "drop GP through v" keeps (R) through v.
5. Everything is single-solver; nothing has a certificate.
