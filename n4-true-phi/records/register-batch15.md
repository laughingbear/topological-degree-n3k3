# Batch 15 cold review — outcome register (P398 kill, P400–P405; 2026-12-12, 10:00 PT, Opus 5.5)

This register wins over the P398–P405 records. Report: `claude/results/topdeg-batch15-coldreview-REPORT-2026-12-12.md` (= `math-lab/REPORT-batch15-referee-2026-12-12.md`, cce53a12…e153). Referee code and logs: `math-lab/referee-batch15-2026-12-12.zip` (a3da177d…08c4), unpacked in `math-lab/referee-batch15/`. Package reviewed: `batch15-review-2026-12-12-pkg.zip` (e2e3611a…a60d0).

## 0. Headline
- **Nothing refuted.** Every headline claim is confirmed, several in stronger form. 17 errors (E1–E17) are corrections of numbers, wording or process; none changes a result.
- **The game and the parity LP are dead for the exact bound; R1\* is untouched and the slack is large.** On K6 (k = 6), **Φ_true = 21 exactly** against k² = 36 and Φ_P = 37.

## 1. PROVED (safe to build on)
- **Game-2 and game-3 paths.** Real generic paths with exact game 2 (k = 7, 8) and exact game 3 (k = 9). The game was checked in all four orientations, and U0 = game on all 317 stored hits.
- **Φ_P exact, from both sides, without Proposition R.** The referee's own LP has an exact feasible η and an exact dual vector: 51, 66, 84 = k² + 2, k² + 2, k² + 3 on the single paths and on all 317 hits; 101, 101, 122, 122 on the four P401 paths; 37 on K6; 82 on K9 cert 0. So **Φ_P ≤ k² + 2 and game ≤ 2 are false** (with Proposition R, game ≥ Φ_P − k² = 3 at k = 9).
- **Flip method, logic.** For generic h, X(h) = U − 2·#flips. Non-generic h do not matter: the supremum over all h equals the maximum over generic h, and that maximum is attained by a real vertex map. If every pattern within m flips is unrealisable, then Φ_true ≤ U − 2(m + 1). Gordan's lemma is applied correctly.
- **2D-model conventions.** The pair formula matches the R⁴ count pair by pair (291 random (g, h); 1,676 map vertices where x_v from R⁴ equals X(h) from `planar_data`).
  - Positive control: on Theorem C maps, k = 3–9, X(h) = x_v = k², and the flip method certifies nothing below k².
  - A negative control (α without σ) breaks it, so the check has teeth.
- **Φ_true ≤ k² on every path checked.** The referee used own certificates, a second algorithm (a hitting-set tree) and a solver-free recheck. The paths: K6, the k = 7, 8, 9 paths, s911–s914 (s912 and s913 are new) and all 317 stored hits. Sharper exact upper bounds:

  | path | Φ_true ≤ | k² |
  |---|---|---|
  | K6 | 29 | 36 |
  | k = 7 | 41 | 49 |
  | k = 8 | 56 | 64 |
  | k = 9 (both paths) | 78 | 81 |
  | s911 | 95 | 100 |
  | s912 | 99 | 100 |
  | s913 | 120 | 121 |
- **Φ_true(K6) = 21 exactly**, via a new exact solver: a MILP lower bound with h rechecked in R⁴, cutting planes from Gordan certificates, and a solver-free DFS. Exact ranges on other paths:

  | path | Φ_true | k² |
  |---|---|---|
  | k = 7 | 29–41 | 49 |
  | k = 8 | 36–56 | 64 |
  | k = 9 game-3 | 42–78 | 81 |
  | K9 cert 0 | 46–78 | 81 |
  | s911 | 55–95 | 100 |
- **The reduction.** For odd V, x_v ≤ k² + 1 at one vertex implies deg ≤ D(V). The chain x_v ≤ Φ_true ≤ Φ_P ≤ k² + game is correct, and so is "Φ_true ≤ k² + 1 for every generic path ⇒ deg ≤ D(V) at odd V".
  - Fix: "|deg| by the mirror map" needs the hypothesis for the mirror map. The universal form supplies it.
  - The referee adds: via Corollary 28.10(c) and Lemma A, that weaker hypothesis also gives **the constant 1/8 at every V**.
- **Mutation no-go (as a statement about the tables), stronger than claimed.** Table-consistent abstract data reach game C + 1 for every **C ≤ 9** (mutating all port-free B2/B4 gives s911 1 → 10). So no proof from face types, shared facets and tables alone gives game ≤ C for any C ≤ 9.

## 2. Evidence only
- The game grows with k; game = O(k); every search statistic; "R1\* everywhere".
- The game-4 question was not checked; Fable's round-3 logs are partial.

## 3. Errors to fix (the records get correction headers)
- **E1:** 7 of the 277 k = 8 hits (#131–#137) have 4-decimal coordinates; their 3-decimal copies have game 0. All 277 stored paths have game 2.
- **E2:** min normalised |det| is down to 1.4·10⁻⁶, not "≈ 10⁻³".
- **E3–E5:** = P405 flags 1, 2, 4 (the "any fixed constant" overclaim; "one unit per end"; the d-formula).
- **E6:** P404c prereg "51 = |H|" is wrong (|H| = U = 53; 68 at k = 8).
- **E7:** P404 §4 search-table cells that disagree with the shipped data:
  - G8 prepend s3: shipped 10,000 evals, 193 / 1,627 / 16;
  - G9 prepend s1: shipped 5,000, 540 / 189;
  - G9r: no data shipped.
- **E8:** runs missing from the table: K6 prepend s2 (best 0), G7 prepend s3, G8 both s3.
- **E9:** `lpcert404.cmd` points at the overwritten `p404_certs.json`. The equivalent input is `p404_certs_k8.json` (66 on all 277).
- **E10:** `peel404_k7.log` has no command line. The referee reproduced its numbers.
- **E11:** "m ≤ 3 on every path" is impossible on K6 (2 mutable blocks). The no-go reaches C ≤ 9.
- **E12:** support sizes: root certificates 10–14 pairs; all certificates 7–18 at k ≤ 9 (up to 22 at k = 11).
- **E13:** the 7.46 M steps are P401 alone (k = 10, 11). P400 adds about 0.39 M.
- **E14:** the P404c/c′/d stamps cannot be verified. One (08:40) is later than the correction note, and the logs carry no times. The results are unaffected (deterministic, independently reproduced); only those prediction records are unverifiable.
- **E15:** P400's "k = 10 game ≥ 1: MET" rests on an unshipped line whose coordinates were lost. It should read "unverified".
- **E16:** the mirror-map wording (§1).
- **E17:** "R1\* holds on every known violating path" covered 7 paths when claimed. It now covers s912, s913 and the 317 hits. Batch-14 K9 certs 1–8 are not checked.
- **Process:**
  - P403 part (1) has its result written inside its own prereg entry, so that part was not preregistered (the same issue batch 14 flagged).
  - The "07:55 note" cited in records/2 is not in the prereg file.
  - P404(d) used 1–2 random seeds where the prereg said ≥ 3; the K9, K9r and S911 seeds never ran.

## 4. What this changes in the plan
- **The one- and two-flip certificates are not a guide to a proof.** They exclude only the top corner of pattern space; the realisable optimum on K6 sits 8 flips from ι. Their supports spread over the whole path, not over the isolated-B3 stack. So P404 §7 item 2 ("read a local lemma off the certificate supports") is not supported.
- **Better targets (referee §10):**
  1. Use the referee's exact Φ_true solver (`referee-batch15/…/code/lib15.py`, `Flip.exact_phi` + `verify_cuts_exact`). Run it on many paths: the game-1/2/3 paths, census states, and near-tight paths with large x_v. Then study where the flips sit in the *optimal* realisable patterns.
  2. Test **"Φ_true = k² ⇒ U = k²"**. It is true at k ≤ 3 (Theorems 29.5 and 29.7), and no counterexample turned up in a hill-climb at k = 3, 4. If it holds in general, R1\* splits into the U = k² case plus a strict deficit elsewhere.
- **Erratum to Addenda 30–31 (Bear's go).** It should:
  - say that game ≤ 0, ≤ 1 and ≤ 2 and Conjecture P are false;
  - give Φ_P exactly from both sides;
  - state the no-go for C ≤ 9;
  - first correct E1, E2 and E6–E8 in the P404 record.
