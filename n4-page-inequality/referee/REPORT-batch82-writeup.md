# Batch 82 write-up review: Addendum 47 (n4-page-inequality), 2026-12-20

Scope: `n4-page-inequality/` (README, code, data, logs incl. `logs/climbs.md` and `logs/climbs/*.jsonl`, notes, referee
reports 76–80, SHA256SUMS), the top-level banner (`other-files.diff`), and Addenda 45/46 for notation. Nothing under the reviewed
folders was changed. My scratch files are in `/home/claude/review82/work/`: `indep.py` (own exact library: Bareiss determinant,
cone linking number, P_k, τ±, coherence by the ray definition), `run1.py`, `run2.py`, `lib2.py` (DP with back-tracking, so the
optimal page system can be evaluated from scratch), and the outputs `n24_argmin_pages.json`, `coherent_argmin_pages.json`,
`P2_coherent_violation_n24.json`. All Python was run with `python3 -I -B`; no `__pycache__` was created.

## Verdict: CONFIRMED WITH FIXES

The PROVED statements match the batch 76–80 verdicts. The code reproduces its log byte for byte, every number in §7 and §8 matches,
and the checksums pass. The new n = 24 record is real: I checked it independently and it does give G(P₂) = −2.

**But one statement listed as open is false.** The coherent-page inequality of §9 (x ≤ ΣP_k + τ⁻ + 1 for page systems with m ≤ 1)
fails in two ways:
- For m = 1, the file already in the repo, `data/P2_violation_m1_n18.json`, violates it: 8 > 5 + 1 + 1. For m = 1 the inequality
  is exactly (P₂).
- For m = 0, the n = 24 polygon has a **fully coherent** page system with x = 4, ΣP = 1, τ⁻ = 1, τ⁺ = 1, m = 0. That violates
  the coherent-page inequality by 1 and (P₂) by 2.

I found the m = 0 system with the batch-80 DP, with the m-penalty set to 10⁴ so that only m = 0 systems can be optimal. I then
re-evaluated it with my own code (x = 4 under two perturbations; m = 0 by the ray definition) and with `evalsys`, and both agree.
This contradicts §9, the "exactly 1" sentence of §9, and the "two forms" count in the banner and in the opening paragraph. The other
fixes are about wording, attribution and bookkeeping.

## Checks done

1. **PROVED labels against the reports.**
   - These match their batch verdicts, including the hypotheses (V even, H′ convention, m, coherence):
     - Proposition 47.1 and Corollaries 47.2/47.2′: batch 76;
     - Proposition 47.12 with c₁ = 1: batch 77;
     - Theorem 47.13, conditional, with only γ = H′ needed: batch 78;
     - Lemma 47.3 and Theorems 47.4/47.5, one-way only: batch 79;
     - Propositions 47.7–47.11, Theorem 47.14 with "no gain", and the lune construction: batch 80.
   - The §3.3 remark, the bowtie remark and the "pure ¾" bound are correctly not claimed.
   - Corrections from the reports that were applied: the "23 > n" reason (now 24 > 19), 47 rather than 59 instances (not quoted),
     ¾ moved to "unproved", the H′ convention, and c₁ = 1.
   - Corrections from the reports that were missed: fixes 4, 5, 6 and 7 below.
2. **check_page.py.**
   - It reproduces `logs/check_page.log` byte for byte (`diff` is empty; 7 s).
   - Every number in the §7 and §8 tables matches the log.
   - `code/lib/` is identical to `referee/scripts80/{rq,pencil,evalsys}.py` apart from the `sys.path` line.
   - `data/P2_violation_m0_n18.json` is byte-identical to `referee/scripts80/P2_violation_coherent_n18.json`.
   - The m0 file and `allsign_violation_n18.json` contain the same polygon with different pages, as the table says.
3. **Independent checks, with my own `indep.py`.** My lk agrees in sign and value with the library on all 5 polygons tested.
   - The three stored page-system counterexamples are reproduced exactly:
     - m1_n18: x = 8, ΣP = 5, τ⁻ = 1, τ⁺ = 2, m = 1;
     - m0_n18: x = 8, ΣP = 6, τ⁻ = 1, τ⁺ = 1, m = 0;
     - allsign_n18: x = 8, ΣP = 5, τ⁻ = 1, τ⁺ = 0, m = 1.
   - **P2_violation_by2_n24.** The stored H has x = −4, and x = 4 after mirroring. I evaluated from scratch the optimal page system
     that the DP picks for each variant:
     - (P₂): ΣP = 1, τ⁻ = 0, m = 1, giving −2;
     - all sign changes: ΣP = 1, τ⁻ = τ⁺ = 0, m = 2, giving −1;
     - no transit term: ΣP = 0, m = 0, giving −4;
     - fully coherent (P₂): ΣP = 1, τ⁻ = 1, m = 0, giving −2.
   - So the upper-bound side of each G is confirmed independently. Exact minimality rests on `exact_G`, which batch 80 proved.
   - The stored H equals the H of the last record (it = 391, G = −2, x = 4) of `logs/climbs/xP24.jsonl`.
   - Two other table entries I checked exactly: min over pages of ΣP = 1 on climb_n18_x24_W (§3, "c′ > 1"); and
     min(ΣP + ½·#sign changes) = 19 < 24 (§8 row 4).
4. **climbs.md against the jsonl files.**
   - Values that match: xP24 G = −2 at iteration 391 (x = 4); xP30 G = 0 at 3546 (x = 4); xALL18 G = −1 at 71 (x = 4); omc18
     Ω_page = 12 (x = 16, ΣP = 0, τ = 18).
   - Errors: the xALL18 start column, the omc18 tie caveat, the definition of Ω_page, the drivers, and "one vertex" (fix 9).
   - The interim status is stated only in the last line (fix 9e).
   - Each jsonl ends with a line holding a single space, which is not valid JSONL (suggestion).
5. **Banner and opening paragraph.** Consistent with the body apart from the false coherent form (fix 10). No other overclaim:
   - "for V even";
   - "no new constant";
   - the conditional 7/52;
   - "no gain in κ".
6. **Files.**
   - `sha256sum -c` passes, and the list equals the file tree exactly (157 files).
   - All relative links in the README and climbs.md resolve, as does the banner link.
   - No absolute paths in code/, logs/, data/, notes/ or the README.
   - Absolute paths remain in referee/scripts*/, which §12 states. But two of those files are project drivers, not referee files
     (fix 9c).
7. **Batch-82 placeholders.** Present in the status line ("Write-up review: batch 82 (see §11)") and in the §11 row ("see the commit
   message"). The replacement text is in fix 12.

## REQUIRED fixes

**1. §9: the coherent-page inequality is false. Delete the bullet and add a §8 row.**
- Delete the §9 bullet:
  "- The coherent-page inequality x ≤ Σ_k P_k + τ⁻ + 1 for page systems with m ≤ 1: no violation found; it is **tight** (gap 0) on the
  fully coherent page system of [data/P2_violation_m0_n18.json](data/P2_violation_m0_n18.json)."
- Add a §8 row after the all-sign row:
  "| **Coherent-page form:** x ≤ Σ_k P_k + τ⁻ + 1 for page systems with m ≤ 1 | m = 1: [data/P2_violation_m1_n18.json](data/P2_violation_m1_n18.json) (8 > 5 + 1 + 1; for m = 1 this is (P₂)). m = 0: [data/P2_coherent_violation_n24.json](data/P2_coherent_violation_n24.json), the n = 24 polygon (mirrored, x = 4) with a fully coherent page system, ΣP = 1, τ⁻ = τ⁺ = 1, m = 0: violated by 1, and (P₂) by 2 (batch 82: exact DP restricted to m = 0, independent evaluation). Batch 80 had found it tight (gap 0) on [data/P2_violation_m0_n18.json](data/P2_violation_m0_n18.json). |"
- In the (P₂) row, after "violated by **2** (exact DP; [logs/climbs.md](logs/climbs.md))", add: "; the minimum is also attained by a
  fully coherent page system (m = 0), [data/P2_coherent_violation_n24.json](data/P2_coherent_violation_n24.json)".

**2. §9, last bullet.**
- Old: "- Both exact sign-word forms of (P) tested, (P₂) and the all-sign-changes form, are false by exactly 1; whether some O(1)
  correction suffices is unknown."
- New: "- The exact sign-word forms of (P) tested are false: (P₂) by 2 (n = 24, also at m = 0), the all-sign-changes and the
  coherent-page forms by 1 (best found so far). Whether some O(1) correction suffices is unknown."

**3. Add the n = 24 page system to data/ and to the check.**
- §12 says data/ holds "the counterexamples (H with the violating page points `pages_q`)". But `P2_violation_by2_n24.json` has
  no `pages_q`, and its H has x = −4.
- Add `work/P2_coherent_violation_n24.json` as `data/P2_coherent_violation_n24.json`. It contains the mirrored H with x = +4, the
  coherent `pages_q`, and a note.
- In `check_page.py` §1, evaluate it with `evalsys` and assert (x, ΣP, τ⁻, m) = (4, 1, 1, 0) and `crit_ok`.
- In §2, add `exact_G(H, x, 10**4, 'minus')` = −2 for this polygon. That is the m = 0 minimum: −1 relative to the coherent
  form, since the coherent form has +1 where (P₂) has +m.
- Then regenerate `logs/check_page.log`, and update the docstring ("The two counterexamples to (P2)").

**4. §5, V0 evidence is credited to the wrong batch.** Batch 78 ran 12 small instances. The figures come from Fable's session and
from batch 79.
- Old: "V0 chains existed on every instance tested
(several hundred, n = 6–30; batch 78)."
- New: "V0 chains existed on every instance tested (Fable's session: 234 instances with n = 6–12, the violators with n = 14, 18,
  24, and records to n = 21; batch 79 built chains on all 103 of its instances, up to n = 30)."

**5. Theorem 47.13 proof: this is an upper bound, and the letter c clashes.**
- Batch 78 proves only x₂ ≤ 2b + O(V), and only that bound is used. In Addendum 46's table, c is the *quadratic* coefficient, so
  "c = 0" and "c/(32c + 10)" mean different things in the same sentence.
- Old: "giving |x₂| ≤ 2b + O(V); the row C = 2, c = 0 of the table in §6 of
Addendum 46 gives 7/52 (the general formula κ = (1/4 + c/(32c + 10))/2 reproduces 23/168 and 7/52)."
- New: "giving x₂ ≤ 2b + O(V) (only this upper bound is needed; batch 78); the row C = 2, c = 0 of the table in §6 of Addendum 46
  gives 7/52 (for a row x₂ ≤ C·b + O(V), κ = (1/4 + c′/(32c′ + 10))/2 with c′ = (C − 1)/2; C = 3 gives 23/168 and C = 2 gives
  7/52)."

**6. Proposition 47.7: batch 80's precision fix was not applied.**
- Old: "for every closed cell path γ, where each"
- New: "for every closed curve γ crossing ∪_k S_k transversally in sub-face interiors (batch 80's precise form of "closed cell path"),
  where each"

**7. §8, certificates row: the data is credited to batch 78, which did not verify it.** Batch 78 had no safe/greedy files, and
batch 80 lists these rows as "not re-verified".
- Old: "0/240; odd counts in 12–16 of 30 at each n = 4–8; greedy rules complete on 29–48% of runs (batch 78)."
- New: "session data: 0/240; odd counts in 12–16 of 30 at each n = 4–8; greedy rules complete on 29–48% of runs. Batch 78
  confirmed independently that the counts take both parities at every n = 4–8, and found 43% greedy completion on its own
  n = 6–7 sample; the 0/240 and the quoted percentages were not re-verified (batches 78, 80)."

**8. Proposition 47.12 attribution.**
- The heading says "Fable dry run 15". Batch 77 calls the source "dry run 15d", and the brief credits the pentagon decomposition to
  one of the earlier attempts (Fable one-shot or the expert dry-run readers). §11 does not list 47.12 under anyone.
- Fix: name the author of dry run 15d in the heading, and add "Proposition 47.12 (dry run 15d)" to that author's §11 bullet.
  If it was not Fable, the heading should read "dry run 15d; batch 77".

**9. logs/climbs.md.**
- a. **xALL18 start.** Old: "| all sign changes, ΣP + τ⁻ + τ⁺ + m | 18 | allsign_violation_n18 |". The log's start line reads
  G = 0, x = 4, but allsign_violation_n18 has G = −1, x = 8. The start matches the batch-80 hcALL18 record (exact G = 0, x = 4).
  New: "| … | 18 | hcALL18 record (batch 80; exact G = 0, x = 4) |" (please confirm from the run command). The record at
  iteration 71 is a second all-sign counterexample (x = 4); say so, or store it.
- b. **Ω_page.** Old: "| `climbs/omc18.jsonl` | 18 | best_W_18 (batch 76) | 12 | 16 | 0 | 18 |" and "Ω_page is the overcharge of
  Corollary 47.2′ on a minimising page system; the record has Ω_page/τ = 0.667."
  New: "| … | 12 (11–12, tie-dependent; batch 80) | 16 | 0 | 18 (τ⁻) |" and "Ω_page is the window cost Ω of Theorem 47.4 in the
  page limit q_k → −h_k, on a minimising page system (driver `referee/scripts79/omclimb.py`, via the batch-79 `omega_rev`). This
  run finished before batch 80, which re-checked its record; Ω_page/n = 0.61–0.67."
- c. **Drivers.** Old: "(code: `referee/scripts80/` library, `exact_G`)". New: "(driver `referee/scripts80/hclimbX.py`, which
  imports the batch-80 library `pencil.exact_G`)". Also add a line to README §12: "`referee/scripts80/hclimbX.py` and
  `referee/scripts79/omclimb.py` are our climb drivers, not referee files (they are not in the reports' file lists); they keep
  their working paths." The alternative is to move them to `code/`.
- d. Old: "Each step perturbs one vertex". New: "Each step perturbs one or two vertices (Gaussian, σ = 2·10⁵)", as in hclimbX.py.
- e. **Interim status.** Move the last line to just under the title, as: "**Interim snapshot (2026-12-20 12:58 PT).** The three
  exact climbs run until ≈ 14:40 PT; values are best-so-far. Any later record is added below." In README §7, change
  "summarised in [logs/climbs.md](logs/climbs.md)" to "summarised in [logs/climbs.md](logs/climbs.md) (an interim snapshot;
  the runs end ≈ 14:40 PT)".

**10. Banner and "In one paragraph" (item 3).**
- Banner, old: "Two natural exact forms of it are false, with exact counterexamples:
> (P₂), by 1 at n = 18 and by 2 at n = 24, and the all-sign-changes form, by 1."
- Banner, new: "Three natural exact forms of it are false, with exact counterexamples: (P₂), by 1 at n = 18 and by 2 at n = 24
  (even on a fully coherent page system), and the all-sign-changes and coherent-page forms, by 1."
- README item 3, old: "Two natural exact forms of it, with the error term counted by sign changes of the edge-sign word
  ((P₂) and an "all sign changes" form), are false: (P₂) by 1 at n = 18 and by 2 at n = 24, the all-sign form by 1 (§8)."
- README item 3, new: "Three natural exact forms of it, with the error term counted by sign changes of the edge-sign word
  ((P₂), an "all sign changes" form and the coherent-page form), are false: (P₂) by 1 at n = 18 and by 2 at n = 24 (also on a fully
  coherent page system), the other two by 1 (§8)."

**11. §11 attribution.**
- Claude Opus bullet: add "the n = 24 exact-climb record".
- Referee bullet: change "The batch referees (76–80)" to "The batch referees (76–80, 82)" and add "the fully coherent n = 24
  violation (batch 82)".

**12. Batch-82 placeholders.**
- Status line, old: "Write-up review: batch 82 (see §11)." New: "Write-up review: batch 82 (CONFIRMED WITH FIXES, applied; see §11)."
- §11 row, old: "| Batch 82 (write-up review) | this README, code, logs | see the commit message |"
  New: "| Batch 82 (write-up review) | this README, code and data (check_page.py re-run byte for byte; n = 24 record checked
  independently), logs/climbs.md, banner | CONFIRMED WITH FIXES (12 fixes, applied; found the coherent-page counterexample) |"
- §12: add "| `referee/REPORT-batch82-writeup.md` | the write-up review |" and ship this report there.
- Then regenerate SHA256SUMS. It must list the new data file and the report.

## Optional suggestions

- Write `python3 -I -B check_page.py` in §12 and in the docstring. `-I` alone writes `code/lib/__pycache__`, which would leave
  untracked files.
- Remove the trailing single-space lines from the four jsonl files.
- Banner and item 3: "It holds on every polygon tested" is vacuous for an unspecified constant. Consider "No polygon tested refutes
  it (it needs c′ > 1)".
- §7: say that x is taken after mirroring so that x ≥ 0; several stored H have x < 0.
- §8, all-sign row: add the n = 24 polygon (exact G = −1) as a second counterexample.
- §11, batch-79 row "Proposition 47.10 (m ≤ 1)": batch 79's F4 is for fully coherent systems. Consider "(m = 0; general m in batch 80)".
- climbs.md: the "τ" column means τ⁻; label it so.
