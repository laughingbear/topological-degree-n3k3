# Batch 81 write-up review: Addendum 46 (n4-balanced-tilt), 2026-12-20

Scope: `n4-balanced-tilt/` (README, code, logs, referee, SHA256SUMS), the top-level banner and the four update notes
(`other-files.diff`). Sources: Fable round 11 (`P585-reply.md`, brief), `REPORT-batch73.md`, `REPORT-batch74.md`, Addenda 44 and 45.
Nothing in the repository was changed. My scratch files are in `/home/claude/review81/` (`fixedV.py`, `nums.py`, `run/`).
Note: running the scripts creates `code/lib/__pycache__/` (`python3 -I` does not imply `-B`). I deleted the copies my runs made;
the folder is as I found it.

## Verdict: CONFIRMED WITH FIXES

The mathematics is correct. I re-derived every step and constant by hand. All numbers agree with exact or 40-digit arithmetic, and
all three scripts reproduce their logs byte for byte. The fixes below are about precision and accuracy: one corollary is stated too
narrowly for the way it is used, the fixed-V sentence is ambiguous, two status/attribution claims go beyond what the reports support,
and the batch-81 row needs filling in. None of them changes a result.

## 1. Mathematics (checked by hand)

- **Lemma 46.1.** The cycle identity K = K̃₊ + K̃₋ − Λ̃ gives lk(H,K) = lk(H,K̃₊) + lk(H,K̃₋) − lk(H,Λ̃). With lk(H,Λ̃) = −E_Σ this
  is the stated "+E_Σ" form. It agrees with batch 73's test (lk − lk₊ − lk₋ = +E). For |E_Σ| ≤ mr: Σ s_z = 0 makes E independent of
  the additive constant in ω, osc ω ≤ r, and there are m opposite-sign pairs. Correct. The crossing counts (g_i ∪ κ′_i closed ⇒ parity;
  o^± ≤ r because there are r arcs of each kind) are correct. **Gap in the statement:** the orientation of Σ used for ω_Λ is never
  given, so the sign claim "+E_Σ, Fable has −E_Σ" has no fixed meaning (fix 3).
- **Theorem 46.2.**
  - Steps 1–3: the rays telescope, Q_j⁺ is an embedded disc (the rays can meet only at q_j ∉ ρ_j, and h_j meets G_j, G_{j+1} only at
    its endpoints), and lk(H,K̃₊) = ΣQ_j⁺·K̃₊ because H∩B₋ closes up and bounds in closed B₋. Correct.
  - Step 4: alternation. Correct.
  - Step 5: ½(β⁺+o⁻) + ½(β⁻+o⁺) = ½β + ½(o⁺+o⁻), and ½(o⁺+o⁻) ≤ min(½β, r). Correct.
  - Step 6: |lk| ≤ |E| + ½Σβ + 2m·r ≤ ½Σβ + 3mr. Correct.
  - Small slip: step 2 says "the sector between ρ_j and h_j ∩ B₊" for every crossing edge. For an edge entering B₊ at v_{j+1}, the
    ray is ρ_{j+1} (fix 4).
- **Corollary 46.3.** Correct: r = m because Σ = −Σ, β_j(K) ≤ β_j + t, and the tilt count holds. **But the first inequality is stated
  only for Σ a tilt of some S_{j*}.** Theorem 46.5 applies it to the half that does not contain f_{j*}, and P_{j*} is not one of that
  half's S_j. The proof works for any generic Σ, so the statement should say so (fix 1). g1.py in fact tests it in that general form.
- **Lemma 46.4.** Correct. The touching edges are f_{j*}, f_{j*±2} (own half; f_{j*} ⊂ P_{j*}) and f_{j*±1} (other half), and each
  arc < π crosses a small tilt at most once. The bound "strict crossings ≤ μ_j for the other parity" is in the *proof* of Lemma 45.3(b),
  not its statement (fix 6).
- **Theorem 46.5, V even.** ½Σ(μ+3) + 2·¾(μ_min+3)² = ½Σμ + 1.5V + 1.5μ_min² + 9μ_min + 13.5. Adding ½Σμ + V/2 gives the first
  bound. With μ_j ≤ B_j, μ_min ≤ 2b/V and μ_min ≤ (V−4)/2 (A_j + B_j = V − 4): 9μ_min + 13.5 ≤ 4.5V − 4.5, so 2V + 4.5V = 6.5V. Correct.
- **Theorem 46.5, V odd.** t = 5, 2m ≤ 2μ_min + 5, so 3m² ≤ 3(μ_min+2.5)². (S3) and 45.3(c) give
  ½(Σμ + 2.5V + 3(μ+2.5)²) + ½(Σμ + V) = Σμ + 1.75V + 1.5μ² + 7.5μ + 9.375. Then 7.5μ_min + 9.375 ≤ 3.75V − 5.625, which gives 5.5V.
  Correct. The last step (Σμ ≤ 2b, 1.5μ_min² ≤ 6b²/V²) is left implicit; see suggestion S3.
- **Theorem 46.6.**
  - L1: 8x ≤ ½V² − 1.5V + 1.75V² − 3.5b + b + 35V gives x ≤ 9V²/32 − 5b/16 + (33.5/8)V, and 33.5/8 = 67/16. Correct.
  - L2: correct.
  - Crossing: 3β² + (13/16)β − 1/32 = 0, i.e. 96β² + 26β − 1 = 0, so β* = (−26 + 2√265)/192 = (√265 − 13)/96 ≈ 0.0341544.
  - Value: 9/32 − 5β*/16 = (497 − 5√265)/1536 ≈ 0.2705768. Checked to 40 digits: L1 = L2 there, and the residual of the quadratic is 0.
  - 3.25 < 4.1875. The V-odd linear term 2.75V is right.
- **Corollary 46.7.** κ₄₆ = 0.13528837793603563… Theorem 41.1 is used as in Corollary 45.8. Correct.
- Values quoted from earlier work: 23/168 = 0.1369048, 139/1024 = 0.1357422, and the batch-73 crossing at b = 1/32 (192β² + 26β − 1 = 0,
  value 139/512). All checked.

## 2. Fixed-V claim

Exact integer check (`fixedV.py`, V = 1..3000). 5√265·V² = √(6625V⁴) is irrational. With N = 497V² − isqrt(6625V⁴),
⌊κ₄₆V²⌋ = ⌊(N−1)/3072⌋ exactly.

Result: below ⌊23V²/168⌋ exactly for V ∈ {9, 13, 16, 18, 19} ∪ [21, 3000], equal for every other V ≤ 3000, and never above. The claim
is true. However, "and equal to it otherwise" reads as if equality held beyond 3000, and it does not. In fact (23/168 − κ₄₆)V² ≥ 1.0102
for V ≥ 25, so the strict inequality holds for every V ≥ 21 (fix 2).

## 3. Scripts

- `python3 -I cert46.py`: byte-identical to `logs/cert46.log`. 2385 intervals; 432923/1600000 − x* = 1.1913·10⁻⁷; active U = 9/32 − 5b/16.
- `python3 -I lptab.py`: byte-identical to `logs/lptab.log`. The table values match.
- `python3 -I g1.py 1 1 2` and `1 0 2`: both byte-identical to their logs. They take about 3 s each, not minutes.
- Totals over the two g1 logs:
  - 182 polygons, 0 degenerate;
  - max tilt_excess = 0 (attained), max S_excess = −4.5, max x2_excess_final = −36.5 (rec7, screw7_3_2);
  - 29 stored optima (c69best/c70best/thmE from A45's `referee/scripts69`, `scripts70`), 60 random with V = 6..20, records up to
    V = 31, screwE up to V = 30. These match §8.
- Certificate logic: weak duality with y ≥ 0 and yA = e_x is checked exactly, and c₂ ≥ 0 is asserted. b = 1/6, where
  q = min(b, 6b²) changes branch, is a grid point, so q is convex on each interval and the endpoint argument is valid. The README's
  wording "so it is convex in b" omits this (fix 5). q is not convex across 1/6.
- `referee/scripts74/cert46.py` and `lptab.py` are our scripts with an absolute path. `scripts74/cert46.log` = `logs/cert46.log`.
  So batch 74's certificate check is a re-run of our code, not independent code.

## 4. Status, attribution, corrections, literature

- **Status line overclaims for batch 74.** "cold-reviewed in two batches, each with the referee's own exact code" (and "Batch 74 (cold,
  own code)" in §11, and "with the referees' own code" in the banner).
  - Batch 74's own code (t5, tE, tY, climb5, cert15) tests only round 12.
  - For Lemma 46.4, Theorem 46.5 and 46.6 it checked the proofs by hand, cited our g1 logs ("g1 logs: tilt excess ≤ 0 everywhere"),
    and re-ran our cert46.py.
  - The README's own line 13 says this correctly. The status line, the §11 table and the banner should match it (fix 7).
- **Attribution of the balancing idea.** Batch 73 §6.2 proposed balancing the parities and computed the resulting κ ≈ 0.13529. The
  §11 list credits "the suggestion to balance the parities", but the header bullet says the constant (497 − 5√265)/3072 is "ours". The
  header should also credit the suggestion (fix 8). The mechanism of Lemma 46.4 (one global tilt) is ours; batch 73 proposed
  s_o² + s_e² ≤ M²/2.
- **§4 parenthetical** "bounded min_odd μ² + min_even μ² by (Σμ)²" is dimensionally wrong. Batch 73 used min ≤ 2s/V, i.e.
  ≤ (4/V²)(s_o² + s_e²) ≤ 4(Σμ)²/V² (fix 9).
- **§7, Ξ:** batch 74 found **min over spoke choices s** of Ξ_short(s) = 0, not Ξ = 0 (fix 10).
- **§8 `code/lib/`** is attributed to "the batch-73 referee". The files are the batch 67, 69, 70, 71 and 73 referees' code (see their
  docstrings), as collected in batch 73's work folder. polys.py differs from `referee/scripts73/polys.py` (relative paths) (fix 11).
- **§11 batch-81 row** says "see the commit message". A45 records the write-up verdict in the README and ships the report in
  `referee/`. Do the same (fix 12).
- **Corrections (§9)** match batch 73 §1–2 and batch 74 §1. Correct.
- **Literature (§10)** is accurate about what was checked: only P586, for A45, and no separate check of the shadow-term form.
  - The coordinator's notes say publication was to wait for "your searches". If a literature search for this addendum was run or is
    pending, §10 must be updated before publishing. I could not see any such report here. **Coordinator to confirm.**
- **The user's 2026-12-20 correction** (Lemma Q oscillation n, not n/2) does not affect A46.
  - A46 never uses Lemma Q's S₀-disc.
  - §7's batch-74 row uses short g arcs, for which range ≤ ⌊n/2⌋ is right.
  - Keep the words "with short arcs".

## 5. Checksums, paths, links

- `sha256sum -c SHA256SUMS`: OK in n4-balanced-tilt and in all four edited folders.
- The n4-balanced-tilt file list equals the SHA256SUMS list (75 files).
- All README links resolve.
- `code/` and `logs/` contain no absolute paths.
- Referee scripts keep `/home/claude/...` paths, as stated. However:
  - unlike A45, the README gives no path map;
  - `scripts74/{t5,tE,tY,climb5}.py` read `/home/claude/w46/g3best_*.json` and `review74/work/c5best_*.json`, which are not in the
    repository.

  See suggestion S1.
- `g1.py` depends on the sibling folder `../n4-skip-planes-23-168/referee/scripts69,70`. This is not stated (S2).

## 6. Banner and update notes

- They are consistent with the addendum, apart from two points:
  - "the vertex plane with the fewest crossings" is inaccurate: j* minimises μ_j = min(A_j, B_j), not the number of crossings
    (fix 13);
  - "with the referees' own code" (fix 7).
- The A45, A44, A41 and A38 notes are correct.
- A41's README line 59 still has only the 9/64 update (pre-existing; see S5).

## Required fixes

1. **Corollary 46.3, statement** (README line 93–96). Replace
   "Let H and S_j be as above, with t the largest number of edges of H with an endpoint on one S_j, and let Σ be a small tilt of
   S_{j*} for some j*. Then

       |x(H)| ≤ ½·Σ_j (β_j + t) + 3m²,  2m = #(H ∩ Σ) ≤ β_{j*} + t."

   with
   "Let H and S_j be as above, with t the largest number of edges of H with an endpoint on one S_j, and let Σ be a generic great
   sphere, 2m = #(H ∩ Σ). Then

       |x(H)| ≤ ½·Σ_j (β_j + t) + 3m².

   If Σ is a small tilt of S_{j*}, then 2m ≤ β_{j*} + t."

   In the proof, replace "Take K a small perturbation of −H, much smaller than the tilt." with
   "Take K a small perturbation of −H, small enough that K meets Σ in the antipodes of H ∩ Σ (when Σ is a tilt, much smaller than
   the tilt)."
2. **§6 fixed-V sentence** (line 153). Replace
   "is below ⌊23V²/168⌋ for V = 9, 13, 16, 18, 19 and every V from 21 to 3000 (checked), and equal to it otherwise."
   with
   "is below ⌊23V²/168⌋ for V = 9, 13, 16, 18, 19 and every V ≥ 21, and equal to it for the other V ≤ 20 (checked exactly up to
   V = 3000; for V ≥ 25, (23/168 − κ₄₆)V² > 1)."
3. **Lemma 46.1, orientation** (line 51 or 57). After "ω_Λ its winding function on Σ", add
   ", with Σ oriented as the boundary of B₊" (or batch 73's convention, "in the orientation det(u, v, n_Σ, ·)"; use whichever
   batch 73's test implements, `referee/scripts73/t73lib.py`).
   Without this the sign remark "(Fable's text has −E_Σ …)" has no fixed meaning.
4. **Theorem 46.2, step 2** (line 82). Replace
   "For an edge crossing Σ, let Q_j⁺ be the sector between ρ_j and h_j ∩ B₊."
   with
   "For an edge h_j crossing Σ, let Q_j⁺ be the sector of S_j between h_j ∩ B₊ and the ray ρ at its endpoint in B₊ (ρ_j or ρ_{j+1})."
5. **§6 LP paragraph** (line 158). Replace
   "On each interval the bound is c₀ + c₁b + c₂q(b) with c₂ ≥ 0, so it is convex in b and its maximum is at an endpoint."
   with
   "On each interval the bound is c₀ + c₁b + c₂q(b) with c₂ ≥ 0. b = 1/6, where the two branches of q meet, is a grid point, so q is
   convex on each interval, and so is the bound; its maximum is at an endpoint."
6. **Lemma 46.4, proof** (line 107). Replace "By Lemma 45.3(b), each half crosses" with
   "By Lemma 45.3(b) and its proof (the other-parity case is the one used there for m×), each half crosses".
7. **Review status for batch 74.**
   - Line 3: replace "cold-reviewed in two batches, each with the referee's own exact code ([referee/](referee/)):" with
     "cold-reviewed in two batches ([referee/](referee/)):".
   - Line 5: replace "batch 74: the balancing step (Lemma 46.4), Theorem 46.5, Theorem 46.6 and the full-LP certificate." with
     "batch 74: the balancing step (Lemma 46.4), Theorem 46.5 and Theorem 46.6, every constant re-derived by hand, with a re-run of
     our certificate and our exact checks (g1);"
   - Line 4: append " with the referee's own exact code" to the batch-73 item.
   - §11 table: change "Batch 74 (cold, own code)" to "Batch 74 (cold; own code for round 12, hand check and re-run of ours for
     46.4–46.6)".
   - Banner: replace "Cold-reviewed in two batches with the referees' own code, write-up reviewed." with
     "Cold-reviewed in two batches, write-up reviewed."
8. **Header attribution** (line 13). Replace
   "- the balancing step (Lemma 46.4), Theorem 46.5 and the constant (497 − 5√265)/3072 are ours (Claude Opus);"
   with
   "- balancing the two parities, and the value ≈ 0.13529 it would give, were suggested by the batch-73 referee; Lemma 46.4 (one
   tilted plane for both halves), Theorem 46.5 and the constant (497 − 5√265)/3072 with its proof are ours (Claude Opus);"
9. **§4 parenthetical** (line 113). Replace "and then bounded min_odd μ² + min_even μ² by (Σμ)²." with
   "and then bounded min_odd μ² + min_even μ² by (4/V²)(s_o² + s_e²) ≤ 4(Σμ)²/V², where s_o, s_e are the sums of μ_j over odd and
   even j."
10. **§7** (line 181). Replace "where Ξ is a merged overcharge that was 0 on every polygon tested" with
    "where Ξ is a merged overcharge, minimised over the spoke choices, whose minimum was 0 on every polygon tested".
11. **§8 `code/lib/`** (line 192). Replace
    "the exact S³ primitives and LP builder of the batch-73 referee, which these scripts import."
    with
    "the exact S³ primitives, Lemma Q machinery and LP builder of the batch-67 to batch-73 referees (as collected in batch 73's work
    folder), which these scripts import. polys.py differs from `referee/scripts73/polys.py` only in using relative paths."
    In §12, change "imported primitives (batch-73 referee)" to "imported primitives (batches 67–73 referees)".
12. **Batch-81 record.**
    - Line 7: replace "Write-up review: batch 81 (see §11)." with "Write-up review: batch 81 (CONFIRMED WITH FIXES, applied)."
    - §11: replace "| Batch 81 (write-up review) | this README, code, logs | see the commit message |" with
      "| Batch 81 (write-up review) | this README, code, logs (all re-run byte for byte), the fixed-V claim, banner and update notes |
      CONFIRMED WITH FIXES (13 fixes, applied) |".
    - Add this report as `referee/REPORT-batch81-writeup.md` and to the §12 table.
    - Regenerate SHA256SUMS.
13. **Top-level banner.** Replace "a small tilt of the vertex plane with the fewest crossings, the same for both halves," with
    "a small tilt of the vertex plane P_j with the smallest μ_j = min(A_j, B_j), the same for both halves,".

Before publishing (not a text fix): confirm whether a literature search for this addendum exists. If one does, summarise it in §10
and add it to `referee/`.

## Optional suggestions

- S1. In §8 or §12, map the referee paths as A45 does:
  - `/home/claude/review73/work/` and `/home/claude/arch/review73/work/` are `referee/scripts73/`;
  - `/home/claude/review74/work/` is `referee/scripts74/`;
  - `/home/claude/review71/work/` is A45's `referee/scripts71/`.
  
  Also note that the `g3best_*.json` and `c5best_*.json` inputs of `scripts74/{t5,tE,tY,climb5}.py` are not included.
- S2. §8 or §12: "g1.py reads the stored optima from `../../n4-skip-planes-23-168/referee/scripts69/` and `scripts70/`." Say that
  running it writes `code/lib/__pycache__/` unless it is run with `python3 -I -B`. Also, g1 takes seconds, not minutes.
- S3. V odd in Theorem 46.5: end with "then conclude as in step 4 (Σμ_j ≤ 2b, 1.5μ_min² ≤ 6b²/V²)".
- S4. Define β_j^±(K) (crossings of the up- and down-arcs of K with S_j) where it is first used (line 68). Define x* = (497 − 5√265)/1536
  in the LP paragraph. "(the grid width)" could read "(from the grid width 10⁻⁶ near β*)".
- S5. Add the 23/168 and the A46 update to A41's README line 59, which still mentions only 9/64.
- S6. §11 table, batch 73 row: "Theorems T and 46.2". Theorem T is not defined in this README; write "Theorem T (Γ-form, not used)".
- S7. "In one paragraph" item 3 cites only Corollary 46.3. The quadratic-in-μ_min form comes from Corollary 46.3 together with
  Lemma 45.3(b), so cite both.
- S8. §6 LP paragraph: note that the "min(b, ·)" in q(b) is Theorem 45.6's row |x₂| ≤ 3b.
- S9. Lemma 46.1 writes κ_i for the up-arcs, a clash with κ, κ₄₆. Consider renaming them α_i and α′_i.
