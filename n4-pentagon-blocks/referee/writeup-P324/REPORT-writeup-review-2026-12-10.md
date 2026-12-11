# Write-up review of Addenda 28 and 29, front-page entries, and mathematical review of P324 (Theorem 27.2)

Referee: fresh session, 2026-12-10. Package `writeup-review-addenda28-29-P324-2026-12-10.zip`, SHA256
`45fc6bc4bed36f5ff791c291e09d641e8b2d4a40318359a5787d013c425768cb` (verified). Read in the README order. Every statement of the two
drafts was compared with the reviewed records (`sources/reviewed-records/`), the four corrections registers (`sources/outcomes/`), the
four referee reports (`drafts/*/referee/`) and the nine published READMEs (`sources/published-READMEs/`). All scripts were rerun
(`verify28.py`, `verify29.py`, `p324_chain.py`, `p324_block_sat.py` for k = 1..7, `sha256sum -c`), and P324 was checked by hand and with
my own code (`scripts/check_p324.py`). Corrected texts: `corrected/README-28-corrected.md`, `corrected/README-29-corrected.md`,
`corrected/FRONTPAGE-entries-corrected.diff`, `corrected/P324-note-corrected.md`. Logs: `logs/`.

## 0. Verdicts in one table

| Publication | Verdict | Why |
|---|---|---|
| Addendum 28 (`n4-vertex-calculus`) | **READY AFTER THE LISTED FIXES** | mathematics matches the reviews; but one wrong statement (fix⁺ = 0 for Theorem C), one wrong growth attribution (V²/16), a duplicated theorem number (two results numbered 28.7), two results presented as new that are already published in the repository (Theorem 28.1; Theorem 28.14(a)(b)), several missing citations, an unverifiable internal reference, and a misattribution in §8 |
| Addendum 29 (`n4-gale-dual`) | **READY AFTER THE LISTED FIXES** | mathematics and numbers match batches 4–5 with every correction applied; fixes are the title/intro wording ("at most k² crossing facets" — U reaches 13 at V = 9; the signed count is what is bounded), one overstatement about uniqueness of the extremal case, and one misleading sentence in §7 ("all at values ≤ 7") |
| Theorem 27.2 note (P324) | **READY AFTER THE LISTED FIXES** | Lemma 27.3 CONFIRMED, Theorem 27.2 CONFIRMED, computations CONFIRMED; fixes are wording of the computational paragraph (relaxation, not real maps), the log's superseded first part, and a clarified tail sentence |

Scripts and logs: `verify28.py` and `verify29.py` reproduce their shipped logs line for line (timings aside); both `SHA256SUMS` verify
and cover exactly the files of their folders; `p324_chain.py` reproduces `p324.log`; `p324_block_sat.py` reproduces the k ≤ 5 maxima
and, extended by me, gives 7 and 9 at k = 6, 7 (= the chain values).

---

## Part A — Addendum 28 (`drafts/n4-vertex-calculus/README.md`)

### A1/A2 Correspondence with the reviews, and corrections applied
Every theorem, lemma, proposition, corollary, counterexample and number was traced to a reviewed and confirmed item: §2 ← A1/A3 (28.4),
B1/B2 (28.1 and the interpretation), D1 (28.5), H2 (28.2), H3 with fix (28.3; the wrong −n chart criterion is not in the draft),
H4 with the V/2 fix (28.6(a)), F1 (28.7, with the "numerically found", "if the trend continues" wording); §3 ← L1, L2 (odd and even
bound), L3 (with 2k², not 4k²), R1 (⇐ proved, exact equivalence with w_v, R1\* as a conjecture), I2 (i)–(iv), I1 and R1\* for same-sign
maps; §4 ← P2 (the referee's proof, checked line by line below); §5 ← N2, the referee's (V1′) maps, N3 (excess 4 on the shipped
certificates; the records' +5 is on a map not shipped, and the draft says "on the certificates above"), E2 with its fixes (min N′ ≥ 4 at
every vertex; 0.99 %), I3 (the referee's certificates ownY_*; the shipped `lemmaY_*.npy` are byte-identical to them); §6 ← E1, E3, E4,
the referee's own attacks, and the batch-4 corrections (−14 as the worst M₁ − q_v; the unpackaged "−11" example is not quoted).
I found **no claim beyond what the reviews confirmed and no correction from the registers left unapplied.** The three places where
the draft is wrong (fix list items 13, 8, 2) are new slips of the write-up, not review items.

### A3 Citations, and what is already published (checked against `sources/published-READMEs/`)
- Theorem L, Lemma W, Theorem S (S1: X ≥ V − 3 − w_v, i.e. 2k − w_v), Σ_v w_v = 4n_0 + n_1 (Corollary W1), Lemma A, D(V) exact for
  V ≤ 15, the same-sign theorem (20.4): all present where cited; the draft's uses are correct.
- Theorem M: the published README states Theorem M without numbered steps (the proof is in `note/n4bounds.pdf`, not in the package).
  The citation "steps 1–4 and 6" / "step 5" cannot be checked from the published text and should not be used; the corrected proof of
  28.4 names the ingredients instead (the authors must check that line against the note).
- **Already published and presented as new:**
  1. **Theorem 28.1** is the remark deg = ½(n_0(u) + n_0(−u)) of n4-linking §6 (there credited to Bihan's Theorem 2). It must be
     attributed (the front-page entry also sells it as new).
  2. **Theorem 28.14(a) and (b)** — C_i = Φ(iθ) and det(Φ(s₁..s₄)) = 16∏ sin(s_m − s_l) — are in the proof of Proposition 20.5 of
     n4-same-sign (with the angle written 2πi(m+1)/V′ = iθ), credited there to a reviewer. Only (c) is new.
  3. **fix⁻(v) = deg** (half of Lemma 28.7) is the count M_4(v) at u = −C_v in n4-two-removal §1 and n4-same-sign §2.
  4. **Lemma 28.8's "second proof"** of Lemma W is the published proof (same evaluation point u = −C_{v+1} + εg, same alternation
     along the fan) read as a wedge-crossing count; "second proof" overstates.
  The draft's attributions of deg = ½lk, |w_v| ≤ b and insertion identity (ii) are right. The facts n_0 = n_4 = deg, n_1 = n_3 = X
  independent of u (n4-depth-law §1) are used in 28.12 without citation.

### A4 Proofs as written (all read; the riskiest ones in detail)
- **28.4 incidence argument:** counts right (V − 2; 3 / 4; (3,3)/(2,4)); the bound follows with p = F − q. As condensed, the proof
  omits the chain it rests on (4·deg = Σ_e w_e − (p − q) − X + Y, w_e ≤ ⌊(p_e − 1)/2⌋, X ≥ 0, Y < q/2); without it "w_e ≤ 1" and
  the strict inequality are not derivable from the text. Added in the corrected README. "At q = 0 it is the same-sign bound" is
  misleading against the published state: at q = 0 it gives 4·deg < F, weaker than Theorem 20.4's D(V).
- **28.8 sign bookkeeping:** correct "up to a global sign" (the batch-3 referee found sign det(A, x, y) = −(crossing direction) in his
  convention; the draft's "with sign the crossing direction" should read "± the crossing direction"). The arc J and the great circle G
  are right; the proof silently drops the first fan arc B → p_{v+2} (it meets G only at B ∉ J) — one clause added.
- **28.12 derivation:** re-derived: k² − x_v = slack/2 − k/2 − Δ_v, slack = X + Σ_v Δ_v, m₁(v) = 2k − q_v − w_v; both displayed
  identities hold. Uses m₁ = m₂ for the link and the u-independence of n₁ — now cited.
- **28.14(c), the σ_r computation:** re-derived: μ_r ∝ 1/∏_{l≠r} sin(u_r − u_l) with a common factor (the sign (−1)^{4−r} from
  reordering cancels against (−1)^r), σ_a = σ_{a+1} = (−1)^{a+1}, σ_c = σ_{c+1} = (−1)^{c+1}; crossing iff c − a even; count k².
  Correct. The sentence after the proof is **wrong**: "fix⁺ = 0" — Theorem C has fix⁺(v) = deg − w_v = k(k−1)/2 (the k odd-position
  rows carry k − 1 facets each with +C_v in their cone, each facet in two rows); what is 0 is fixQ(v) (and fx(v)). Fixed.
- **28.10(c), even V:** correct: delete a vertex (Lemma A: cost ≤ b = (V−4)/2), R1\* at V − 1 gives deg ≤ D(V−1) = D(V) for even V,
  so |deg| ≤ D(V) + b = V²/8 + O(V).
- **After 28.5:** min_n N′ = O(V) ⇒ deg ≤ F/4 + V/8 + O(V) = V²/8 + O(V). Correct.
- **28.7 (flat reduction) evidence numbers:** the six values of |W_n ∩ P| − F/2 are right (P339 table, reproduced by the batch-3
  referee), but they grow like k²/2 ≈ **V²/8**; it is M⁺ − F/4 = half of them that grows like V²/16 (fit (k² − 4k + 2)/4). Fixed.
- All other proofs (28.1, 28.2, 28.3, 28.5, 28.6, 28.7, 28.9, 28.11, 28.13) are correct and complete as condensed.
- **Numbering error:** "Proposition 28.7 (flat reduction)" and "Lemma 28.7 (vertex identity)" share a number, and 28.10(c) cites
  "Theorem 28.12" for Proposition 28.12 (and the parenthetical is not even needed: the equivalence is Lemma 28.7). The least
  disruptive fix, used in the corrected README, merges the accounting identity and the flat reduction into Proposition 28.6(a),(b);
  every later number and every cross-reference from Addendum 29 then stays valid. (Alternative: shift 28.7–28.14 by one and update
  Addendum 29's "Lemma 28.7" ×4 and "Theorem 28.13", `referee/README.md`, and `verify28.py`.)

### A5 Numbers and files
- `python3 -I verify28.py`: 4.9 s, ALL CHECKS PASSED, output identical to `verify28.log` (minus the `time` lines). Every number in
  §5–§6 that the script prints matches the README (fx vectors, deg, q, y₀ = −5, −7, −9, deg(Γ∖0) = −2, −3, −3, lune excess 4,
  tight maps q = 5, max x = k²). The certificates are the reviewers' maps where the README says so (byte-identical).
- `sha256sum -c SHA256SUMS`: all 147 OK; the list covers exactly the folder (SHA256SUMS itself excluded). Any edit to README.md,
  `verify28.py` or `referee/README.md` requires regenerating it. (My run left a `code/__pycache__/`; do not ship it.)
- Files table: all paths exist; `code/p347lib.py`, `code/p348lib.py` do contain the annealers; `referee/README.md` rows are right
  except that it lists "Propositions 28.6, 28.7" (after the merge: "Proposition 28.6").
- `verify28.py` docstring is stale: it says "~2 min" (README and log: ~5 s) and "A. Theorem 28.13 (Theorem C closed form)" (it is
  28.14). Fix the docstring and regenerate SHA256SUMS.

### A6 Credit and disclosure
- §8 credits the reviewers with correcting "an incidence count in §2": the incidence counts were corrected by the authors in the P325
  record before the batch-2 review (which verified them). Rewritten. The other items are right; two reviewer corrections that the
  README silently incorporates (the direction of R1's equivalence; the Lemma Y certificates replacing lost files) are now named.
- Opening paragraph: "four days of work (9–10 December)" is two days. "No novelty is claimed" is consistent with the text only once the
  already-published results are attributed in place (items 1–4 above); as drafted, Theorem 28.1 and 28.14(b) read as new results.
- "the project's statement (Q) of 30 November" (§6) points to nothing in the published READMEs; dropped.

### Fix list for Addendum 28 (README order; old → new; E = error, O = omission, W = wording)
1. (W) "from four days of work (9–10 December 2026)" → "from two days of work".
2. (O) Bullet 2: add "(already in the fourth addendum, restated as Theorem 28.1 because everything below rests on it)".
3. (O) Bullet 5: "an exact determinant formula and the complete crossing structure" → "the complete crossing structure at every vertex, from the determinant formula of the twentieth addendum".
4. (O) "What was already published" paragraph: add n4-linking §6's deg = ½(n_0(u) + n_0(−u)); n4-depth-law's n_0 = n_4, n_1 = n_3 = X independent of u; n4-two-removal's deg = M_4(v); n4-same-sign §4's closed form and determinant formula; make "Lemma A, the one-vertex deletion identity" precise (Lemma A is the bound; its proof is the identity).
5. (O) Theorem 28.1: add the attribution sentence after the proof.
6. (W) Interpretation paragraph: "Theorem L's evaluation at u = −C_0 is the case n → C_0" → "(the limit n → C_v is Lemma 28.7 below)" — the limit of the identity at a vertex is 2·deg = x_v + w_v, not Theorem L's single count.
7. (O) Theorem 28.4 proof: replace "steps 1–4 and 6 … step 5" (numbering not in the published README) by the named chain 4·deg = Σ_e w_e − (p − q) − X + Y, w_e ≤ ⌊(p_e − 1)/2⌋, X ≥ 0 (> 0 at q = 0), Y < q/2, and derive w_e ≤ 1 from it. **Authors: check this line against note/n4bounds.pdf, which the package does not contain.**
8. (W/E) "At q = 0 it is the same-sign bound" → "At q = 0 it reads 4·deg < F, i.e. deg < V(V−3)/8 (the published same-sign maximum is the smaller D(V), Theorem 20.4)".
9. (E) Numbering: "Proposition 28.7 (flat reduction)" duplicates "Lemma 28.7". → merged as Proposition 28.6(a) accounting identity, (b) flat reduction (also "the slack in Proposition 28.6" in §8 → "28.6(a)"; `referee/README.md` batch-3 row "Propositions 28.6, 28.7" → "Proposition 28.6").
10. (O) Flat reduction: define M⁺ as the total positive cone measure (so deg ≤ M⁺), otherwise "any bound of the form deg ≤ M⁺" is unexplained.
11. (E) "|W_n ∩ P| − F/2 = −0.5, 1, 3.5, 7, 11.5, 16 …, i.e. growing like V²/16" → add "i.e. M⁺ − F/4 = −0.25, 0.5, 1.75, 3.5, 5.75, 8, growing like V²/16" (the first sequence grows like V²/8).
12. (O) Lemma 28.7: cite n4-two-removal §1 / n4-same-sign §2 for fix⁻(v) = deg.
13. (W) Lemma 28.8: "Lemma W …, with a second proof" → "Lemma W (whose proof — the same evaluation at u = −C_{v+1} and the same alternation along the fan — this is, read as a crossing count)"; proof: "with sign the crossing direction" → "with sign ± the crossing direction"; add "The first of these arcs, B → p_{v+2}, meets G only at B ∉ J".
14. (W) Corollary 28.10(c): "(with Theorem 28.12 below)" → "(by Lemma 28.7, since 2·D = k² + k)" (the result is a proposition, and the equivalence needs only the vertex identity).
15. (O) Proposition 28.12 proof: state that m₁ = m₂ is the link analogue of n₁ = n₃ and that X = n₁(u) is independent of u (seventh addendum §1).
16. (O) Theorem 28.14: after (b) add "((a) and (b) are in the proof of Proposition 20.5 of n4-same-sign …; repeated because (c) is computed from them)"; "(Proof by the batch-4 reviewer …)" → "(Proof of (c) by the batch-4 reviewer …)".
17. (E) After Theorem 28.14: "x_v = k², w_v = k, fix⁺ = 0" → "x_v = k², w_v = k, fixQ(v) = 0 and fx(v) = 0 (§5)" and add "(so fix⁻(v) = k(k+1)/2 = deg and fix⁺(v) = k(k−1)/2 = deg − w_v)".
18. (W) §5 last paragraph: define A_n(e) (the signed W_n-count of row e, Σ_e A_n(e) = 4·deg) and say what "bad" means in the two-rows statement (positive cone measure far above h/2; defined in the referee's report).
19. (O/W) §6: drop "the project's statement (Q) of 30 November" (not in any published addendum).
20. (W) §6 last paragraph: "the lowest share of zero directions seen is about 1 %, at V = 17" → "1.5 % of the cells at V = 13 (exact) and about 1 % of random directions at V = 17 (Monte Carlo)".
21. (W) Files table, `verify28.py` row: add "(V = 7–15, both parities)" after "320 random maps". Outside the README: fix the docstring of `verify28.py` ("~2 min" → "~5 s"; "Theorem 28.13" → "28.14"; "Lemma 28.7 … Proposition 28.12" are right) and regenerate SHA256SUMS.
22. (E) §8: "an incidence count in §2" was corrected by the authors before the review → rewritten; two silently applied reviewer corrections (direction of R1's equivalence; Lemma Y certificates) named.

---

## Part B — Addendum 29 (`drafts/n4-gale-dual/README.md`)

### B1/B2 Correspondence and corrections
§1–§3 ← I4 with the |X| remark and the explicit hemisphere signs (29.1), P3 with ι = −sign det(g_i, g_{j−1}, g_j), the frame condition
det[B; M] = +1, the row bound, Σι = −w_M (29.2), P4 with the exact dominance hypothesis and k² = Σ⌈m/2⌉ (29.3); the refuted sentence is
replaced by the corrected one (outside-in gives k² — the batch-4 report §5.3 says the same bookkeeping gives k² for that order; even-first
is not mentioned; "whether every dominance order gives ≤ k² is open, implied by R1\*"). §4–§6 ← D1–D3′ as confirmed, D4 with the
corrected wording "face of P with 2k − 4 vertices (codimension 2 in ∂P)", T7 (29.5), F9 (29.6) with the counts 1, 2, 5, 39 / 1,821,120 /
48 / 3 / U = 9 / "U ≥ 10 ⇒ ≤ 8" / max U = 13, S4 (29.7). §7 ← N1, N2 with the corrected counts (38 cases; 11 > 9 at one vertex). The
"must not be quoted" list of batch 5 is respected (no Φ_conn ≤ k², no general-V rule, no flip-walk completeness claim, no "codimension-2
face of P"). **Nothing is claimed beyond the reviews and no correction is unapplied**, with one exception of wording in §7 (item 3 below).

### B3 Citations
Lemma 28.7 (×4) and Theorem 28.13 refer to the twenty-eighth addendum's numbers, which the merge fix of Part A leaves unchanged. Lemma W
is used in Theorem 29.1 (correct). Nothing in §2–§6 is already in a published README (the open-path reformulation of n4-two-removal §6 is
a different, one-sided count). The claim "no novelty is claimed" is consistent with the text.

### B4 Proofs as written
- **29.1:** mirror sentence correct (a configuration whose polygon has deg < 0 in the fixed orientation has X = −x_v′ ≤ k ≤ k² by
  Lemma 28.7 + Lemma W); "conversely every (π, M) is (Γ∖v, C_v) for Γ = π + M" correct; hemisphere signs correct (all heights > 0 ⇒
  fix⁻ = 0 ⇒ deg = 0, X = −w_M; all < 0 ⇒ fix⁺ = 0 ⇒ deg = w_M, X = w_M).
- **29.2(c):** Σι = −w_M: with all heights negative every ℓ_ij < 0, so η = −1 and X = −Σι, while X = w_M by the hemisphere case.
  Correct. (b) re-derived from the Laplace expansion along the h-column (det = −σℓ). Correct.
- **29.4 (D4), the cyclic-order claim:** E with 2k − 4 vertices is a (2k−5)-simplex of the simplicial (2k−2)-polytope P, its link in ∂P
  is a circle, L_E^⊥ is 3-dimensional, the x_F (F ⊇ E) are the extreme rays of the pointed 3-cone K* ∩ L_E^⊥ in the link order, a
  linear functional cuts their cyclic sequence into ≤ 2 arcs. Correct for every y ∈ R^{2k−1}. (D3) sign arithmetic re-done:
  (−1)^{i+2j−1+N−3−i} = (−1)^N = +1. (D3′) correct.
- **29.5:** (a) the H-edge count at vertices 0 and 5 and the Hamiltonian path 1-0-3-2-5-4; (b) alternation along five consecutive
  hexagon edges vs ≤ 2 sign changes of a realisable pattern ⇒ Σιη ≤ 3; (c) trivial. Complete.
- **29.6:** 1,821,120 = Σ_{n=5..8} (#spheres with n vertices)·8!/(8−n)! = 6,720 + 40,320 + 201,600 + 1,572,480 (checked); 9,031 = the
  largest number of feasible colourings of one sphere up to sign (referee's `out/f9_own.log`, sphere 43 in his numbering); 48 labellings /
  3 labelled facet sets on ∂C(8,4): verify29.py section C and the referee's run agree.
- **29.7's chain:** each link is one of (D1), (D3), (D4), F9, Lemma 28.7; the "±" remark is right because F9 maximises |·| and the
  edge rule is symmetric under η ↦ −η. Complete.
- §7 numbers: 38 of ~1,190 (referee: 1,189 entries, 1,127 with both values) ✓; 11 > 9 at one stored vertex with exact value 7 ✓; but
  "all at values ≤ 7" is wrong for the relaxed value: the 38 cases are (9,5,7)×34, (8,6,8)×2, (10,6,8)×1, (9,7,9)×1 (batch-5 report §3),
  so Φ_face reaches 8 and 9 there; only Φ_LP stays ≤ 7.

### B5 Numbers and files
`python3 -I verify29.py`: 35 s, ALL CHECKS PASSED, identical to `verify29.log`; `sha256sum -c SHA256SUMS`: 77 OK, covers exactly the
folder; all paths of the files table and of §6 exist; `referee/README.md` is accurate; `verify29.py` docstring says "~1 min" (README and
log: ~35 s) — harmless. The two referee/batch4 folders (in both drafts) are identical.

### B6 Credit and disclosure
§9 is accurate (the five reviewer corrections named are the ones in the registers). The title and the opening overstate in two places
(items 1, 2 below); "No novelty is claimed" is consistent.

### Fix list for Addendum 29 (README order)
1. (E/W) Title: "every vertex sees at most k² crossing facets" → "the signed count of crossing facets at a vertex is at most k²". The number of crossing facets U is not bounded by k² (U = 13 occurs at V = 9, §7); x_v is a signed count.
2. (E) Intro, bullet 3: "In both cases the bound k² is attained only by the Gale polytope of Theorem C's map" → "The bound k² is attained by Theorem C's map at both V; at V = 9 equality forces the Gale polytope to be C(8,4) with one of three labellings (Theorem 29.7)". At V = 9 only one of the three extremal labelled types is shown to come from Theorem C; at V = 7 uniqueness was never claimed or checked (Φ = 4 occurs on thousands of probed paths with U = 4).
3. (E) §7, first bullet: "exceeded the exact maximum over heights (by 2) in 38 of about 1,190 cases, all at values ≤ 7" → give the four types (9,5,7)×34, (8,6,8)×2, (10,6,8)×1, (9,7,9)×1: the exact value never exceeds 7 where they differ, Φ_face never exceeds 9.
4. (W, optional) Theorem 29.6 proof: "(at most 9,031 up to global sign)" — add "(reviewer's count)" or print it in verify29.py; the number is not produced by any shipped script of the draft.
After editing README.md, regenerate SHA256SUMS.

---

## Part C — front-page entries (`drafts/FRONTPAGE-entries.diff`)
Consistent with the READMEs and not overstated, except:
1. (E/W) Addendum 29 entry: "every vertex sees at most k² crossing facets" → "the signed count of crossing facets at every vertex is at most k²".
2. (E) "in both the bound is attained only by Theorem C's polytope" → "Theorem C's map attains the bound, and at V = 9 equality forces the Gale polytope to be C(8,4) (one of three labellings)".
3. (O) Addendum 28 entry presents the every-direction identity and the determinant formula as new; both are published (n4-linking §6; n4-same-sign §4). Reworded: "the known identity 2·deg = n_0(n) + n_0(−n), read as a signed count of antipodal crossings …" and "Theorem C's crossing facets … are exactly the k² pairs at even distance (from the determinant formula 16·∏ sin(s_m − s_l) of the twentieth addendum)".
Corrected diff: `corrected/FRONTPAGE-entries-corrected.diff`.

---

## Part D — P324 (Lemma 27.3, Theorem 27.2, the note)

### D1 Lemma 27.3 — CONFIRMED
Block t has rows 3t+1, 3t+2, 3t+3; row 3t+1 starts at column 3t+3, row 3t+2 at 3t+4, row 3t+3 at 3t+5; so the cells outside the
full columns j ≥ 3t+5 are exactly (3t+1, 3t+3), (3t+1, 3t+4), (3t+2, 3t+4) = facets {1,2,3,4}, {1,2,4,5}, {2,3,4,5} shifted by 3t.
Pairwise intersections {1,2,4}, {2,3,4}, {2,4,5} are triangles, and for V ≥ 7 each is a face lying in exactly these two facets (the
third vertex completing {1,2,4} to a facet is 3 or 5 only, etc.), so the pairs are adjacent across ridges of the coherently oriented
sphere and Lemma 20.1 applies verbatim: v = 0 is a sink (−C₀ in the open cone) of two adjacent facets ⇒ opposite signs. Among three
pairwise adjacent facets no three can be sinks, and two sinks cancel: sum ∈ {−1, 0, 1}. The r = 2 tail cells (V−5, V−3), (V−5, V−2),
(V−4, V−2) are the mirror image of the head triple (relabel a ↦ V − a) with the same three ridges. Checked numerically on 360 random
maps (V = 7..15): |head triple| ≤ 1 in every block, |tail triple| ≤ 1 (`logs/check_p324.log`). The lemma is sharp on real maps: on
Theorem C's map every block's head triple equals +1 (V = 7, …, 31).

### D2 Theorem 27.2 — CONFIRMED
The proof is Theorem 27.1's proof with the partial-cell bound 2 replaced by 1 in every complete block and in the r = 2 tail; the two
sub-sums (full columns ≤ k_t + 1 by Theorem 26.2(c) with k_t = V − 3t − 6 ≥ 1 for t < B; partial cells ≤ 1) are independent, so
block t ≤ V − 3t − 4; tail 0 / 1 / 1 for r = 0 / 1 / 2, i.e. [r ≥ 1]. The mirror argument of §3 applies (Lemma 27.3 is symmetric), and
§3's continuity extension holds unchanged. Formula: U′ = Σ_{t<B}(V − 3t − 4) + [r ≥ 1] = (Σ_{t<B}(V − 3t − 3) + r) − B − (r − [r ≥ 1])
= U − B − [r = 2], using the published identity Σ_{t<B}(V − 3t − 3) + r = ⌊(V−4)(V+1)/6⌋ (re-verified for V = 7..400). Table: all
nine U, U′, D values correct, including U′(31) = 135 (and U′(101) = 1617 = 1649 − 32). V = 7 and 8 give U′ = 3 = D(7) and 5.
|deg| ≤ U′(V) held on all 360 random maps and on Theorem C (V ≤ 31).

### D3 Computations — CONFIRMED
- `p324_chain.py` (reads the published `c6_chain_own.py`): 3,840 states, 3,486,720 extensions, 460,800 pairs; start gains
  {−1: 216, 0: 3,408, +1: 216}; block maxima 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13, then k + 2 for k = 12..40 — identical to `p324.log`.
  (Note: k = 11 also equals k + 2; the sentence "13 for k = 1..11 and k + 2 for k = 12..40" is correct but the saving disappears from
  k = 11 on in the sense that k + 1 + [k odd] = k + 2 at odd k.)
- `p324_block_sat.py` (copy of the reviewed p320 encoder, all GP relations, true geometry) rerun by me: maxima 3, 3, 5, 5, 7 for
  k = 1..5 as logged, and 7, 9 for k = 6, 7 (new; = the chain values). Log: `logs/p324_block_sat.rerun.log`.
- The chain value is exact for the chain relaxation and an upper bound for the all-GP relaxation and for real maps; the SAT value is
  exact for the all-GP relaxation; neither certifies real attainment of k + 2 (except that the "+1" of Lemma 27.3 is attained by
  Theorem C, see D1). The note must say so.

### D4 The note (`P324/DRAFT-note-for-n4-pentagon-blocks.md`) — fit to publish after three wording fixes
1. (W) "Exact block maxima … the pentagon chain gives the largest gain of a whole block as …" → "Block maxima in the sign relaxations …
   (an upper bound for real maps, exact for the chain)"; add the SAT values 7, 9 at k = 6, 7 if wanted; "So Lemma 27.3 cannot be improved
   to 0 in general" → justify it by the real attainment (Theorem C's head triples = +1) rather than by the relaxation; "the remaining gap
   to D(V) lies between blocks, not inside them" → "in the relaxations …".
2. (W) `logs/p324.log` as shipped starts with six lines of the superseded free-point encoding (max k + 3) without a heading; either trim
   them or say in the note that the first six lines are superseded.
3. (W) Theorem 27.2 proof, tail sentence: say explicitly that the tail adds nothing for r = 0, one cell for r = 1, and Lemma 27.3's 1
   for r = 2, i.e. [r ≥ 1]; mention that the mirror argument and the extension beyond general position are those of §3.
The RECORD's U′(31) = 134 is the only wrong number there; the note has 135. Corrected note: `corrected/P324-note-corrected.md`.

---

## Final verdicts
- **Addendum 28: READY AFTER THE LISTED FIXES** (22 items; the ones that must not be skipped: 5, 9, 11, 16, 17, 22, and the SHA256SUMS regeneration).
- **Addendum 29: READY AFTER THE LISTED FIXES** (items 1–3; and SHA256SUMS).
- **Theorem 27.2 note: READY AFTER THE LISTED FIXES** (three wording items; Lemma 27.3 CONFIRMED, Theorem 27.2 CONFIRMED, computations CONFIRMED).

## Files in this zip
`REPORT-writeup-review-2026-12-10.md` (this file); `corrected/` (the four corrected texts, verbatim); `scripts/check_p324.py` (own check of
Lemma 27.3, Theorem 27.2, the U′ formula and table on random maps and Theorem C); `logs/` — `verify28.run.log`, `verify29.run.log`,
`p324_chain.run.log`, `p324_block_sat.rerun.log` (k = 1..7), `check_p324.log`, `sha28.log`, `sha29.log`.
