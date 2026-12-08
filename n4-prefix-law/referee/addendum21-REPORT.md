# Cold review of the twenty-first addendum write-up (`n4-prefix-law/README.md`, 2026-12-07)

Referee: Claude Fable 5.1, fresh cloud session, 2026-12-07 ~19:40–20:10 PT. Cold: I had not seen how the material was
produced. Package `addendum21-review-2026-12-07.zip` (README, code, logs, three earlier referee reports with two zips of
referee code, four published context READMEs). SHA256SUMS: all 22 files verify. Everything I ran is in
`referee-addendum21-2026-12-07.zip`: `ref21/ref_enc.py` (own encoder — one variable per sorted 4-subset, χ = permutation
sign · variable, 3-term GP as 16 forbidden assignments per (σ, 4-set), sink/sign literals as full equivalences,
totalizer cardinality; the project's helpers are not imported), `ref21/ref_checks.py` + `ref_checks.out`, and `repro/`
(the six shipped scripts re-run, logs as produced).

## Verdict in one line

**Every proof in the README is correct, every shipped number reproduces exactly, and the attributions are honest.
Nothing is WRONG at the level of a theorem. Three statements are wrong as written and must be fixed (one formula, one
count, one "logically needed" list), and about a dozen places need a word or a citation.** Verdicts per item below.

## D. Reproduction (done first; everything else rests on it)

`pip install python-sat networkx numpy` (python-sat 1.9.dev26, CaDiCaL 1.5.3 binding), then the six commands of §6 as
written, on 2 cores. Logs compared line by line with `logs/` after stripping timings:

| command | shipped log | my run | numbers |
|---|---|---|---|
| `p230_single_vertex.py` | 2 m 53 s | 2 m 35 s | **identical** (parts 1–5: m(V) 3,3,6,6,10,10 / no-GP 3,4,7,9,13,16; row and row-pair maxima; first-r-rows lines; the three frontiers; cores [7], [9], controls SAT) |
| `p234_prefix_law.py 12` | 8 s | 7 s | **identical** (prefix 3,2,1,0; suffix 0,0,0; single 3,2,1,0; 24 points, 22 feasible, the same 2 infeasible) |
| `p234_prefix_law.py 14` | 5 m 19 s | 3 m 31 s | **identical** (prefix 4,3,2,1,0; …; 114 points, 94 feasible, the same 20 infeasible in the same order) |
| `p236_prefix_nogp.py 10/12 nogp` | — | 1 s | **identical** (2,3,3 and 3,5,6,6) |
| `p247_chain.py` | 5 m 22 s | 4 m 07 s | **identical** (3840 states, 3 486 720 extensions, 1 843 200 entries, start support 7680 max 3, Value(0..40) identical, `p247_chain.pkl` 33 376 647 bytes) |
| `p248_certificate.py` | 15 s | 12 s | **identical** (n₀ = 5, support 7680, the same Value list, "True") |

No difference anywhere. The README's running times (a few minutes / ~5 min / ~4.5 min) are right.

My own encoder agrees with the shipped code and with both earlier referees on every number I re-derived
(`ref_checks.out` §7–8): rows 1–2 max = V − 5 with and without GP for V = 8..12; rows 1–4 max with **all** GP =
3, 5, 6, 8, 9 for V = 8..12 (= Value(1..5) of the chain, so chain = R(V) = all-GP there); m(V) = 3, 6, 6, 10 for
V = 8..11; the frontier at V = 10 (A ≥ 4 → B ≤ 2, A ≥ 5 → B ≤ 1) and V = 12 (A ≥ 5, 6, 7 → B ≤ 5, 4, 3), i.e. (S_V)
holds with A + B = D(V) exactly on the frontier.

## A. Proofs, line by line

### A1. Section 1, deletion identity — CONFIRMED (one citation to sharpen)

- Rows ≥ 2j+1 are the cells (i, j′) with i ≥ 2j+1, i.e. the 4-sets {i, i+1, j′, j′+1} ⊆ {2j+1, …, V−1}: exactly the facets
  of C(V,4) avoiding {0, 1, …, 2j} (no wrapping facet avoids 0). Relabelling 0, 2j+1, …, V−1 as the vertices of C(V−2j, 4)
  in order, these are exactly its facets avoiding 0, the same 4-sets, so χ restricts, the sink condition (four
  0-substitutions) is literally the same, and the GP relations of the subset are a subset. ✓
- ε = +1 on both staircases: by the Vandermonde count the orientation sign of a non-wrapping facet {i, i+1, j, j+1}
  (i+1 < j) at any other vertex t is (−1)^{#{g ∈ G : g < t}} and that count is 0, 2 or 4 — I re-checked it for every
  staircase cell and (0,1,2,3) at V = 7..20 (`ref_checks.out` §2: 0 odd counts; the wrapping facet gives 1 or 3, as
  the rung-2 referee says). The same count on the sub-polytope gives +1 there with the normalisation ε(0, 2j+1, 2j+2,
  2j+3) = +1. ✓ Since only the relative sign of ε across cells matters (χ ↦ −χ), the identity is clean.
- Hence for a real map in general position deg(C) − deg(C ∖ {1..2j}) = Σσ over rows 1..2j, and in the relaxation
  rows ≥ 2j+1 are an instance on V − 2j points. ✓
- Attribution: `reduction-P230-REPORT.md` item B checked only j = 1 (rows ≥ 3 = facets avoiding {0,1,2}) and ε_V = ε_{V−2}
  numerically for V = 7..15; the all-V argument for ε is the rung-2 referee's. The general j is a one-line extension.
  **Fix (wording):** "(Reviewed: `referee/reduction-P230-REPORT.md`, item B.)" → "(j = 1 reviewed in
  `referee/reduction-P230-REPORT.md`, item B; ε = +1 for every V in `referee/rung2-REPORT.md` §4.)"

### A2. Theorem 21.1 (reduction) — CONFIRMED WITH FIXES

- |deg| ≤ m(V) for real maps: deg = M_4(0); χ ↦ −χ preserves the 3-term relations (quadratic) and the sink condition and
  negates σ. ✓
- Induction: B ≤ m(V−2) (A1). If A ≤ b: M_4(0) ≤ b + m(V−2); else (S_V). D(V) − D(V−2) = T(b) − T(b−1) = b. With
  m(V−2) = D(V−2) both branches give ≤ D(V); m(V) ≥ D(V). So m(V) = D(V) for even V ≥ 12 given m(10) = 6, and m(8) = 3
  is a computed value, not a base case the induction uses. Note that m(12) = 10 is also in the log, so the hypothesis
  could even be "(S_V) for every even V ≥ 14 (V = 12 being checked)". ✓
- "m(V) ≥ D(V) by the attained values": for the induction at every even V this needs maps of degree D(V) at every even
  V, i.e. Proposition 20.5 (the log only gives V ≤ 12). **Fix:** "(m(V) ≥ D(V) by the attained values)" →
  "(m(V) ≥ D(V): real same-sign maps of degree D(V) exist at every V, twentieth addendum, Proposition 20.5 and Theorem C,
  and real maps satisfy the relations)".
- Odd V via Lemma A: |deg(C)| ≤ |deg(C∖x)| + b ≤ D(V−1) + b = D(V) for odd V ≥ 9 (needs the even case at V − 1 ≥ 8). ✓
  Arithmetic: b(V−1) = b(V) − 1 at odd V, T(b) − T(b−1) = b. ✓
- "for every V ≥ 5": the proof covers even V ≥ 8 and odd V ≥ 9. V = 5, 6, 7 are not covered by the argument; they are
  known (max = D(V) for V ≤ 15, eighth addendum, Theorem M14 and earlier). **Fix:** "for every V ≥ 5" → "for every
  V ≥ 8 (and so for every V, since V ≤ 15 is known: [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md))".
- Is "(S_V) for even V ≥ 12" really all that is needed? **Yes.** And the odd step does not need Lemma A: row 1 is a path
  of V − 4 triangle-sharing cells, so by Lemma 21.2 the positive sinks in it are an independent set and row 1 ≤
  ⌈(V−4)/2⌉ = b at odd V, while rows ≥ 2 are the instance on V − 1 points (the j = 1/2 case of A1). That gives
  m(V) ≤ b + m(V−1) = D(V) **in the relaxation** at odd V (this is exactly the strip-rung1 referee's "Section 1"
  remark). Optional strengthening: state the theorem as "m(V) = D(V) for every V ≥ 8" with this one line, and keep
  Lemma A only as a remark. Not an error as written.
- "at odd V it is slack, as Lemma A predicts": I cannot see what Lemma A predicts here. Lemma A twice bounds A by
  2b − 1 at odd V; it says nothing about B given A > b. The slack at V = 11 (A ≥ 5 → B ≤ 3, sum 8 < 10) is an
  observation. **UNCLEAR. Fix:** "at odd V it is slack, as Lemma A predicts" → "at odd V it is slack (A ≥ b+1 already
  costs at least two units of B at V = 11)".
- Base values and "consistent with the published exact maxima": ✓ (D(7..12) = 3, 3, 6, 6, 10, 10).

### A3. Prefix-law conjecture and its deletion form — CONFIRMED

Σ_{k≤j} b_k = jb − j(j−1)/2 = T(b) − T(b−j) = D(V) − D(V−2j) at even V (b(V−2j) = b − j), and D(V−2j) − D(V−2j−2) =
b − j = m − j. So e_1 + … + e_j ≤ m − j ⟺ rows 1..2j ≤ Σ_{k≤j} b_k + m − j = D(V) − D(V−2j−2), and rows 1..2j is the
deletion cost by A1. Verified numerically for V = 8..30 (`ref_checks.out` §3). ✓ Note in passing that
D(V) − D(V−2j−2) = (j+1)b − (j+1)j/2 = f_b(j+1), the depth-law value of the seventh addendum at h = j+1 — the two
conjectures use the same numbers for different operations (deleting 2j consecutive vertices vs a half-space set of
size j+1); worth one sentence, since rung 1 = f_b(2) = 2b − 1 (the h = 2 depth-law value, proved there for half-space
pairs) and rung 2 = f_b(3) = 3b − 3 (where the eighth addendum only reaches 3b − 2 for half-space triples at even V).

Evidence: V = 12, 14 from the logs ✓; V = 10 is not in a p234 log but is in `p230` part 3 (first-r-rows 3, 5, 5, 6, 6, 6:
rows 1–2 ≤ 5 = b_1 + 2, rows 1–4 ≤ 6 = b_1 + b_2 + 1) and in the strip-rung1 referee's B3 ("V = 10, 12: 2,1,0 and
3,2,1,0"). **Fix (wording):** add "V = 10 from `logs/p230_single_vertex.log`, part 3" after "fitted at V = 10, 12".
"2 of 24 law points … 20 of 114": the counts are for the window e_k ≥ −3 of the script. **Fix:** "(2 of 24 law
points infeasible at V = 12, 20 of 114 at V = 14)" → "(with e_k ≥ −3: 2 of 24 law points infeasible at V = 12, 20 of
114 at V = 14)". The no-GP statement ✓ (p236 log; the referee's B3 adds V = 14: 4, 7, 9, 10, 10).

### A4. Lemma 21.2, strip lemma, Theorem 21.3, Corollary 21.3a — CONFIRMED WITH FIXES

- **Lemma 21.2.** The χ-form is the four-line sign identity of the strip-rung1 referee (A1 there); the README cites the
  fold lemma "read in χ" and the twentieth addendum already records that it needs no relation. ✓ The classification of
  triangle-sharing pairs is complete: I enumerated all pairs of staircase cells with |G ∩ G′| = 3 for V = 7..16 —
  horizontal, vertical, first-diagonal (k,k+2),(k+1,k+3) and nothing else (`ref_checks.out` §1). ✓ But this
  classification is not new and is not credited: the twentieth addendum §3 (king's graph paragraph: "the boundary of
  the staircase, where the 'diagonal' pairs share a triangle and Lemma 20.1 applies instead") and the P229 referee (R3)
  have it, and the strip-rung1 referee asked for the citation (its Fix list, §6). `referee/README.md` says the
  credit was given; the README text does not give it. **Fix:** "and the first-diagonal pairs (k, k+2), (k+1, k+3)." →
  "and the first-diagonal pairs (k, k+2), (k+1, k+3) (the boundary 'diagonals' of the king's graph of the twentieth
  addendum, §3)."
- "F1" is a working-record label that the README never defines. **Fix:** "Lemma 21.2 (F1, sign form)" → "Lemma 21.2
  (fold lemma, sign form)"; and "By vertical F1", "horizontal F1", "first-diagonal F1 neighbour" → "by Lemma 21.2
  (vertical pair)" etc., or define F1 once.
- **Strip lemma.** Vertical pairs ⇒ ≤ 1 positive cell per column, so P injects into {3, …, V−2}; inside a run,
  consecutive positive cells are in different rows (horizontal pairs), hence form the diagonal of the 2 × 2 block at
  those two columns; a block holds at most one positive diagonal (two would be four positives in two columns); so
  |P| = Σ_runs (1 + (r−1)) = k + u, where the block at columns (3,4) never holds a positive diagonal
  ((1,3),(2,4) share {2,3,4}) so it does not matter whether u counts it. k ≤ ⌈(V−4)/2⌉ = b at both parities; A = |P| − |N|.
  ✓ (The inequality is in fact the equality A = k + u − |N|.) **Presentation:** the statement with k, u, |N| is used
  nowhere else in the README — Theorem 21.3 uses only the column injectivity. Either say what it is for (it locates the
  excess over the share: A − b ≤ u − |N| + (k − b) ≤ u − |N|, i.e. every unit above b is a diagonal pair not
  cancelled by a negative) or shorten it to the injectivity statement.
- **Theorem 21.3.** Column 3 holds only (1,3); column 4 holds (1,4) (horizontal) and (2,4) (first-diagonal, triangle
  {2,3,4}); so 3 and 4 are never both used; |P| ≤ V − 5, A ≤ |P|. ✓ Holds for V ≥ 7 (column 4 exists). Sharp at
  V = 7..14 with and without GP: referee B1 ✓, and my own encoder V = 8..12 ✓.
  **ERROR in the formula:** "at even V this is 2b − 1 = b_1 + b_2 + (m − 1)". Rung 1 is e_1 ≤ m − 1, i.e. S_1 ≤
  b_1 + (m − 1) = b + (b − 1) = 2b − 1. The written b_1 + b_2 + (m − 1) = 3b − 2 is a different number (7 vs 5 at V = 10;
  the log's prefix j = 1 at V = 12 is 7 = 4 + 3 = b_1 + (m−1), not 10). **Fix:** "2b − 1 = b_1 + b_2 + (m − 1)" →
  "2b − 1 = b_1 + (m − 1)". (The rung-2 line "3b − 3 = b_1 + b_2 + (m − 2)" is right.)
- **Corollary 21.3a.** "Follow": rows 1–2 = cost of deleting 1, 2 (A1), |·| by χ ↦ −χ. ✓ "**Precede**": the README gives
  no reason. It is true: the relabelling i ↦ −i (mod V) is an automorphism of C(V,4) that keeps every facet sign as
  defined in the fifth/seventh addenda (writing the two edges of {i,i+1,j,j+1} in the reversed cyclic order is an even
  permutation of the four columns, and swapping the two edges is even), hence keeps deg; it maps the vertices V−1, V−2
  to 1, 2 and the last two columns of D_0 to its first two rows (in χ: cell (i,j) ↦ cell (V−j−1, V−i−1), and the sink
  condition at 0 is preserved). So deleting the two preceding vertices costs Σσ over columns V−3, V−2, which is rows 1–2
  of the reflected χ. I also computed the maximum of the last two columns directly: V − 5 for V = 8..12 with GP
  (`ref_checks.out` §7b). **Fix:** after "(or the two that precede it)" add "(by the reflection i ↦ −i, which preserves
  all facet signs and maps the last two columns of D_0 to rows 1–2)".
- Comparison with Lemma A twice: b(V) + b(V−1) = 2b at even V, 2b − 1 at odd V, both = V − 4 (as the fifth addendum §5
  states: a_j ≤ V − 4). V − 5 is one better at both parities. ✓ Add that it is **attained by real maps** at V = 9 and
  10: `map_pairbound_V9_d3` (a_0 = 4 = V − 5) and `map_window3_V10_d5` (a_1 = 5 = V − 5) in the fifth addendum §4. That
  is a stronger sharpness statement than "sharp in the relaxation" and costs one sentence.

### A5. Theorem 21.4 (rung 2), Corollary 21.4a — CONFIRMED WITH FIXES

- **Chain vs code.** States: 3840 six-point sign vectors satisfying the 15 relations (my brute force over 2¹⁵: 3840,
  `ref_checks.out` §4) × β ∈ {±1} = 7680 ✓. Transitions: `p247_chain.py` enumerates, per τ, all 7-point models of the
  35-variable GP CNF with τ as assumptions, blocking the 20 K-signs (908 each, 3 486 720 total) ✓; next state =
  restriction to {0..4,K} relabelled K → J (sorted order unchanged) and β′ = χ(0,4,5,K) ✓; weight = σ of (1,j),(2,j),(3,j)
  read from E with ε = +1 ✓ plus the row-4 term. Row-4 term: by brute force over the five signs (`ref_checks.out` §5)
  max over χ(45JK), χ(05JK) of σ(4,j) is +1 iff (χ(04JK), β, β′) = (+,+,−), else 0 — matches line 50 of the code and the
  README ✓. Start: 7-point models on {0..6} over the 6-point τ₅, cells (1,3),(1,4),(2,4),(1,5),(2,5),(3,5), β₆ = χ(0,4,5,6)
  ✓ (V = 7 is the start alone: 6 cells, Value(0) = 3 = m(7) ✓). "One matrix for every column j ≥ 6" ✓ (only the order
  0 < … < 5 < J < K enters). `p248` is the same max-plus iteration plus the n₀ search ✓.
- **Exactness.** All relations of R(V) lie in one 7-set; consecutive 7-sets share {0..4, j+1}, non-consecutive share
  {0..4}, and agreement on {0..4} follows by chaining; so a sequence of column models agreeing on consecutive 6-sets is
  a model and conversely. Objective: cells of rows 1–3 and their substitutions lie in the column's 7-set; row 4 needs
  {4,5,j,j+1}, {0,5,j,j+1} (column-local, in no 7-set, each in one summand and no relation — maximising over them is
  legitimate) and {0,4,5,j}, {0,4,5,j+1} (state bits; β₆ inside {0..6}, β_{V−1} free). I re-did the referee's count at
  V = 16: 139 distinct 4-sets enter rows 1–4, exactly 27 lie in no family 6-set, all of row 4, of the three shapes
  (`ref_checks.out` §6) ✓. So max over R(V) = Value(V−7) exactly ✓.
- **Certificate and induction.** v_{n+2} = v_n + 3 on all 7680 states at n₀ = 5 (reproduced), v_{n+1} = v_n ⊗ M with M
  fixed, (v + c) ⊗ M = (v ⊗ M) + c, so v_{n+2} = v_n + 3 for all n ≥ 5 and Value(n+2) = Value(n) + 3. Value(5) = 9,
  Value(6) = 11 ⇒ Value(n) = (3n+3)/2 (odd n ≥ 5) and (3n+4)/2 (even n ≥ 6); n = 3 gives 6 = (9+3)/2 directly. ✓
  Even V = n + 7 = 2b + 4 ⇒ n = 2b − 3 ⇒ 3b − 3 ✓; odd V ⇒ (3V−17)/2 = 3b − 4 ✓ (`ref_checks.out` §3).
  **ERROR (small) in the "logically needed" list:** for the **odd**-V claim (3V−17)/2 for odd V ≥ 9, n = 2 (V = 9,
  Value 5) and n = 4 (V = 11, Value 8) are below n₀ and are needed as direct values too; only n = 3 is needed for the
  even case. **Fix:** "Only n = 3, 5, 6 and the certificate are logically needed" → "Only n = 2, 3, 4, 5, 6 and the
  certificate are logically needed (n = 3, 5, 6 for even V)". (The rung-2 referee's §3 has the same slip.)
- Both parities, sharpness: 3b − 3 at V = 10, 12, 14, 16 and 8, 11 at V = 11, 13 under all GP are in the referee's
  `sat_more.log` ✓ (I confirm V = 8..12 with my encoder). The theorem also holds at V = 8 (Value(1) = 3 = 3b − 3); "even
  V ≥ 10" could be "≥ 8" — not an error.
- **ERROR in a count:** "The chain value equals the direct SAT value of R(V) at twelve values of V (7, 8, 9, 10, …, 18,
  20)". The referee's §2 lists V = 10, 12, 14, 16 plus 7, 8, 9, 11, 13, 15, 17, 18, 20: **thirteen** values, and "7, 8, 9,
  10, …, 18, 20" already denotes thirteen. **Fix:** "twelve" → "thirteen". (Also: the referee's zip ships logs only for
  V = 11, 13, 15, 17, 18, 20 (family) and 10..16 (all GP); the §1 table and V = 7, 8, 9 are in the report text only.)
- **Corollary 21.4a.** Rows 1–4 = cost of deleting 1..4 (A1), bounded by the R(V) maximum ✓; "precede" by the same
  reflection as 21.3a (add the parenthesis there too); Lemma A four times: b + b + (b−1) + (b−1) = 4b − 2 (even),
  b + (b−1) + (b−1) + (b−2) = 4b − 4 (odd) ✓. The fairer comparison is Theorem 21.3 applied twice (delete 1,2 then 3,4
  from the map on V − 2 points): (V−5) + (V−7) = 2V − 12 = 4b − 4 (even), 4b − 6 (odd); rung 2 beats that by b − 1,
  resp. b − 2. **Suggested addition:** "(Lemma A four times gives 4b − 2 at even V, 4b − 4 at odd V; Theorem 21.3 twice
  gives 2V − 12 = 4b − 4, resp. 4b − 6.)"

## B. Faithfulness and scope

Every claim traced to a proof in the README, a shipped log, a context README or a referee report, except as noted:

- "open from V = 16 on" ✓ (twentieth §1, eighth §7: exact for V ≤ 15; 16, 17 computed, unreviewed).
- "ε = +1 for every cell at every V (Vandermonde, rung2-REPORT)" ✓ (§4 of that report; re-derived above).
- "(S_V) checked at V = 10, 11, 12" ✓ p230 part 4; "tight with slope −1 at even V" ✓.
- "m(V) = 3, 3, 6, 6, 10, 10" ✓; "m(8) = 3, m(10) = 6" ✓.
- Prefix-law evidence ✓ (V = 10 source to be named, A3); law-point counts ✓ (window to be named); no-GP failure ✓.
- "Sharp in the relaxation at every V = 7..14, with and without GP (reviewer, B1)" ✓ `check2_b1b2.txt`.
- "the reviewer listed the 139 four-sets … exactly 27" ✓ (rung2 §4; re-derived).
- "twelve values of V" ✗ → thirteen (A5).
- "Sharpness under all GP: 10, 12, 14, 16 and 11, 13 (reviewer's SAT)" ✓ `sat_more.log`.
- §5 "rung 2 (every V ≥ 9 …)" ✓ consistent with Theorem 21.4 (and V = 8).
- §5 "The full prefix law (all rungs) is confirmed only at V = 10, 12, 14" ✓.
- §5 "The obvious extension to rung 3 needs an 8-point anchor; our first attempts (finite invariants, Spacer/CHC solving)
  have not succeeded so far." Nothing in the package shows this; it is plausible (rows 1–6 with row 6 treated like row 4
  here needs the state {0, …, 6, J}) and it is stated as an outlook, not a result. Acceptable in §5 as long as it stays
  there; I would add "(not part of this addendum)".
- `referee/README.md`: "fixes used here: corrected hook bound (not used in this write-up), first-diagonal exclusion
  credited to the earlier king-bound review" — the second fix is **not** applied in the README text (A4). Either apply
  it or drop it from the table. "A second, structured proof of rung 2 … was also reviewed and confirmed … not included
  here": fine as a note; nothing in the package supports it, and nothing rests on it.
- Nothing about V = 16 beyond the reviewer's SAT sharpness values; nothing about rung 3 beyond the outlook. ✓

## C. Novelty

- Lemma 21.2 is Lemma 20.1 in χ, and the README says so ✓; the triangle-pair classification is from the twentieth
  addendum / P229 review and must be credited (A4).
- The reduction (Theorem 21.1) is new in publication: the reduction review of 6 Dec confirmed it as "the induction
  remark", but the published twentieth addendum does not contain it. ✓
- The strip lemma, "columns 3 and 4 never both used", Theorem 21.3 and Corollary 21.3a are new; the strip-rung1 referee
  identified exactly this as the new piece. The fifth addendum §5 has a_j ≤ V − 4 ("Lemma A twice"); the README's "one
  better at both parities" is correct (2b vs 2b − 1 at even V, 2b − 1 vs 2b − 2 at odd V), and the fifth addendum's §4
  counterexamples show V − 5 is attained by real maps at V = 9, 10 (A4).
- Rung 2 (Theorem 21.4), its chain and certificate, and Corollary 21.4a are new ✓. Note the overlap in **numbers** with
  the eighth addendum: half-space triples at even V have |deg| ≤ 3b − 2 there (Proposition T1), the depth law asks
  3b − 3, and rung 2 gives 3b − 3 for a *different* operation (deleting four consecutive vertices); the README should
  not be read as closing that gap, and one sentence saying so would prevent the misreading (A3).
- The prefix-law conjecture is new; its deletion form uses the depth-law numbers f_b(j+1) (A3) — say so.

## E. Presentation

- Paragraph 1, "The rows from 2j+1 on are exactly the degree of the smaller map": the rows *sum to* the degree. **Fix:**
  "are exactly the degree" → "sum to exactly the degree".
- §1 "m = number of strips (m = b at even V)": m = ⌈(V−4)/2⌉ = b at **both** parities (the last strip has one row at odd
  V); likewise Σ b_k = T(b) = D(V) at both parities. **Fix:** "(m = b at even V)" → "(m = b at every V; at odd V the last
  strip is the single row V − 4)" and drop "at even V" after "= D(V)".
- §2 "(S_V) is open. It is checked at V = 10, 11, 12": fine; add "(S_12) is thus known, so the induction could start at
  m(12) = 10" (optional).
- §4 "Theorem 21.4 (rung 2; computer-assisted)" — add that `p230`'s sink encoding is one-directional (p → sink,
  sink → n), sound for "Σσ ≥ t", as the rung-2 referee asked; one half-sentence in §6 next to `p230_single_vertex.py`.
- §6 table ✓ (file descriptions and times match). `p247_chain.pkl` "33 MB" ✓ (33.4 MB).
- §7 (AI disclosure). "Each piece was checked in a cold review by a separate AI session (Claude Fable 5.1) that wrote its
  own encoder": true for the strip/rung-1 and rung-2 reviews; the reduction review **re-ran the shipped
  `p230_single_vertex.py`** and wrote `referee_checks.py` only for ε and the insertion steps (its own words, line 3–5).
  **Fix:** "that wrote its own encoder" → "two of which wrote their own encoder (the reduction review re-ran our code and
  checked the deletion identity with its own script)". "the ε = +1 argument and the corrected hook bound are the
  reviewers'": the hook bound does not appear in this write-up. **Fix:** "the ε = +1 argument and the corrected hook
  bound are the reviewers'" → "the ε = +1 argument, the sharpness values under all GP relations, and the 139/27 count of
  §4 are the reviewers'". Dates (6–7 December), model names and the responsibility sentence are consistent with the
  three reports ✓.
- Odd-V remark "as Lemma A predicts" (A2) — unsupported; reword.

## Exact wording fixes (old → new), in README order

1. ¶1: "are exactly the degree of the smaller map" → "sum to exactly the degree of the smaller map".
2. §1: "m = number of strips (m = b at even V). Note Σ_k b_k = T(b) = D(V) at even V." → "m = number of strips (m = b at
   every V; at odd V the last strip is the single row V − 4). Note Σ_k b_k = T(b) = D(V)."
3. §1 end: "(Reviewed: `referee/reduction-P230-REPORT.md`, item B.)" → "(j = 1 reviewed in
   `referee/reduction-P230-REPORT.md`, item B; ε = +1 at every V in `referee/rung2-REPORT.md`, §4.)"
4. §2 Thm 21.1: "and every map on C(V,4) has |deg| ≤ D(V), for every V ≥ 5." → "and every map on C(V,4) has |deg| ≤ D(V)
   for every V ≥ 8 (hence for every V, since V ≤ 15 is known, [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md))."
5. §2 proof: "m(V) ≥ D(V) by the attained values" → "m(V) ≥ D(V) since real maps of degree D(V) exist at every V
   (twentieth addendum, Theorem C and Proposition 20.5) and real maps satisfy the relations".
6. §2: "at odd V it is slack, as Lemma A predicts." → "at odd V it is slack."
7. §2 conjecture: "Evidence: fitted at V = 10, 12" → "Evidence: fitted at V = 10, 12 (`logs/p230_single_vertex.log`, part
   3, and `logs/p234_V12.log`)"; "(2 of 24 law points infeasible at V = 12, 20 of 114 at V = 14)" → "(with e_k ≥ −3: 2 of
   24 law points infeasible at V = 12, 20 of 114 at V = 14)".
8. §3: "Lemma 21.2 (F1, sign form)" → "Lemma 21.2 (fold lemma, sign form)"; replace the four later "F1" by "Lemma 21.2".
9. §3: "and the first-diagonal pairs (k, k+2), (k+1, k+3)." → "and the first-diagonal pairs (k, k+2), (k+1, k+3) (the
   boundary 'diagonals' of the king's graph, twentieth addendum §3)."
10. §3 Thm 21.3: "2b − 1 = b_1 + b_2 + (m − 1)" → "2b − 1 = b_1 + (m − 1)".
11. §3 Cor 21.3a: "(or the two that precede it)" → "(or the two that precede it: the reflection i ↦ −i preserves every
    facet sign and the degree and maps the last two columns of D_0 to rows 1–2)"; after "this is one better at both
    parities.)" add "The bound V − 5 is attained by real maps at V = 9 and V = 10 (`map_pairbound_V9_d3`, a_0 = 4;
    `map_window3_V10_d5`, a_1 = 5; fifth addendum §4)."
12. §4: "at twelve values of V (7, 8, 9, 10, …, 18, 20)" → "at thirteen values of V (7, 8, …, 18, 20)".
13. §4: "Only n = 3, 5, 6 and the certificate are logically needed" → "Only n = 2, 3, 4, 5, 6 and the certificate are
    logically needed (n = 3, 5, 6 for the even-V statement)".
14. §4 Cor 21.4a: "(Lemma A four times gives 4b − 2 at even V, 4b − 4 at odd V.)" → "(Lemma A four times gives 4b − 2 at
    even V, 4b − 4 at odd V; Theorem 21.3 applied twice gives 2V − 12 = 4b − 4, resp. 4b − 6.)"
15. §5 rung-3 line: append "(not part of this addendum)".
16. §7: "that wrote its own encoder" → "two of which wrote their own encoder (the reduction review re-ran our code and
    checked the deletion identity with its own script)"; "the ε = +1 argument and the corrected hook bound are the
    reviewers'" → "the ε = +1 argument, the sharpness values under all GP relations and the 139/27 count of §4 are the
    reviewers'".
17. `referee/README.md`, row 1: either apply "first-diagonal exclusion credited to the earlier king-bound review" (fix 9)
    or delete that clause.
18. Optional: state Theorem 21.1 as m(V) = D(V) for every V ≥ 8 via the row-1 bound (A2), and add the f_b(j+1) remark (A3).

## Numbers reproduced (summary)

All six shipped logs, identical. Own encoder: rows 1–2 max V − 5 (GP and no GP, V = 8..12); last-two-columns max V − 5
(V = 8..12); rows 1–4 max 3, 5, 6, 8, 9 (all GP, V = 8..12); m(V) 3, 6, 6, 10 (V = 8..11); frontier at V = 10, 12 as in
the log; 3840 six-point sign vectors; row-4 rule; 139/27 four-sets at V = 16; triangle-pair classification V = 7..16;
Vandermonde parity V = 7..20; all arithmetic identities of A2–A5.

## What I would do next

1. Apply fixes 10, 12, 13 (the three errors) and 16 (the disclosure) before publishing; the rest are polish.
2. Add the one-line reflection argument (fix 11): it is the only place where a stated claim had no visible proof.
3. Put the real-map sharpness of V − 5 at V = 9, 10 in; it is already in the repository and makes Corollary 21.3a a
   sharp statement about maps, not only about the relaxation. Whether 3b − 3 is attained by real maps (V = 10: is there
   a map with a_{1..4} = 6?) is a cheap search in `n4-two-removal/data` and would do the same for Corollary 21.4a.
