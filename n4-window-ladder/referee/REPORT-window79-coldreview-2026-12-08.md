# Cold referee report: window79 (rung-3 windows of 7, 8, 9 columns: L3 = 15, 18, 19), 2026-12-08

Package: `window79-review-2026-12-08.zip`, unpacked clean. Claims C1–C3: in the Addendum 23 window system (F_R + two sets, R = 6), windows of
7, 8, 9 columns gain at most 15, 18, 19, and these values are attained.

**Verdicts: (a) CONFIRMED, (b) CONFIRMED (with a README wording fix), (c) CONFIRMED, (d) CONFIRMED, (e) CONFIRMED.**
Nothing is refuted. The README overstates in six places (section R). One finding goes beyond the claims and strengthens them: the
attaining values are reached even when every three-term GP relation on the whole point set is imposed (section E).

Tools: Python 3.12, python-sat 1.9.dev26 (only to rerun the package's own scripts), drat-trim built at the pinned commit 2e3b2dc,
Kissat 4.0.4 (github.com/arminbiere/kissat, commit 8af8e56) built from source. My own encoder and checkers do not import anything from the package.

## (a) Residual words: CONFIRMED
`a_residual.py`: a depth-first enumeration with each column gain in −6..6 (a column has six cells). A word is kept if every window
of length k < K satisfies sum ≤ B[k]. B is the published Thm 23.5 table (3, 6, 7, 10, 11, 14), plus L(7) = 15 at K = 8 and also
L(8) = 18 at K = 9. Each count was run with and without the Thm 23.2 filter.

| K | target | residual (−6..6) | with a negative letter | with Thm 23.2 filter | controls (sum = L) in −6..6 | in 0..3 |
|---|---|---|---|---|---|---|
| 7 | ≥ 16 | **21** | 0 | 21 | 148 | 142 |
| 8 | ≥ 19 | **0** | 0 | 0 | 27 | 27 |
| 9 | ≥ 20 | **49** | 0 | 49 | 673 | 646 |

- The residual sets are identical to the package's sets: the 21 and 49 words of the DRAT logs and `p310_K9_hi.json`. The 0..3 controls are identical to
  `p308_direct_sum15.json`, `p310_K8_eq.json` and `p310_K9_eq.json`.
- Hand check that negative letters cannot survive. A letter x < 0 at position i splits the rest into windows of lengths a + b = K − 1, so the sum is at most
  L(a) + L(b) + x. For K = 7: max over a + b = 6 of L(a) + L(b) is 16, at (2, 4) and (4, 2), so the sum is at most 15. For K = 9: max over a + b = 8 is 20, at (2, 6), (4, 4) and (6, 2), so the sum is at most 19.
- The Thm 23.2 filter is redundant: "3 3 x" or "x 3 3" with x ≥ 2 already violates L(3) = 7. So it does not matter whether the published
  theorem covers both neighbours or only the next column.

## (b) Encodings state exactly the system with exact gains: CONFIRMED
By reading the code:
- `labelled(6, [None]*k, {})` has no fixed columns and an empty `part`. It emits only the three-term relations: for every 6-set of
  `sixes_of(R, c, True)`, every σ, and the 16 forbidden sign combinations of (χ(stab)χ(stcd), −χ(stac)χ(stbd), χ(stad)χ(stbc)).
- B: `sp ↔ (G ∧ no sub)` and `sn ↔ (¬G ∧ all subs)` are full equivalences, and sz is exactly-one with them. For each column there is one clause
  per state row in {+,−,0}^6 whose gain is not w[c]. Since the states are exhaustive and exclusive, this is exactly "gain = w[c]".
- A: the same `labelled` clauses and the same sp/sn equivalence lines, plus a totalizer `equals(sp_1..6, ¬sn_1..6; g + 6)`. Because
  #sp + (6 − #sn) = gain + 6, this is exact gain.

Mechanically (`b_audit_cnf.py`, all 70 shipped CNFs): the χ-only clauses **equal** the set I compute from the definition in the review package
(every 6-subset of {0..R} ∪ {c, c+1}, plus {0,1,R,R+1,c,c+1} and {0,R−1,R,R+1,c,c+1}, over every column pair of the window). There are no extra
or missing clauses and no duplicates: 104,160 clauses at k = 7 and 132,000 at k = 9. A brute-force check over 2^8 assignments shows that every cell's state clauses admit exactly
sp = +sink, sn = −sink, sz = neither. Each column's row clauses forbid exactly the 3^6 rows of the wrong gain. Every clause of every file is
accounted for: **70/70 pass**. In addition, `p308_indep.build` regenerated from a clean copy gives CNFs **byte-identical** to all 70 shipped CNFs.
Encoding A rerun on all 70 residual words (the k = 7 results are not in `results/`): **70/70 UNSAT**.

The fix is under R2: the README's verbal definition of F_R is wrong, but the code is right.

## (c) Proofs: CONFIRMED
- Manifests: `sha256sum -c` gives 42/42 for w21 and 98/98 for w9. Each of the 70 words has a CNF and a DRAT file.
- drat-trim 2e3b2dc: **70/70 `s VERIFIED`, exit 0**, slowest check 1.2 s (`logs/drat_w21.log`, `logs/drat_w9.log`).
- Mutation tests (`c_mutation.sh`, `logs/c_mutation.log`):
  - M1: an UNSAT proof applied to the encoding-B CNF of a SAT control word (2313133→1313133, 2322223→1322223,
    3213133→2213133) is **rejected, 3/3**. This is the decisive test, because a satisfiable CNF has no refutation.
  - M3: a proof truncated to half is **rejected, 3/3**.
  - M4b: one literal flipped in a lemma of the drat-trim core proof (`-l`), at 10/20/30/50/80 % of the proof, is **rejected, 15/15**.
    (Unmodified core-lemma proofs verify, 3/3.)
  - Accepted but harmless: one literal flipped in the last lemma of the full proof (M4, 3/3 accepted), because that lemma is outside the core
    and backward checking skips it. One core clause deleted from the CNF (M2) was accepted for 3222223 and rejected for 2313133 and 3313133. An accepted
    M2 only means the weaker formula is also UNSAT, which implies the original is UNSAT. Neither acceptance bears on soundness.
  - M5 (for information): the proof of 2313133 is rejected on the CNF of 2313223.

## (d) Own encoder, own solver: CONFIRMED
`my_encoder.py` is written from the review package's definitions:
- One variable per sorted 4-set, numbered in reverse-lexicographic order. The permutation sign comes from an explicit bubble sort.
- Each relation is encoded with three auxiliary "P_i = +1" variables (XNOR/XOR) and the clauses (e1∨e2∨e3) ∧ (¬e1∨¬e2∨¬e3). This is a different
  CNF from the package's 16 direct clauses.
- +/− sinks are encoded by equivalences.
- The exact gain is a one-hot running-net automaton per column, not a cardinality library and not a forbidden-row table.

The solver is Kissat 4.0.4, which writes text DRAT, and every proof is checked by drat-trim. SAT models are checked by `model_check.py` directly against the
definition, without the CNF.
- Sanity facts reproduced: one column ≤ 3 ("4" UNSAT); "34" UNSAT; "332" UNSAT and "331" SAT; 33(−2)33 SAT and 33(−1)33 UNSAT. The last pair is the
  census correction from the earlier combined review.
- **All 70 residual words UNSAT, with 70/70 Kissat DRAT proofs `s VERIFIED`** (`logs/d_hi.jsonl`). Sizes: 21,777 vars and 92,491 clauses at k = 7.
  The proofs are not shipped (≈160 MB). They can be regenerated deterministically with `solve_words.py`, and their hashes are in `logs/own_proofs_hi_MANIFEST.sha256`.
- Controls (`logs/d_ctl.jsonl`, 302 words):
  - all 148 words of sum 15 at k = 7 (incl. 6 with a negative letter): 116 SAT, 32 UNSAT;
  - all 27 words of sum 18 at k = 8: 27 SAT;
  - 127 words of sum 19 at k = 9 (100 drawn at random, seed 20261208, from the 646 in 0..3, plus all 27 with a negative letter): 77 SAT, 50 UNSAT.
  - **0 disagreements with encoding A** on the 269 words both ran. **All 220 SAT models pass the solver-free check. All 82 UNSAT controls have verified DRAT proofs.**
    Every control with a negative letter is UNSAT.

## (e) Arithmetic step C2 and the role of the controls: CONFIRMED
- C2: an 8-window splits into a 7-window and a 1-window, so L(8) ≤ L(7) + L(1) = 15 + 3 = 18. This is consistent with the enumeration, which finds 0 words of sum ≥ 19 even
  with negative letters. The script reproduces "K=8 hi: words 0". C2 depends on C1, and C3's residual list depends on C1 and C2 (it uses L(7) and L(8)). The
  chain is sound because C1 is certified.
- Controls: only the SAT controls matter for the claims. A single realised word of sum L at each k gives attainment, and SAT is a *checkable*
  witness. The UNSAT controls play no logical role; they only show that not every arithmetically allowed word is realised. Attainment was checked
  solver-free for 116 + 27 + 77 words.
- **Stronger than claimed (section E):** for 3313131 and 1313133 (sum 15), 31313133 (sum 18) and 313213132 (sum 19), I imposed **every three-term
  GP relation on every 6-subset of the whole point set**: 120,120 / 185,640 / 278,460 relations. All four are SAT (`e_allgp.py`). The witnesses are in
  `witnesses/` and are checked by `verify_witnesses.py` with plain Python: 0 violations, gains as stated. So 15, 18, 19 are attained by uniform
  rank-4 chirotopes, not only in the relaxation. **Not shown:** realisability by actual point configurations. Uniform chirotopes on 16–18 points need not be realisable.

## R. Where the README overstates or misstates
1. **"two independent encodings"**: A and B share `labelled()`, i.e. the relations and the cell variables, and share the sp/sn equivalence lines verbatim.
   They are independent only in the gain constraint and the solver. My encoder supplies the missing independence.
2. **F_R is described as "every 6-subset of {0..R+1} with two consecutive column vertices"**. The code, and the definition fixed in the earlier review, use every
   6-subset of **{0..R} ∪ {c, c+1}**. That includes 6-sets with no column vertex or with one, and excludes R+1 except in the two shape sets. The code is
   right and the sentence is wrong.
3. **"(also with −6..3)"** in C1: no shipped script enumerates negative letters (`p308_words7.py` uses range(4)). The statement is true (section a),
   but it is not shown by the package.
4. **"all 142 … of sum 15"** and **"646 words of sum 19"** are counts within 0..3. With negative letters the counts are 148 and 673; the extra words are all UNSAT.
5. **"Theorem 23.2: … both neighbours ≤ 1"**: check this against the published wording, which per the project index says "the next column". This has no effect
   on the results, because the filter is implied by L(3) = 7.
6. **"Even windows are free … only odd windows need computation"**: this holds for the *upper* bound only. Equality at even k still needs a witness, as was done for k = 8.

Minor points: the k = 7 encoding-A results (sum ≥ 16) are not in `results/` (I reran them). `p310_ladder.py` also writes into `p308/`, so that directory must exist.

## Files
`a_residual.py`, `b_audit_cnf.py`, `c_mutation.sh`, `run_drat.sh`, `my_encoder.py`, `model_check.py`, `solve_words.py`, `e_allgp.py`,
`verify_witnesses.py`; `logs/` (every run above); `witnesses/` (four all-GP witnesses).
Reproduce: `python3 a_residual.py`, `python3 b_audit_cnf.py <w21 dir> <w9 dir>`, `bash c_mutation.sh`,
`python3 solve_words.py OUT LOG <words>`, `python3 e_allgp.py OUT <words>`, `python3 verify_witnesses.py witnesses/*.json`. Paths to kissat and drat-trim are set at the top of the scripts.
