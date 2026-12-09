# n = 4, third rung: the window law for windows of seven, eight and nine columns (2026-12-08)

Twenty-fourth addendum to the n = 4 results of this repository. It continues the twenty-third ([n4-window-law/](../n4-window-law/README.md)),
whose setting, notation and relation system G₃ are used unchanged: rung 3 (rows 1, …, 6 of the staircase), signed sinks σ, the gain of a
column, windows of consecutive columns. Found with Claude. Theorem 24.1 is computer-assisted. The certificates were checked in an
independent cold review in a fresh session, with the reviewer's own encoder, own SAT solver and own proof checks (`referee/`). Not
peer-reviewed.

**In one paragraph.** Addendum 23 proved that at the third rung k consecutive columns gain at most 3, 6, 7, 10, 11, 14 for k = 1, …, 6.
Here we prove the next three values: **15, 18 and 19 for k = 7, 8, 9**, and we show they are attained under every Grassmann–Plücker
relation on the whole point set. The proof refutes a short, explicit list of "residual" gain words (21 for k = 7, none for k = 8,
49 for k = 9), each by a SAT certificate in DRAT form checked by drat-trim. The values continue the pattern +3, +1, +3, +1, … of the
conjectured uniform middle law L_j(k) = j⌊(k+2)/2⌋ + ⌊(k−1)/2⌋, which at j = 3 gives 3, 6, 7, 10, 11, 14, 15, 18, 19.

## 1. Statement

Write L₃(k) for the largest total gain of k consecutive columns c₀, …, c₀+k−1 (c₀ ≥ 8, V ≥ c₀ + k + 1) over all sign assignments
satisfying G₃ (Addendum 23, §1: for each column c of the window, the three-term GP relations of every 6-subset of {0, 1, …, 6} ∪ {c, c+1},
and of the two last-row sets {0, 1, 6, 7, c, c+1} and {0, 5, 6, 7, c, c+1}).

**Theorem 24.1 (computer-assisted).** L₃(7) = 15, L₃(8) = 18, L₃(9) = 19. The upper bounds hold in G₃, hence for every chirotope and
every real map on C(V,4). The values are attained by sign assignments satisfying every three-term GP relation on every 6-subset of the
whole point set (uniform rank-4 chirotopes on 16, 17 and 18 points); whether they are attained by actual point configurations is not shown.

So the published table of Theorem 23.5 extends to

| k | 1 | 2 | 3 | 4 | 5 | 6 | **7** | **8** | **9** |
|---|---|---|---|---|---|---|---|---|---|
| L₃(k) | 3 | 6 | 7 | 10 | 11 | 14 | **15** | **18** | **19** |

## 2. Reduction to residual words (arithmetic)

A gain word of length K is a sequence of column gains. Every column gains at most 3 (Lemma 23.1), and at least −6 (six cells). Any word
realised by a window of K columns has every proper sub-window obeying the bounds already proved. Call a word of length K **residual** if
its sum exceeds the claimed bound while every window of length k < K obeys L₃(k).

- **K = 7** (bounds k ≤ 6 from Theorem 23.5; claim ≤ 15): exactly **21** residual words, all with letters in 0..3: twenty of sum 16
  and one of sum 17 (3 3 1 3 1 3 3). Negative letters cannot occur: a letter x < 0 leaves two windows of lengths a + b = 6 whose bounds sum to
  at most 16 (at (2, 4) or (4, 2)), so the total is at most 15.
- **K = 8** (claim ≤ 18): **none**, because L₃(8) ≤ L₃(7) + L₃(1) = 15 + 3 = 18. This step needs no solver.
- **K = 9** (bounds k ≤ 8; claim ≤ 19): exactly **49** residual words, all in 0..3 (by the same argument: a + b = 8 gives at most 20).

The filter "two full columns leave at most one unit" (Theorem 23.2) removes nothing here: it is already implied by L₃(3) = 7.
The counts were obtained by enumeration (`code/p308_words7.py`, `code/p310_ladder.py`, letters 0..3) and confirmed independently by
the referee with letters in −6..6 (`referee/a_residual.py`, the same 21 / 0 / 49 words).

Note on even windows: the step L(2m) ≤ L(2m−1) + 3 gives every even window's *upper bound* for free; equality at even k still needs a
witness (§4).

## 3. Each residual word is impossible (certificates)

For each residual word w, the CNF states: the relations of G₃ on the K columns, the sink definitions (each cell is a positive sink, a
negative sink or neither, by equivalences), and **column c gains exactly w_c** for every c. It is unsatisfiable for all 70 words.

- **Encoding B** (`code/p308_indep.py`): exact gain by one clause per wrong row of cell states (3⁶ rows per column), no cardinality
  library; solved by Glucose 4 with DRAT output. **70/70 proofs `s VERIFIED` by drat-trim** (commit 2e3b2dc); the CNFs and proofs are in
  `cert/` with SHA-256 manifests.
- **Encoding A** (`code/p308_direct.py`): the same relation and sink clauses, exact gain by a totalizer; CaDiCaL 1.5.3: 70/70 UNSAT.
  A and B share the relation and sink clauses, so they are independent only in the gain constraint and the solver.
- **Referee's encoding** (`referee/my_encoder.py`), written from the definitions with no code of ours: different variable order, an
  auxiliary-variable encoding of each relation, a running-net automaton for the gains; solved by Kissat 4.0.4: **70/70 UNSAT with 70/70
  DRAT proofs verified by drat-trim**. The referee also audited all 70 of our CNFs clause by clause against the definition of G₃ (no
  missing, extra or duplicate clauses) and regenerated them byte-identically.
- Mutation tests (ours and the referee's): a proof applied to the CNF of a satisfiable control word, a truncated proof and proofs with a
  flipped literal in a core lemma were all rejected.

## 4. The bounds are attained

Controls (words whose sum equals the bound and that pass the arithmetic): at k = 7, 116 of the 142 words in 0..3 are realised in G₃; at
k = 8, all 27; at k = 9, 452 of 646 (encoding A; encoding B and the referee's encoder agree with A on every word they ran, and the referee checked all 220 of
his satisfying assignments against the definition without the CNF). Stronger: the referee found four witnesses, for the words 3313131 and 1313133
(sum 15), 31313133 (sum 18) and 313213132 (sum 19), that satisfy **every** three-term GP relation on every 6-subset of the whole point set
(120,120 / 185,640 / 278,460 relations). They are in `referee/witnesses/` and were checked twice without a solver: by the referee's
`verify_witnesses.py` and by our `check/mycheck_witness.py` (built on this repository's own clause generator): 0 violated relations,
gains as stated.

## 5. What is not shown

- **Not all k.** Theorem 24.1 is three more rungs of a ladder, not the law for every window length. By the two-register theorem of the
  combined review (record P294), the window law is not generated by forbidden words of any bounded length (the words 3 3 (1 3)^r 3 are
  minimal forbidden words of unbounded length), so no finite list of windows implies it; a proof for every k needs a potential carried
  along the columns, as the seven-sign potential did for rung 2.
- **Realisability.** The attaining witnesses are uniform chirotopes; uniform chirotopes on 16–18 points need not be realisable.
- **Other rungs.** Only j = 3 is treated here.

## 6. Method note

The certificates of Addendum 23 (lazy covers with failed-literal proofs) did not scale to seven columns: the cover stalled on the word
3 2 2 2 2 2 3, because every refutation needs all seven columns at once (19 of the 21 residual words have no proper sub-window
that is already contradictory). A direct SAT test per residual word with exact gains, with a DRAT proof, takes under two seconds per word.

## Files

- `code/`: `p308_words7.py`, `p310_ladder.py` (residual words, encoding A, controls), `p308_direct.py` (encoding A), `p308_indep.py`
  (encoding B + DRAT), `p308_batch.py`, and the relation generator they import (`p307_lazy.py` and its helpers, unchanged from Addendum 23).
- `cert/`: `p308_w21_cnf_drat.tar.gz` (k = 7) and `p310_w9_cnf_drat.tar.gz` (k = 9), each with a SHA-256 manifest.
- `logs/`: solver and drat-trim logs, control results (`p308_direct_sum15.json`, `p310_K8_eq.json`, `p310_K9_eq.json`, `p310_K9_hi.json`).
- `check/mycheck_witness.py`: solver-free check of the all-GP witnesses.
- `referee/`: the cold-review report and the referee's code, logs and witnesses.

Reproduce: `python3 code/p308_words7.py`; `mkdir p308 && python3 code/p310_ladder.py 9 hi 600`; unpack a tarball, check its manifest,
and run `drat-trim wW.cnf wW.drat` on each pair.
