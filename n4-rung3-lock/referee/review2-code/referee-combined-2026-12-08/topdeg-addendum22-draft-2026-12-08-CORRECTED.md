# Addendum 22 (n4-rung3-lock) — DRAFT, corrected in the write-up cold review of 2026-12-08 (combined review, Part A). NOT pushed; needs Bear's go.

Decision (Bear, 09:38 PT, option D): rung 3 is parked; this addendum banks the reviewed part. Folder `n4-rung3-lock/` in
`laughingbear/topological-degree-n3k3`. Content = the reviewed record `topdeg-rung3-lock-closure-2026-12-08.md` (CONFIRMED 12-08) +
referee materials. Nothing unreviewed is stated as a theorem. Statements marked "computed" are SAT computations reproduced by the
write-up referee's own encoder (`referee-combined-2026-12-08.zip`), not theorems.

## README text (corrected draft)

### Addendum 22: two families of rung-3 "lock" words are impossible at every length

Twenty-second addendum to the n = 4 results of this repository; continues the twenty-first
([n4-prefix-law/](../n4-prefix-law/README.md)), whose setting and notation are used: C(V,4), the view from the vertex v = 0, the
staircase D_0 of cells, signed sinks σ, the three-term Grassmann–Plücker (GP) relaxation at one vertex, the prefix law and its rungs.
Found with Claude. Computer-assisted. The certificate was checked in an independent cold review with the reviewer's own encoder, and
this write-up in a second one (`referee/`). Not peer-reviewed.

**Setting.** A cell (i, c) is the facet {i, i+1, c, c+1} of C(V,4), 1 ≤ i, i+2 ≤ c ≤ V−2; its orientation sign is ε = +1. For a sign
assignment χ on the 4-subsets of {0, …, V−1}, σ(i, c) ∈ {−1, 0, 1} is the signed sink of the cell at vertex 0 (Addendum 21, §1). Rung 3
of the prefix law is a statement about rows 1–6. The following terms are new in this addendum.

- The **gain** of a column c ≥ 8 (the columns that meet all six rows) is g(c) = σ(1,c) + … + σ(6,c).
- A **word** w = w₁ … w_n (integers) is **realised** by χ **at the columns c₀, …, c₀+n−1** if g(c₀+k−1) ≥ w_k for k = 1, …, n. Nothing
  is assumed about any other column, in particular nothing about the columns to the left of c₀ ("free left context").
- A **relation system** is a set of 6-subsets of {0, …, V−1}; χ satisfies it if it satisfies the fifteen three-term GP relations of each
  of its 6-sets. A word is **forbidden in a system** (at c₀ and V) if no χ satisfying the system realises it at c₀, …, c₀+n−1. If one
  system is contained in another, a word forbidden in the smaller one is forbidden in the larger one.
- **All GP** is the system of all 6-subsets; every chirotope, and the χ of every real map on C(V,4), satisfies it.
- **F6** (for the columns of a word) is the system of the 6-sets A ∪ {c, c+1}, c = c₀, …, c₀+n−1, with A one of the six "shapes"
  {0,1,2,3}, {0,2,3,4}, {0,3,4,5}, {0,4,5,6}, {0,1,3,5}, {0,1,5,6}. F6 is contained in all GP. (It is also contained in the system we
  used when scoping rung 3, called F3 in our records: all 6-sets whose part outside {0, …, 6} consists of at most two consecutive
  labels. F3 is not used below.)

**Theorem 22.1 (computer-assisted; certificate in `cert/`).** Let t ≥ 0, let each of B₁, …, B_t be one of the two-letter blocks
"1 3" or "2 2", and let w be the word 2 3 B₁ … B_t 3 (n = 2t + 3 letters) or the word 2 3 B₁ … B_t 2 3 (n = 2t + 4 letters). Then w is
forbidden in F6 at every first column c₀ ≥ 8 and every V ≥ c₀ + n + 1. Consequently w is forbidden under all GP relations: no
chirotope on V points, and no real map on C(V,4), has gains ≥ w₁, …, w_n in the columns c₀, …, c₀+n−1.

Not covered: words starting at a column c₀ ≤ 7 (columns with fewer than six rows).

*The certificate.* Consecutive columns c, c+1 of F6 share exactly 24 signs: 18 *interface* signs — χ(T ∪ {c+1}) for the 17
triples T contained in a shape, and χ(0,6,7,c+1) — and the 6 *anchor* signs χ(A) of the shapes, which are the same for every column;
non-consecutive columns share only the anchor signs. So the columns of a word form a chain, and the set of interface states reachable
after a word is computed by composing one column step, which is the same at every column c ≥ 8 (relabelling c → c+1 preserves the
order of all labels involved, and ε = +1). For each of the **64** anchor sign vectors: the states reachable after "2 3"
(**54,630** in all, 126–3,030 per vector) are closed up under the two block steps "1 3" and "2 2"; the closure C is finite
(**308–7,821** states per vector, **109,434** in all, at most 8 rounds), contains the start states, is mapped into itself by both
block steps, and no state of C can be followed by a column of gain ≥ 3, nor by two columns of gains ≥ 2, ≥ 3. By induction on t every
state reachable after 2 3 B₁ … B_t lies in C, which proves the theorem (t = 0 included). `cert/p287g_VERIFY.json` records the check for
the 64 vectors; the reviewer recomputed the start states and all successor maps with an independent encoder (64/64).

**Lemma 22.2 (reversal symmetry; found by the reviewer).** Fix the columns c₀, …, c₀+n−1 of a word and let π reverse the labels
c₀, …, c₀+n (π(x) = 2c₀ + n − x) and fix every other label. Put Φ(χ)(a,b,c,d) = −χ(πa, πb, πc, πd) (χ taken as an alternating function
of ordered 4-tuples). Then Φ maps the three-term GP relations of a 6-set S onto those of π(S); it maps the F6 sets of column c onto
those of column π(c+1); and the signed sink of the cell (i, c) for Φ(χ) equals the signed sink of the cell (i, π(c+1)) for χ. Hence χ
realises w if and only if Φ(χ) realises the reversed word at the same columns, both in F6 and under all GP; the anchor signs are
negated. So forbidden words are closed under reversal in both systems, and the mirror families

  3 B̃₁ … B̃_t 3 2  and  3 2 B̃₁ … B̃_t 3 2,  each B̃_k one of the blocks "3 1" or "2 2",

are forbidden in F6 under the same conditions (c₀ ≥ 8, V ≥ c₀ + n + 1), hence under all GP. This was also checked directly by a second
closure computed from the right (phase `mirror` of the script, `cert/p287g_MIRROR.json`: 64/64, the same sizes); the mirror closure of
an anchor vector is the bitwise complement of the forward closure of the complementary vector, as Φ predicts.

**What the theorem says about chirotopes, and what it does not.** F6 is a relaxation: it admits sign assignments that no chirotope
has, and the "lock" is a feature of the relaxation. In F6 three consecutive columns can gain 8 (the word 3 2 3 is realised), and
k consecutive columns can gain 3, 6, 8, 10, 12, 14, 16 for k = 1, …, 7 (computed). Under all GP the maxima are smaller at odd k:
3, 6, 7, 10, 11, 14, 15, 18, 19 for k = 1, …, 9 (computed at first column 8 and V = 9 + k; by restricting a chirotope to the labels
involved, the same bounds hold at every first column ≥ 8 and every larger V), which is
L₃(k) = 3⌊(k+2)/2⌋ + ⌊(k−1)/2⌋ on that range; whether L₃(k) bounds k consecutive columns for every k is open. Every word of
Theorem 22.1 has a window whose letters sum to one more than L₃ of the window's length: the word 2 3 B₁ … B_t 3 itself (4t + 8 against
L₃(2t+3) = 4t + 7), and in 2 3 B₁ … B_t 2 3 the tail 3 (2 2)^s 2 3, where s is the number of blocks "2 2" at the end of B₁ … B_t
(4s + 8 against L₃(2s+3) = 4s + 7). Therefore:

- the words that have such a window of length at most 9 (first family: t ≤ 3; second family: s ≤ 3, in particular every word whose
  last block is "1 3", which ends in 3 2 3) are already excluded, for chirotopes, by the computed maxima above, which F6 does not see;
- for the other words (first family: t ≥ 4; second family: s ≥ 4) the theorem is, for chirotopes, a proved special case of the
  conjectural bound L₃ at odd lengths ≥ 11: these particular words of sum L₃ + 1 are impossible at every length. It does not prove
  L₃(k) for any k, because other words with the same sum are not covered.

**Why it matters.** Addendum 21 proved rungs 1 and 2 of the prefix law and left rung 3 open; the prefix law with all its rungs is
confirmed there at V = 10, 12, 14, and rung 3 alone (rows 1–6 gain at most 4b − 6 at even V) is in addition computed at V = 16 and
V = 18 (maxima 18 and 22, by the write-up reviewer). Rung 2 was proved by a transfer chain whose state consists of 16 signs (the chirotope of six
points and one more sign; Addendum 21, Theorem 21.4). The corresponding state for rung 3 has C(8,4) + 1 = 71 signs, and our attempts to
find a finite invariant on it have not succeeded (Addendum 21, §5). Theorem 22.1 shows that a different route works for one family of
statements: restrict to very few relations (six shapes per column, found by a greedy search; this is how F6 was chosen and is not part
of the proof), which shrinks the state to 18 signs plus 6 constant ones, and compute the reachable set explicitly.

**What is not claimed.**
- Not rung 3: rows 1–6 ≤ 4b − 6 at even V remains verified only at V = 10, 12, 14, 16, 18.
- Not the bound L₃(k) on k consecutive columns, for any k ≥ 3 beyond the computations quoted above.
- Nothing about words starting at columns ≤ 7.
- F6 is not strong enough for rung 3-type bounds on its own: it allows gain 8 on three consecutive columns, where all GP allows 7.

**Files.**

| Path | What it is |
|---|---|
| `cert/p287g_closure.py` | phases `start`, `close`, `verify`, `mirror` |
| `cert/p226_cyclic_colouring.py`, `cert/p229_edge_king.py`, `cert/p230_single_vertex.py`, `cert/p241_243.py` | helpers (facets, orientation, GP clauses, sink literals) |
| `cert/p287g_closures.tgz` | the 64 forward and 64 mirror closures and the two start-state files (pickles) |
| `cert/p287g_VERIFY.json`, `cert/p287g_MIRROR.json` | the complete records of the 64 + 64 certificates |
| `cert/p287g_start.log`, `cert/p287g_close_all.log` | logs of the original run |
| `referee/` | the two cold-review reports, the reviewers' encoders (`ref_f6.py`; `ref_enc.py`, `a_checks.py`, `a_rung3_direct.py`) and logs |
| `CLAIMS.md`, `SHA256SUMS` | the statements above, and checksums |

```
pip install python-sat networkx
cd cert && tar xzf p287g_closures.tgz
mv p287g_VERIFY.json p287g_VERIFY.packaged.json      # verify skips every anchor vector already present in p287g_VERIFY.json
python3 p287g_closure.py verify                       # about 20-25 min; writes p287g_VERIFY.json; compare with the packaged file
```

**How this was done.** Found with Claude (Anthropic) on 7–8 December 2026. The certificate was checked in a cold review by a separate
AI session with its own encoder, which also found the reversal symmetry and the sharp ranges; this write-up was checked in a further
review that re-ran `verify` (identical output) and recomputed the quoted maxima. The reports are in `referee/`. The author directed
the work, checked the results and takes responsibility for the content.

## Before pushing (updated by the write-up review)
1. Make the folder runnable: `cert/p241_243.py` imports `p238b_e2p` and `p240_cross_pairs`, which are not in `cert/` — as packaged,
   `p287g_closure.py` stops with ModuleNotFoundError. Either add the two modules or delete the two import lines (and the P241–P243
   main block that uses them) from the shipped copy. `p245d_anchor_tail.py` is not imported by the certificate script and has the same
   missing imports: drop it.
2. Remove from `p287g_closures.tgz` the 52 stray intermediate files `p287g_close_<timestamp>.json`, or say they are there.
3. Drop `p287g_RESULTS.json` (covers 52 of the 64 vectors, superseded by `p287g_VERIFY.json`) or label it so.
4. Create `referee/` (first report `REPORT-coldreview-lock-closure-2026-12-08.md` + `referee-lockclosure-2026-12-08.zip` contents;
   this review's report + `referee-combined-2026-12-08.zip` contents), `CLAIMS.md`, `SHA256SUMS`.
5. Bear's go; commit author Laughing Bear; INDEX row; tweet draft with the raw numbers first, e.g. "64 anchor vectors, 54,630 start
   states, 109,434 closure states: two families of rung-3 lock words are impossible at every length (proved in a six-shape
   relaxation, so for every chirotope)"; "Found with Claude"; repo link. Do not write "the rung-3 lock holds" without the
   qualification, and do not write "rung 3".
