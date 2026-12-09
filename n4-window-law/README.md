# n = 4: after two full columns the next column carries at most one unit, at every rung; and the third rung's window law for up to six columns (2026-12-08)

Twenty-third addendum to the n = 4 results of this repository; it continues the twenty-first and twenty-second
([n4-prefix-law/](../n4-prefix-law/README.md), [n4-rung3-lock/](../n4-rung3-lock/README.md)), whose setting and notation are used:
C(V,4), the view from the vertex v = 0, the staircase of cells, signed sinks σ, the three-term Grassmann–Plücker (GP) relations, the
prefix law and its rungs, gains of columns and words. Found with Claude. Theorems 23.2 and 23.5 are computer-assisted. The results
and their certificates were checked in an independent cold review in a fresh session, with the reviewer's own checker, own SAT encoding
and own encoder (`referee/`), and this write-up in a second one. Not peer-reviewed.

**In one paragraph.** Rung j of the prefix law is about rows 1, …, 2j of the staircase. A column of those rows can gain at most j; we
call it *full* if it gains j. We prove, at every rung, that two full columns in a row leave at most one unit for the next column
(Theorem 23.2): its positive sinks are separated by negative ones. The proof is short by hand away from the last row and an induction
along the rows at the last row, whose step is an eight-line chain checked by machine and transferred to every rung by an order-type
lemma. At the third rung we prove the window law for windows of up to six columns: k consecutive columns gain at most 3, 6, 7, 10, 11,
14 for k = 1, …, 6 (Theorem 23.5). The proof object is a list of 1,840 refuted sink patterns, each with a short propagation proof,
checked by a solver-free checker (ours and, independently, the reviewer's). These values are attained under all GP relations, so they
are exact there.

## 1. Setting

As in Addendum 21, §1: a cell (i, c) is the facet {i, i+1, c, c+1} of C(V,4), 1 ≤ i, i+2 ≤ c ≤ V−2, with orientation sign ε = +1; for a
sign assignment χ on the 4-subsets of {0, …, V−1} (extended to ordered 4-tuples by the sign of the sorting permutation), the cell is a
sink of 0 if replacing any one entry by 0 flips the sign, and then σ(i, c) = χ(i, i+1, c, c+1), otherwise σ(i, c) = 0. Written out
(the referee's §1), (i, c) is a **positive sink** iff

  χ(0,i,i+1,c) = +1, χ(0,i,i+1,c+1) = −1, χ(i,i+1,c,c+1) = +1, χ(0,i+1,c,c+1) = −1, χ(0,i,c,c+1) = +1,

and a **negative sink** iff all five signs are the opposite ones.

Fix a rung j ≥ 2 and write R = 2j. A column c ≥ R+2 meets all rows 1, …, R; its **gain** is g(c) = σ(1,c) + … + σ(R,c). The column is
**full** if g(c) = j. A window is a run of consecutive columns c₀, c₀+1, …, c₀+k−1 with c₀ ≥ R+2 and V ≥ c₀ + k + 1.

**The relation system G_j.** For the columns c of a window: the three-term GP relations of every 6-subset of {0, 1, …, R} ∪ {c, c+1}, and
of the two sets {0, 1, R, R+1, c, c+1} and {0, R−1, R, R+1, c, c+1} (the "last-row sets" of our records). G_j is contained in all GP,
so a bound proved in G_j holds for every chirotope and for every real map on C(V,4). (At j = 3, G₃ contains the relaxation F6 of
Addendum 22.) A three-term relation with contraction pair (s, t) on a < b < c < d says that the three numbers
χ(s,t,a,b)χ(s,t,c,d), −χ(s,t,a,c)χ(s,t,b,d), χ(s,t,a,d)χ(s,t,b,c) are not all equal.

## 2. Full columns (by hand, every rung)

**Lemma 23.1.** In any column c ≥ R+2:
(a) two adjacent rows r, r+1 are not both positive sinks (the first forces χ(0,r+1,c,c+1) = −1, the second +1);
(b) a row r is not a positive sink of two consecutive columns c, c+1 (column c forces χ(0,r,r+1,c+1) = −1, column c+1 forces +1);
(c) hence g(c) ≤ j, and a full column has exactly j positive sinks, pairwise non-adjacent, and no negative sink. Its sink rows are one
of j+1 patterns, numbered by g = 0, …, j: rows 1, 3, …, 2g−1, 2g+2, 2g+4, …, 2j. (Writing the rows as r₁ < … < r_j and
d_t = r_t − (2t−1), the sequence d is non-decreasing with values in {0, 1}; g is the number of zeros.) Pattern g = 0 (the even rows)
is called **A**, pattern g = j (the odd rows) **B**;
(d) two consecutive full columns are A, B or B, A (by (b) their sink sets are disjoint, and only A and B are disjoint).
In a full column every row outside its pattern is a sink of neither sign. ∎

## 3. Theorem 23.2: after two full columns, at most one unit (every rung)

**Theorem 23.2 (every j ≥ 2; computer-assisted at one step, see §3.4).** In G_j for the three columns c, c+1, c+2 (c ≥ 2j+2,
V ≥ c+4): if g(c) = g(c+1) = j, then g(c+2) ≤ 1. Consequently no chirotope, and no real map on C(V,4), has gains j, j, 2 (or more) in
three consecutive columns c ≥ 2j+2 of rows 1, …, 2j.

Write c₀ = c, c₁ = c+1, c₂ = c+2, c₃ = c+3. By Lemma 23.1(d) the columns c₀, c₁ are A, B or B, A, and by 23.1(b) the positive sinks of
c₂ lie in the rows of c₀'s pattern: even rows in order **A B**, odd rows in order **B A**. Theorem 23.2 follows from

**Lemma 23.3 (gap lemma).** If c₀, c₁ are full and rows i < i′ are positive sinks of c₂, then row i+1 or row i′−1 is a negative sink of c₂.

*Lemma 23.3 ⇒ Theorem 23.2.* Between two consecutive positive sinks of c₂ there is a negative sink (row i+1 or i′−1 lies strictly
between them), and different consecutive pairs give disjoint intervals. So #(positive) ≤ #(negative) + 1, i.e. g(c₂) ≤ 1. ∎

We prove Lemma 23.3 in order A B; order B A is treated at the end of each step. Suppose rows i+1 and i′−1 are not negative sinks of c₂.
Write **[x, y] := χ(0, c₂, x, y)** (this sign is the orientation of x, y in the rank-2 picture around {0, c₂}).

### 3.1 Signs read off the sinks
From column c₁ (order A B: positive sinks at the odd rows r): [r, c₁] = +, [r+1, c₁] = −, [r, r+1] = −. From a positive sink of c₂ at
row i: [i, c₃] = −, [i+1, c₃] = +, [i, i+1] = +. (In order B A, c₁ = A has its sinks at the even rows; the same equations hold with
"odd" and "even" exchanged.)

### 3.2 Two local steps (six relations each)
- **(a)** If row i is a positive sink of c₂ and row i+1 is not a negative sink of c₂, then [i+2, c₃] = +, i.e. χ(0,i+2,c₂,c₃) = −1.
  Valid in order A B for every even i ≤ 2j−2, in order B A for every odd i with 3 ≤ i ≤ 2j−3.
- **(b)** If row i′ is a positive sink of c₂ and row i′−1 is not a negative sink of c₂, then [i′−1, c₃] = −, i.e. χ(0,i′−1,c₂,c₃) = +1.
  Valid in order A B for every even i′ with 4 ≤ i′ ≤ 2j−2, in order B A for every odd i′ ≥ 3.

Each is a chain of unit propagation through the six relations of the 6-sets {0, m−1, m, m+1, c, c+1} (c = c₀, c₁, c₂) with
contraction pair through the middle vertex m (m = i+1 for (a), m = i′ for (b)). The chain for (a), assuming the opposite sign
χ(0,i+2,c₂,c₃) = +1, with m = i+1 (`code/p303_stepchains.py`, output in `logs/stepchains_R8.log`):
```
χ(i,m,c₁,c₂)   = +1   (i,c₁) is not a negative sink
χ(i,m,i+2,c₂)  = −1   GP σ={m,c₂} on {0,i,i+2,c₁}
χ(i,m,i+2,c₁)  = +1   GP σ={m,c₁} on {0,i,i+2,c₂}
χ(m,i+2,c₀,c₁) = −1   GP σ={m,c₁} on {0,i,i+2,c₀}
χ(m,i+2,c₂,c₃) = −1   GP σ={m,c₂} on {0,i,i+2,c₃}
χ(0,m,i+2,c₃)  = −1   (m,c₂) is not a negative sink
χ(0,m,i+2,c₀)  = +1   (m,c₀) is not a negative sink
χ(0,i,m,i+2)   = +1   GP σ={0,m} on {i,i+2,c₂,c₃}
contradiction         GP σ={0,m} on {i,i+2,c₀,c₁}
```
The chain for (b) is the same with the triple {i′−1, i′, i′+1} and the opposite assumption χ(0,i′−1,c₂,c₃) = −1. Where a step fails
(order A B: (b) at i′ = 2 and at i′ = 2j; order B A: (a) at i = 1 and at i = 2j−1) the sign is not forced: the opposite sign is
satisfiable in G_j (checked by SAT at 2j = 6, 8 in the write-up review, `referee/REPORT-2-…`), so the cases below avoid it.

### 3.3 The cases of Lemma 23.3 (order A B; all positive sinks of c₂ at even rows)
**Distance 2 (i′ = i+2).** Step (a) at i gives [i+2, c₃] = +, while the positive sink at i′ = i+2 gives [i′, c₃] = −. Contradiction.
(Order B A: step (b) at i′ gives [i′−1, c₃] = −, while the sink at i gives [i+1, c₃] = + for the same row i+1 = i′−1.)

**Distance ≥ 4, lower sink not in the last row (i′ ≤ 2j−2).** Put a = i, b = i+2, p = i′−1, q = i′, so a < b < p < q. Known:
[a, c₁] = [b, c₁] = [q, c₁] = −, [p, c₁] = + (column c₁; a−1 ≥ 1 is a sink row of c₁); [a, a+1] = +, [a+1, b] = −, [p, q] = −;
[a, c₃] = −, [a+1, c₃] = +, [q, c₃] = −; and from steps (a), (b): [b, c₃] = +, [p, c₃] = −. Five three-term relations with
contraction pair {0, c₂}:
1. on (a, a+1, b, c₃): the terms are +, −[a, b], + , so [a, b] = +;
2. if [b, q] = +: on (a, b, q, c₁): −, +[a, q], − , so [a, q] = +; then on (a, b, q, c₃): −, −, − — contradiction;
3. if [b, q] = −: on (b, p, q, c₁): −[b, p], +, + , so [b, p] = +; then on (b, p, q, c₃): −, −, − — contradiction.
All five 6-sets lie in G_j. The distance does not enter. (Order B A: the same argument verbatim with even and odd exchanged; it needs
i ≥ 3 so that a−1 ≥ 2 is a sink row of c₁ = A.) Machine check of exactly this skeleton: `code/p303_skeleton.py`, `logs/planar_skeleton.log`.

**Distance ≥ 4, lower sink in the last row (i′ = 2j, i ≤ 2j−4)** — §3.4. (Order B A: upper sink in the first row, i = 1, i′ ≥ 5.)

These cases cover every pair. (The statement of Lemma 23.3 was also checked by SAT for every pair, both orders, 2j = 6, 8, 10:
`code/p303_verify.py`, `logs/gap_lemma_sat.log`; the first reviewer checked 2j ≤ 12, and the write-up review also 2j = 4.)

### 3.4 The last row: an induction along the rows
Step (b) is not available at i′ = 2j. Put a = i, b = i+2, p = 2j−1, q = 2j and split on [b, q] = χ(0, b, q, c₂) up to sign. Four blocks:
- **TOP.** From the positive sink at a and "row a+1 is not a negative sink of c₂": χ(0,b,c₂,c₃) = −1, χ(0,a,b,c₂) = +1,
  χ(a,b,c₁,c₂) = −1, χ(a,b,c₂,c₃) = +1, χ(b,b+1,c₁,c₂) = +1. Relations on {0, a, a+1, b, b+1}.
- **WALK** (columns c₀, c₁ only): for even x with b ≤ x ≤ 2j−4, χ(x,x+1,c₁,c₂) = +1 and χ(b,x+1,c₁,c₂) = +1 imply
  χ(x+2,x+3,c₁,c₂) = +1 and χ(b,x+3,c₁,c₂) = +1. One period, m = x+1:
  ```
  χ(x,m,x+2,c₁)    = +1   GP σ={m,c₁} on {0,x,x+2,c₂}
  χ(m,x+2,c₀,c₁)   = −1   GP σ={m,c₁} on {0,x,x+2,c₀}
  χ(0,m,x+2,c₀)    = +1   (m,c₀) is not a negative sink
  χ(0,m,x+2,x+3)   = −1   GP σ={0,x+2} on {m,x+3,c₀,c₁}
  χ(0,x+2,x+3,c₂)  = +1   GP σ={0,x+2} on {m,x+3,c₁,c₂}
  χ(x+2,x+3,c₁,c₂) = +1   (x+2,c₁) is not a negative sink
  χ(b,x+2,c₁,c₂)   = −1   GP σ={c₁,c₂} on {0,b,m,x+2}
  χ(b,x+3,c₁,c₂)   = +1   GP σ={c₁,c₂} on {0,b,x+2,x+3}
  ```
  Starting from TOP's last output (x = b) and applied (2j−4−b)/2 + 1 times, it gives χ(p−1,p,c₁,c₂) = +1 and χ(b,p,c₁,c₂) = +1
  (if b = p−1, TOP's last output already gives both).
- **BOTTOM** (case χ(0,b,q,c₂) = −1): from TOP's outputs, the two WALK outputs, the positive sink at q and "row p is not a negative
  sink of c₂", propagation reaches a contradiction; it ends with the relation σ = {0, q} on {p, q+1, c₂, c₃} of the last-row set
  {0, 2j−1, 2j, 2j+1, c₂, c₃}. Relations on {0,p−1,p,q}, {0,p,q,q+1}, {0,a,b,p}, {0,b,p,q}. Full chain: `code/p304_blocks.py`.
- **PLUS** (case χ(0,b,q,c₂) = +1): step 2 of §3.3, which uses only step (a). Relations on {0, a, b, q}.
Order B A: the blocks reflected by x ↦ 2j+2−x on the row labels, χ ↦ −χ on ordered tuples, A ↔ B (positive sinks stay positive);
the reflected blocks are checked against the actual system G_j, which is not reflection-symmetric.

Each block is a propagation implication that may use only the relations whose row labels lie in its own label sets, the non-sink
clauses of its own rows, the sink signs of the full columns c₀, c₁, and its hypotheses about c₂. `code/p304_blocks.py 6 8 10 12` and `code/p304_blocks.py mirror
6 8 10 12` check every block at every position for 2j = 6, 8, 10, 12 in both orders (`logs/blocks_AB.log`, `logs/blocks_BA.log`); the
reviewer re-encoded them independently and checked 2j = 6, …, 16 (150 block instances).

**Lemma 23.4 (transfer).** A block, as a propagation problem, consists of its relations, its non-sink clauses, the sink signs of the full
columns, and its input signs. A sink sign whose 4-set occurs in no relation or clause of the block cannot influence the propagation.
What remains (the *active part*) uses only the block's labels and their neighbouring rows, together with 0 and the column vertices. An
order-preserving relabelling of the row labels that fixes 0 and keeps all columns above all rows maps sorted 4-tuples to sorted
4-tuples, so it preserves every permutation sign, every three-term relation and every sink condition; it maps the active part of a block
at one position onto the active part at another position of the same order type, and the propagation runs are identical. The order
types are: TOP and PLUS, one each; WALK, b = x or b < x; BOTTOM, b = p−1 or b < p−1; in each case with the same parities; and the only
6-set involving the vertex 2j+1 is the last-row set used by BOTTOM, which belongs to G_j at every j. Therefore one checked instance per
order type proves the block at every position, every first column c ≥ 2j+2 and every rung. Checked: TOP and PLUS at any 2j ≥ 6;
WALK with b = x at 2j ≥ 8 and with b < x at 2j ≥ 10; BOTTOM with b = p−1 at 2j ≥ 6 and with b < p−1 at 2j ≥ 8; the same for the
reflected blocks. (The reviewer computed the normalised active part of every block instance for 2j = 6, …, 20 and found exactly one
class per block, order and order type: `referee/review1-code/partB_transfer.py`, `logs_B_transfer.txt`.) ∎

The steps (a), (b) of §3.2 and the planar argument of §3.3 are fixed configurations of the same kind and transfer in the same way.
This completes the proof of Lemma 23.3 and Theorem 23.2. ∎

## 4. Theorem 23.5: the window law at the third rung for up to six columns

**Theorem 23.5 (j = 3; computer-assisted, certificates checked without a solver).** In G₃, k consecutive columns c₀, …, c₀+k−1
(c₀ ≥ 8, V ≥ c₀ + k + 1) have total gain at most

| k | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| bound | 3 | 6 | 7 | 10 | 11 | 14 |

These values are attained by sign assignments satisfying all GP relations (the computed maxima 3, 6, 7, 10, 11, 14, 15, 18, 19 for
k = 1, …, 9 under all GP, Addendum 22, [n4-rung3-lock/](../n4-rung3-lock/README.md); for G₃ also the reviewer's own SAT encoding), so
they are the exact maxima both in G₃ and under all GP (attained at c₀ = 8, V = 9 + k; in G₃ a witness extends to every admissible
c₀ and V, the remaining signs being unconstrained). Whether real maps attain them is not claimed.

*Proof.* k = 1 is Lemma 23.1(c); k = 2, 4, 6 follow from k = 1, 3 by adding (6 = 3+3, 10 = 7+3, 14 = 7+7).

*k = 3.* A three-column word of sum ≥ 8 has two full columns (no letter exceeds 3). With two full columns placed among three, the
possible configurations are (g, free, g′) for all 16 pairs of patterns, and (A, B, free), (B, A, free), (free, A, B), (free, B, A)
(Lemma 23.1(d)): 20 configurations. For each, and for every pair i < i′ (distance ≥ 2) of rows of the free column that do not sink in an
adjacent full column, the certificate `cert/three-columns/p306_certs_all_R6.json` proves one of: "if rows i, i′ are positive sinks of the
free column, then row i+1 or row i′−1 is a negative sink" (form A), or, for the two pairs where that is false (configurations (1, free, 2)
and (2, free, 1), rows 2 and 5), "… then row i−1 or row i′+1 is a negative sink" (form W). By Lemma 23.1 these 28 statements exclude
every pattern of the free column with gain ≥ 2.

*k = 5.* By k = 3 every three-column window gains ≤ 7. An exhaustive check shows that the five-column words of sum ≥ 12 with all
three-column windows ≤ 7 are 33133, 33033, 23133, 32133, 33123, 33132, 32223, 32232, 23223. Each has full columns at positions {1, 4},
{1, 5} or {2, 5} and the remaining three columns gain ≥ 6. For every admissible choice of the full patterns (adjacent full columns are
A, B or B, A; others arbitrary), `cert/five-columns/` holds a list of refuted *partial* sink patterns of the free columns (a few cells
fixed to "+", "−" or "not a sink") that together cover every joint pattern of total gain ≥ 6. (The files also cover the families with
three full columns, {2,4,5}, {1,4,5}, {1,2,5}, {1,2,4} with remaining gain ≥ 3; those are implied by the three above and redundant —
80 configurations in all, 48 of which suffice.)

*Certificates.* Each statement is refuted by lemmas l₁, …, l_m (single signs), where l_t is proved by assuming its negation together
with the hypotheses and l₁, …, l_{t−1} and reaching a contradiction by constraint propagation over an explicitly listed set of relations
and facts; a final propagation step refutes the statement itself. Size: 28 statements with 553 relation uses (k = 3); 1,812 statements
(k = 5), of which 1,408 need no lemma and the rest a chain of 1–16 lemmas (nine of them with nested sub-lemmas). ∎

*Checking.* `check/p306_check2.py` and `check/p307_check.py` are self-contained (no SAT solver, no import of the other scripts; the
conventions are restated in their headers). They verify that every relation used belongs to G₃, that every fact used is a hypothesis
of its statement, that every propagation step reaches a contradiction from exactly the listed items, the word reduction for k = 5 by
brute force, and, by exhaustive search, that the statements exclude every pattern of gain ≥ 2 (k = 3), resp. cover every joint pattern
above the threshold (k = 5). The reviewer wrote an independent checker (`referee/review1-code/check_A1.py`, `check_A2.py`): both accept
all certificates; 150 of 150 and 6,674 of 6,674 corrupted certificates were rejected; the reviewer's own SAT encoding of G₃ gives the
same maxima.

**Remark.** For windows of 7 or more columns at the third rung, nothing is claimed here. By SAT computation the conjectured values
L₃(k) = 3⌊(k+2)/2⌋ + ⌊(k−1)/2⌋ are the maxima in G₃ for every k ≤ 16 (Addendum 22's second review,
`n4-rung3-lock/referee/REPORT-2-…`, item B5). The same review proved that such a window law is not finitely generated: no finite set of
forbidden words defines it (its §B3). So certificates for single windows, like those above, can never prove it for all k.

## 5. What is not claimed
- Theorem 23.2 is about the column *after* two full columns. The column before two full columns ("x j j") and the column between two
  full columns ("j x j") are covered at the third rung by the certificate of Theorem 23.5 (k = 3), but not at other rungs.
- For j ≥ 4 the three-column law (k = 3) also concerns words without two full columns, such as 3 4 3 at j = 4; nothing here touches them.
- Rung 3 of the prefix law itself (rows 1–6 ≤ 4b − 6 at even V) remains verified only at V = 10, 12, 14, 16, 18 (Addendum 22).
  Theorem 23.5 is about windows of columns ≥ 8 with free left context, not about the whole staircase.
- Windows starting at a column c₀ < 2j+2 (columns with fewer than 2j rows).

## 6. Files
- `check/p306_check2.py`, `check/p307_check.py` — solver-free checkers. Run from `check/`:
  `python3 p306_check2.py ../cert/three-columns/p306_certs_all_R6.json` and `python3 p307_check.py ../cert/five-columns` (seconds).
- `cert/three-columns/p306_certs_all_R6.json` — the 28 statements for k = 3.
- `cert/five-columns/p307_lazy_R6_<columns>_T<threshold>.jsonl` — 80 files, one per configuration (`x` = free column, a number = the
  pattern g of a full column); the last line of each file marks it complete.
- `code/` — generators and the Theorem 23.2 checks (python-sat needed, `pip install python-sat`); run from `code/`. The files in
  `logs/` are the outputs of: `python3 p303_stepchains.py 8:AB:4:a 8:AB:4:b 8:BA:3:a 8:BA:5:b` (steps (a), (b));
  `python3 p303_skeleton.py 8:AB:2:6 10:AB:2:8 10:AB:4:8 10:BA:3:7 10:BA:3:9 10:BA:5:9` (planar skeleton);
  `python3 p304_blocks.py 6 8 10 12` and `python3 p304_blocks.py mirror 6 8 10 12` (blocks, both orders);
  `python3 p303_verify.py 6 8 10` (gap lemma by SAT; also writes the three JSONs). `p306_gen.py` (k = 3 certificates) and
  `p307_all.py` / `p307_lazy.py` / `p307_deep.py` (k = 5 certificates, resumable) are the generators; the other files are helpers.
  `appendix-222.md`'s proof is the unit-propagation log `code/p288_proof222.log` of `python3 p288_proof222.py`.
- `logs/` — outputs of the commands above, run on the shipped files.
- `appendix-222.md` — a fully written hand proof that 2 2 2 is impossible at the second rung (the case j = 2 of Theorem 23.2 for the
  third column, worked out sign by sign; checked step by step by the reviewer).
- `referee/` — the cold-review report of the results (`REPORT-1-…`) with the reviewer's code and logs (`review1-code/`), and the
  report of the write-up review (`REPORT-2-…`), whose three required fixes and two of its optional suggestions are applied here.
- `CLAIMS.md` — the statements of this addendum in one page. `SHA256SUMS`.
