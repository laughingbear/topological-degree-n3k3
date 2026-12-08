# n = 4: the bound D(V) on cyclic polytopes reduced to one inequality at one vertex, and its first two rungs (2026-12-07)

Twenty-first addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); notation as in the seventh and twentieth addenda
([n4-depth-law/](../n4-depth-law/README.md), [n4-same-sign/](../n4-same-sign/README.md)): C(V,4), vertex maps, facet
signs s_G, b = ⌊(V−3)/2⌋, D(V) = T(b), sinks and M_4(v). Found with Claude. The results below were checked in independent
cold reviews in fresh sessions, and this write-up in a further one (`referee/`); where a review corrected our wording, the
corrected wording is used. Not
peer-reviewed.

**In one paragraph.** Whether every map on C(V,4) has |deg| ≤ D(V) (the constant 1/8 for cyclic polytopes) is open from
V = 16 on. Look at the map from one vertex, v = 0: the degree is the signed number of facets whose cone contains −C_0,
and these facets sit in a staircase whose rows are indexed by the vertices 1, 2, 3, … next to v. The rows from 2j+1 on sum to
exactly the degree of the smaller map with the vertices 1, …, 2j deleted. So the whole problem reduces, by induction, to
one inequality (S_V) about the first two rows at one vertex, and only at even V (Theorem 21.1). We conjecture a stronger,
graded form — the **prefix law**: the first j pairs of rows exceed their fair share by at most the number of pairs below
them — and prove its first two rungs: rung 1 by hand (Theorem 21.3, from a "strip lemma"), rung 2 by a computer-assisted
transfer-matrix argument with a periodicity certificate, for every even V (Theorem 21.4). For real maps the rungs say that
deleting the two, resp. four, vertices after any vertex changes the degree by at most V − 5, resp. 3b − 3 (even V).

## 1. The view from one vertex

Fix v = 0 (the label rotation is an orientation-preserving automorphism). The facets avoiding 0 are the cells (i, j) =
{i, i+1, j, j+1}, 1 ≤ i, i+2 ≤ j ≤ V−2 (the staircase D_0; row i has length V−3−i). Their orientation sign in the coherent
orientation is ε = +1 for every cell at every V (moment-curve Vandermonde argument, `referee/rung2-REPORT.md`; with
ε(0,1,2,3) = +1). For a sign assignment χ on 4-sets (a chirotope candidate), cell G is a *sink of 0* if χ(G with one entry
replaced by 0) = −χ(G) for all four entries (for a real map: −C_0 lies in the open cone of G), and then σ(G) := χ(G);
otherwise σ(G) = 0. For a real map in general position, deg = M_4(0) = Σ_{cells} σ (twentieth addendum, §2).

Rows: **A** = Σσ over rows 1–2, **B** = over rows ≥ 3. **Strip k** = rows 2k−1, 2k, with sum S_k, *share* b_k = b − k + 1 and
*excess* e_k = S_k − b_k; m = number of strips (m = b at every V; at odd V the last strip is the single row V − 4).
Note Σ_k b_k = T(b) = D(V).

**Deletion identity.** The cells in rows ≥ 2j+1 are exactly the facets avoiding 0 and the vertices 1, …, 2j, and they are the
staircase of the map C ∖ {1, …, 2j} on C(V−2j, 4) (same 4-sets, same signs, same sink condition, ε = +1 on both
staircases). So for a real map

  **deg(C) − deg(C ∖ {1, …, 2j}) = Σσ over rows 1, …, 2j**,

and in the relaxation the rows ≥ 2j+1 form an instance of the same one-vertex problem on V − 2j points (the relations among
the remaining points are a subset). (j = 1 reviewed in `referee/reduction-P230-REPORT.md`, item B; ε = +1 at every V in `referee/rung2-REPORT.md`, §4.)

## 2. The reduction

Let m(V) be the maximum of M_4(0) over all χ satisfying the three-term Grassmann–Plücker (GP) relations on {0, …, V−1}
(signs of facets free). Every real map satisfies these relations, so |deg| ≤ m(V) for real maps (|deg| because χ ↦ −χ
preserves everything and flips σ).

**(S_V)** (one vertex, all GP relations): if A > b then A + B ≤ D(V).

**Theorem 21.1 (reduction).** If (S_V) holds for every even V ≥ 12, then m(V) = D(V) for every even V ≥ 8, and every map
on C(V,4) has |deg| ≤ D(V) for every V ≥ 8 (hence for every V, since V ≤ 15 is known,
[n4-sparse-and-V14/](../n4-sparse-and-V14/README.md)).
*Proof.* By the deletion identity, B ≤ m(V−2). If A ≤ b then M_4(0) ≤ b + m(V−2); otherwise (S_V) gives M_4(0) ≤ D(V).
Since D(V) = b + D(V−2), induction over even V from the computed base m(8) = 3, m(10) = 6 (`code/p230_single_vertex.py`,
part 1; m(V) ≥ D(V) since real maps of degree D(V) exist at every V — twentieth addendum, Theorem C and
Proposition 20.5 — and real maps satisfy the relations) gives m(V) = D(V) at every even V. Odd V: Lemma A of
[n4-two-removal/](../n4-two-removal/README.md) gives |deg(C) − deg(C ∖ {x})| ≤ b, and b + D(V−1) = D(V) at odd V. ∎
(S_V) itself is open. It is checked at V = 10, 11, 12 (trade-off frontier, `code/p230_single_vertex.py`, part 4); at even V
the frontier is tight with slope −1 (each unit of A above b costs exactly one unit of B), at odd V it is slack. The values m(V) = 3, 3, 6, 6, 10, 10 for V = 7..12 (part 1) are consistent with the published exact maxima.

**Conjecture (prefix law).** At even V, in the GP relaxation at one vertex, for every j = 1, …, m:

  **e_1 + … + e_j ≤ m − j**,

equivalently: deleting the 2j vertices after v costs at most D(V) − D(V − 2j − 2) (algebra: rows 1..2j ≤ Σ_{k≤j} b_k + m − j).
Rung j = m is m(V) = D(V), i.e. the theorem at that V. The numbers D(V) − D(V − 2j − 2) = f_b(j+1) are the depth-law
values of the seventh addendum at h = j + 1, but for a different operation (deleting 2j consecutive vertices, not
negating a half-space set of j + 1 vectors); in particular rung 2 (3b − 3, below) does not close the gap between the
eighth addendum's 3b − 2 for half-space triples at even V and the depth-law value 3b − 3. Evidence: fitted at V = 10, 12 (`logs/p230_single_vertex.log`, part 3, and `logs/p234_V12.log`) and confirmed out of sample at V = 14,
where every prefix bound is attained (`code/p234_prefix_law.py`, log `logs/p234_V12.log`, `logs/p234_V14.log`; reproduced
in `referee/strip-rung1-REPORT.md`). The prefix and suffix laws together do not describe all feasible strip profiles
(with e_k ≥ −3: 2 of 24 law points infeasible at V = 12, 20 of 114 at V = 14). Without the GP relations the law fails from rung 2 on
(`code/p236_prefix_nogp.py`): rung 1 is a statement about signs alone, rung 2 is not.

## 3. Rung 1: the strip lemma

**Lemma 21.2 (fold lemma, sign form).** Two cells sharing a triangle are never sinks of 0 of the same sign. (This is the fold lemma
of the twentieth addendum read in χ; no relation between the signs is used.) In D_0 the triangle-sharing pairs are the
horizontal and vertical neighbours and the first-diagonal pairs (k, k+2), (k+1, k+3) (the boundary "diagonals" of the
king's graph, twentieth addendum §3).

**Strip lemma.** Let P, N be the positive and negative cells of rows 1–2, k the number of runs of consecutive used columns
(a column is used if it holds a positive cell), and u the number of 2 × 2 blocks of rows 1–2 holding a diagonal pair of
positive cells. Then **A ≤ k + u − |N| ≤ b + u − |N|.**
*Proof.* By Lemma 21.2 (vertical pairs) a column holds at most one positive cell, so P injects into the columns {3, …, V−2}. By Lemma 21.2
(horizontal pairs), inside a run consecutive positive cells lie in different rows, i.e. form the diagonal pair of one block; so
|P| = k + u. The columns used split into k runs, so k ≤ ⌈(V−4)/2⌉ = b; and A = |P| − |N|. ∎

**Theorem 21.3 (rung 1).** For every V ≥ 7, A ≤ |P| ≤ V − 5, with no relation between the signs needed; at even V this is
2b − 1 = b_1 + (m − 1), the prefix law at j = 1. Sharp in the relaxation at every V = 7..14, with and without GP (reviewer, `referee/strip-rung1-REPORT.md`, B1).
*Proof.* |P| is at most the number of used columns. Column 3 holds only (1, 3); column 4 holds (1, 4), a horizontal
neighbour of (1, 3), and (2, 4), a first-diagonal neighbour of (1, 3) (triangle {2, 3, 4}). So columns 3 and 4 are never
both used, and at most V − 5 of the V − 4 columns are. ∎

**Corollary 21.3a.** For every map on C(V,4), V ≥ 7, and every vertex v, deleting the two vertices that follow v (or the
two that precede it) changes the degree by at most V − 5. (For the two that precede it: the reflection i ↦ −i preserves every facet sign and
the degree and maps the last two columns of D_0 to rows 1–2.) (Lemma A twice gives 2b at even V, 2b − 1 at odd V; this is
one better at both parities.) The bound V − 5 is attained by real maps at V = 9 and V = 10 (`map_pairbound_V9_d3`,
a_0 = 4; `map_window3_V10_d5`, a_1 = 5; [n4-two-removal/](../n4-two-removal/README.md) §4).

## 4. Rung 2: a transfer-matrix proof

**Theorem 21.4 (rung 2; computer-assisted).** Let R(V) be the relaxation in which χ is subject only to the three-term GP
relations whose six elements lie in some 7-set {0, 1, 2, 3, 4} ∪ {j, j+1}, 5 ≤ j ≤ V−2. Then

  max over R(V) of Σσ over rows 1–4 = **3b − 3** for every even V ≥ 10, and **(3V − 17)/2** for every odd V ≥ 9

(V = 7 gives 3). At even V, 3b − 3 = b_1 + b_2 + (m − 2): the prefix law at j = 2. Since R(V) contains every χ satisfying
all GP relations, the bound holds for all of them and for all real maps.

*The chain.* Columns j = 3, …, V−2 of rows 1–4 are scanned from left to right with abstract labels 0 < 1 < 2 < 3 < 4 < 5 < J < K
(J = j, K = j+1; only the relative order enters, so one transition matrix serves every column j ≥ 6).
- State before column j: (τ, β), τ = a chirotope on {0, 1, 2, 3, 4, J} (15 signs satisfying the GP relations of that 6-set;
  3,840 of them) and β = χ(0, 4, 5, J). 7,680 states.
- Transition: a chirotope E on {0, 1, 2, 3, 4, J, K} (35 signs, GP on all seven 6-subsets; 3,486,720 of them) restricting to τ;
  the next state is E restricted to {0, …, 4, K} and β′. Weight: σ of the cells (1, j), (2, j), (3, j) read from E, plus
  σ(4, j) for the cell {4, 5, J, K}, whose four signs outside the 7-sets are column-local (free) or the state bits β, β′;
  maximising over the free ones gives +1 iff (χ(0,4,J,K), β, β′) = (+, +, −), else 0.
- Start: the chirotope on {0, …, 6} fixes the cells of columns 3–5 and β_6.
- Exactness: every relation of R(V) lies inside one 7-set, so a model is a sequence of column chirotopes agreeing on the
  shared 6-sets, and every such sequence extends to a model; the reviewer listed the 139 four-sets entering rows 1–4 at V = 16
  and found exactly 27 outside every family 6-set, all of them the free or state bits of row 4. The chain value equals the
  direct SAT value of R(V) at thirteen values of V (7, 8, …, 18, 20).

*The certificate.* Value(n) = the max-plus value after n transitions (V = n + 7). The state vector v_n has full support for
every n, and **v_{n+2}(s) = v_n(s) + 3 for every state s from n₀ = 5 on**. Since v_{n+1} = v_n ⊗ M for one fixed matrix M,
and ⊗ commutes with adding a constant to a full-support vector, this propagates to all n ≥ 5. With Value(3) = 6,
Value(5) = 9, Value(6) = 11: Value(n) = (3n+3)/2 for odd n (even V: 3b − 3) and (3n+4)/2 for even n ≥ 2 (odd V ≥ 9:
(3V − 17)/2). Only n = 2, 3, 4, 5, 6 and the certificate are logically needed (n = 3, 5, 6 for the even-V statement); Value(0..40) is printed as a check. ∎

**Sharpness under all GP relations:** 3b − 3 is attained at V = 10, 12, 14, 16 and (3V−17)/2 at V = 11, 13 (reviewer's SAT).

**Corollary 21.4a.** For every map on C(V,4) and every vertex v, deleting the four vertices that follow (or, by the same reflection, precede) v
changes the degree by at most 3b − 3 at even V ≥ 10 and (3V − 17)/2 = 3b − 4 at odd V ≥ 9. (Lemma A four times gives 4b − 2 at even V,
4b − 4 at odd V; Theorem 21.3 applied twice gives 2V − 12 = 4b − 4, resp. 4b − 6.)

## 5. What this does and does not show

- Proved: the reduction (Theorem 21.1), rung 1 (every V ≥ 7, by hand, sign-only), rung 2 (every V ≥ 9, computer-assisted,
  GP relaxation at one vertex), and the deletion bounds 21.3a, 21.4a for real maps.
- Not proved: (S_V), or any rung j ≥ 3 for all V. The full prefix law (all rungs) is confirmed only at V = 10, 12, 14.
- The rung-2 chain scans columns with a 6-point state. The obvious extension to rung 3 needs an 8-point anchor; our first
  attempts at it (finite invariants, Spacer/CHC solving) have not succeeded so far (not part of this addendum).

## 6. Files and re-running

| Path | What it is |
|---|---|
| `code/p226_cyclic_colouring.py`, `code/p229_edge_king.py` | helpers (facets, orientation, GP clauses), as in the twentieth addendum |
| `code/p230_single_vertex.py` | the one-vertex problem with all GP (sink literals one-directional: p → positive sink, negative sink → n, sound for "Σσ ≥ t"): m(V) for V = 7..12 (with and without GP), rows and row pairs, first r rows, the A/B trade-off frontier ((S_V) at V = 10, 11, 12), minimal vertex cores (log `logs/p230_single_vertex.log`; a few minutes) |
| `code/p234_prefix_law.py` | prefix/suffix law test, `python3 code/p234_prefix_law.py 12` and `… 14` (logs `logs/p234_V12.log`, `logs/p234_V14.log`; V = 14 about 5 min) |
| `code/p236_prefix_nogp.py` | prefix maxima without GP, `python3 code/p236_prefix_nogp.py V nogp` (log `logs/p236_nogp.log`) |
| `code/p247_chain.py` | builds the rung-2 chain (7,680 states, 3,486,720 transitions; about 4.5 min, writes `p247_chain.pkl`, 33 MB) and prints Value(n), n = 0..40 (log `logs/p247_chain.log`) |
| `code/p248_certificate.py` | the periodicity certificate from `p247_chain.pkl` (log `logs/p248_certificate.log`) |
| `referee/` | the cold-review reports (strip lemma and rung 1; rung 2 with the reviewer's own code; the reduction; this write-up, with the reviewer's own encoder and checks) |

```
pip install python-sat networkx numpy
cd code
python3 p230_single_vertex.py
python3 p234_prefix_law.py 12; python3 p234_prefix_law.py 14
python3 p236_prefix_nogp.py 10 nogp; python3 p236_prefix_nogp.py 12 nogp
python3 p247_chain.py && python3 p248_certificate.py
```

## 7. How this was done

Found and proved with Claude (Anthropic) on 6–7 December 2026: the reduction and the trade-off data from single-vertex SAT
computations, the strip lemma and rung 1 on paper, rung 2 by scoping which relations it needs (GP on 7-sets of the form
{0, …, 4} ∪ {j, j+1} suffice) and then building the transfer matrix and searching for a periodicity certificate. Each piece
was checked in a cold review by a separate AI session (Claude Fable 5.1), two of which wrote their own encoder (the
reduction review re-ran our code and checked the deletion identity with its own script), and this write-up was checked in
a fourth review with its own encoder; the ε = +1 argument, the sharpness values under all GP relations and the 139/27
count of §4 are the reviewers'. The reports are in `referee/`. The author directed the work, checked the results
and takes responsibility for the content.
