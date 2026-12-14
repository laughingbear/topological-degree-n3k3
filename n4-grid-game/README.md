# n = 4: the grid game — Conjecture P reduces to a finite labelling game; the window row splits into independent runs; what does not work (2026-12-11)

> **Status: published 2026-12-11. Not peer-reviewed.** Every statement below is taken from the outcome registers of cold-review
> batches 10–13 (`records/register-batch*.md`; the referees' reports and code are in `referee/`), which win over the frozen records
> in `records/`. A separate cold review of this write-up (`referee/`) found it ready after fixes, which are applied. §7 reports evidence only and is labelled as such.
> `python verify31.py` reruns the key finite checks (§9).
>
> **Erratum (2026-12-13):** "game ≤ 0" (and ≤ 1, ≤ 2) and Conjecture P are **false**: real paths have exact game 1, 2 and 3. R1\* is
> not affected. See §7 of the thirty-second addendum, [n4-true-phi/](../n4-true-phi/README.md).

Thirty-first addendum. **The main open question stays open: we do not know whether the game value below is ≤ 0 for every path.** The
thirtieth addendum ([n4-parity-faces/](../n4-parity-faces/README.md)) showed that Conjecture R1\* — which would give the conjectured
constant 1/8 for the degree on C(V,4) (twenty-eighth addendum, Corollary 28.10(c)) — follows from **Conjecture P**: the LP with the
4-term relations of the parity faces (value Φ_P) is at most k² for every generic planar path of N = 2k + 2 vectors. Here:

- **Proposition R** (31.3): Φ_P ≤ k² + (value of a finite **grid game**) for every generic path and every uniform rank-3 chirotope. The
  game has one label per shared facet and one per interior singleton, and its cost is read from two finite tables (31.1, 31.2), each
  exhaustive over all 23,808 face chirotopes. So **"game value ≤ 0 for every path" implies Conjecture P, R1\* and the constant 1/8.**
- The window row of the game is a **sum of independent run minima** (31.6), with exact parity and one-port laws (31.7, 31.8).
- The game is **U0 plus the best total over face-disjoint connected repair structures**, with an exact formula for U0 in terms of block
  types (31.10, 31.11).
- Several natural routes to "game ≤ 0" are **proved not to work** (§6): arguments from face data and the tables alone, decompositions
  into face-disjoint paths, and pairing rules of radius 2 or 3, refuted by real paths.

Game ≤ 0 is **not** proved, for any k. It holds on every state examined (§7), including, in unreviewed searches, real paths at k = 8
and k = 9 that reach the boundary game = 0 exactly. The theorems here were checked in four independent cold reviews (batches 10–13; reports, code and logs
in [referee/](referee/)). No novelty is claimed beyond the statements themselves. Found with Claude.

## 1. Setting

As in the thirtieth addendum: N = 2k + 2 generic vectors g_0, …, g_{N−1}, crossing pairs (i, j) with signs ι_ij, the parity tiling
(tiles C(s, t) with nominal 2, singletons S(s) with nominal 1, total k²), and the **parity faces**: blocks B(s, t) = T(2s−1, 2t), t ≥ s + 2,
and windows W(s) = T(2s−1, 2s+2). By Lemma G (Lemma 30.5) two parity faces share at most one facet: X(s, t) = {2s} ∪ Δ_{2t} between
(s, t) and (s+1, t), Y(s, t) = Δ_{2s−1} ∪ {2t+1} between (s, t) and (s, t+1), and the singleton between consecutive windows.

A block's face cycle (Lemma 30.14, L1) has at most six facets: its crossing tile pairs (c ∈ {0, …, 4} of them; the block is "Bc"), its
**ports** Xlo = t₀t₁, Xup = t₁t₂, Ylo = t₃t₄, Yup = t₄t₅ (point-in-triangle facets that lie on the cycle), and private facets. A port
whose partner face does not exist — Xup on row s = 1, Ylo on column t = k — is **partnerless**. For a window W(s) with labels
t₀, …, t₅ = 2s−2, …, 2s+3 the H-facets are Sl = S(s) = t₄t₅, a3 = t₂t₅, a4 = t₂t₃, b3 = t₀t₅, b4 = t₀t₃, Su = S(s+1) = t₀t₁ (an edge
t_u t_v names the facet whose complement is T ∖ {t_u, t_v}); its tile is {a3, a4, b3, b4}; its ports are Xup = t₁t₂ (partnerless on
W(1)) and Ylo = t₃t₄ (partnerless on W(k−1)). A partnerless port is a private facet and carries no label.

## 2. Two exhaustive tables

**Lemma 31.0 (interval formula; batch 10).** For a cycle of length m ≤ 6 with weights w ∈ {−1, 0, 1}^m, the LP max Σ w_e η_e over
|η_e| ≤ 1 and all cyclically ordered 4-term relations equals 2·max_I w(I) − w(total) (I a cyclic interval, possibly empty) — the best
±1 pattern with at most two sign changes — except for w = ±(1, −1, 1, −1, 1, −1), where it is 3 instead of 2. All LP values are integers
(each one-cycle polytope with m ≤ 6 is integral). Proved by exact vertex enumeration (batch-10 referee); not needed by Proposition R.

**Table 31.1 (blocks; batch 10).** The local LP of a parity block, with H-facet weights ι and port prices ±τ_Q·D_Q (D_Q = the
orientation sign of the shared triangle), minus its nominal 2, depends only on (c, which ports lie on the cycle, which are priced): 165
keys, each single-valued over all 23,808 uniform rank-3 chirotopes on 6 labels (all of them realisable, Theorem 30.18). Unpriced it is
−2, −1, 0, +1, 0 for c = 0, 1, 2, 3, 4 (a B4 has no port). The change caused by pricing ports, read off all 165 entries: B0 +1, +2
for 1, 2 priced ports; B1 +1, +2, +1 for 1, 2, 3; B2 +1, {0 or +2}, +1, +1 for 1, 2, 3, 4; B3 −1, 0 for 1, 2. So the change is
≡ #priced ports (mod 2) in every entry except B2 with all four ports priced. (Table and its derivation:
[records/P375.md](records/P375.md), `code/p375/out/table375.log`.)

**Table 31.2 (windows; batch 10).** Assign each interior singleton S(s), 2 ≤ s ≤ k − 1, wholly to one of its two windows (bit μ_s; S(1)
and S(k) are fixed), so that window W(s) carries Sl with weight ι·σ_l and Su with weight ι·σ_u (σ_l, σ_u ∈ {0, 1}). With nominal
2 + σ_l + σ_u, the window's excess depends only on which of a3, a4, b3, b4, Sl, Su cross, which ports lie on the cycle and are priced,
and σ_l, σ_u: 956 keys, each single-valued over all 23,808 chirotopes ([records/P377.md](records/P377.md) §2,
`code/p377/out/table377w.log`).

**Proposition 31.2a (batch 10).** A block is a B3 with **no port at all** on its cycle iff the row triangle Δ_{2s−1} and the antipodal
column triangle −Δ_{2t} are in **hexagram position** (boundaries crossing six times, no vertex of either inside the other) with three of
the six crossings on tile pairs. (Hexagram position alone also occurs with c = 2.) **Parity identity:** for every block,
c ≡ #ports + [chord–chord facet t₁t₄ on the cycle] (mod 2). Both are proved by hand and checked exhaustively in the batch-10 referee's
report, §7. *Warning (batch 10, E1; batch 13):* the B3 blocks that matter below are the ones with no **shared** port, and on all data
almost all of those are boundary blocks with only a partnerless port, not hexagram pairs (§7).

## 3. Proposition R: the grid game

**The game.** Labels: τ_Q ∈ {0, 1} on every shared X/Y facet and μ_s ∈ {0, 1} on every interior singleton. Cost = Σ_blocks (Table 31.1
value − 2) + Σ_windows (Table 31.2 excess). **Game value** = minimum cost over all labels. The game uses only the six-label crossing
pattern of each face — no coordinates and no signs.

**Proposition 31.3 (Proposition R; batch 10, proved line by line).** For every generic path and every uniform rank-3 chirotope on N
labels, Φ_P ≤ k² + (game value). Hence **game value ≤ 0 for all paths ⇒ Conjecture P ⇒ R1\* ⇒ the constant 1/8.**
*Proof.* Fix labels. Split every shared facet Q into one copy per face with weights −τ_Q D_Q (lower face) and +τ_Q D_Q (upper face),
which sum to 0, and every interior singleton into one copy per window with weights ι·(1 − μ) and ι·μ, which sum to ι. By Lemma G these
are all the facets shared between parity faces, so the split faces have disjoint variables. For any η feasible for the parity LP,
Σ_H ι η = Σ_faces (the face's split objective at η), and each term is at most the face's local LP, which is nominal + table entry (the
tables are exhaustive over all uniform rank-3 chirotopes on six labels, and the restriction of a path, or of any uniform chirotope on N
labels, to six labels is one of them). Every singleton goes to exactly one window, so the nominals sum to
2·(k − 1)(k − 2)/2 + 2(k − 1) + k = k². ∎

*The reduction is one-way* (batch-10 E2): on 37 stored states the game is 1 above Φ_P − k². "Game ≤ 0" is sufficient for P, not
equivalent.

## 4. The window row

Write W′(x, y) = W(x, y) + x + y for a window's cost with x = σ_l, y = σ_u.

**Lemma 31.4 (structural fact and table facts; batches 11–12).** Over all 239 (key, priced set) entries of the window table:
- **(T0)** W′ depends on x only if Sl lies on the cycle, and on y only if Su does; Σ_s (σ_l + σ_u) = k along the chain.
- **(T1)** W′ ≡ c + [Sl]·x + [Su]·y (mod 2), where c counts the crossing tile facets and the priced ports (all nonzero weights
  except the singletons) and [Sl], [Su] say whether the singleton is on the cycle, except the two-port entries of the two **exception keys** `a3,b4|Sl,Su|Xup,Ylo` and
  `a4,b3|Sl,Su|Xup,Ylo`.
- **(T2)** Pricing one port changes W′ by exactly ±1 (96/96 entries).
- **(T3)** Pricing two ports changes W′ by 0 or +2 at every (x, y) (19/19), except at the exception keys, where the base W′ is
  ((0, 1), (1, 2)) and the change is ((+2, 0), (0, −1)) (rows x = 0, 1; columns y = 0, 1).

Write F(Λ) for the window-row minimum, i.e. the minimum over μ of the windows' total cost when exactly the shared facets in Λ are priced,
and U0 for the game cost at Λ = ∅ (every τ = 0, best μ).

**Lemma 31.5 (saving identity; batch 11).** Let 𝒫 be a set of paths of shared facets that is **face-disjoint** (no game face lies on
two paths, and a path visits each face at most once), such that every block at an end of a path is a **B3** and every block inside a
path (a **relay**) has table change exactly 0 when its two path ports are priced. Let Λ be the set of facets of 𝒫, and
saving(𝒫) = U0 − (cost with exactly Λ priced, best μ). Then
saving(𝒫) = #(B3 ends of 𝒫) + F(∅) − F(Λ).
*Precisions (batch-11 E6).* The proof uses only face-disjointness, the B3 ends (a B3 with one priced port has change −1, Table 31.1)
and the change-0 relays; the restriction property of an optimal μ is not used. Partnerless ports never carry a label, and the fixed
assignments of S(1) and S(k) are inside F, so the identity is exact at the ends of the chain. (Proof: batch-11 report §1(iv). It is
also the special case of Theorem 31.10 in which every structure is a path.)

**Theorem 31.6 (run lemma; batch 12).** Cut the window row at every interior singleton S(s) that is not on both neighbouring windows'
cycles (the cut at s happens iff the 4-set {2s−2, 2s−1, 2s, 2s+1} does not cross). The pieces are the **runs**. Then the window-row
minimum is F(Λ) = −k + Σ_runs M_run(Λ), a sum of independent run minima, each a 2-state min-plus product over its windows. Pricings in
different runs add exactly; the change caused by a port depends only on the keys of its own run and on whether the run touches an end
of the chain.

**Corollary 31.7 (run parity; batch 12).** Inside a run every μ gives the same parity of cost, and pricing one port flips it (two ports
on one window flip it twice, except at the exception keys).

**Corollary 31.8 (one-port lemma; batch 12, proved by hand).** Pricing one window port changes the window-row minimum by exactly −1 or
+1. Pricing both ports of one window changes it by 0 or +2, or by −1, 0, +2 at the two exception keys.

**Proposition 31.9 (the pair table; batch 12).** Of the 8,080 keys of two consecutive windows, exactly 6,662 occur; all 6,662 are
realised by real vectors, and "cannot occur" is a 6-label statement (all 35,426,304 compatible pairs of 6-label chirotopes amalgamate to 8
labels). Exhaustive C enumeration without a SAT solver, matching the authors' SAT table key by key. Within one run the window row is not
additive (pricings at distance 2 and at distance ≥ 3 can fail to add; realised examples on 3 and 4 windows); across runs it is additive
(Theorem 31.6).

## 5. The faces-and-runs form and the bookkeeping

In this section the blocks and the runs are called the **faces** of the game; a shared facet joins the two faces it borders. A
**structure** is a set of priced facets connected through shared faces (trees, junctions and cycles allowed). U0 is the cost at the
empty labelling (every τ = 0, best μ).

**Theorem 31.10 (batch 13).** game = U0 + min over families of face-disjoint structures of the sum of their cost changes. Restricting
structures to ≤ m facets gives an upper bound game_m ≥ game.
*Proof.* A block's cost depends only on its key and its own priced ports (Table 31.1); the window row is −k + Σ_runs M_run
(Theorem 31.6). So for a priced set Λ, cost(Λ) − U0 = Σ_blocks Δ_f + Σ_runs ΔM_run, and each term is touched by exactly one connected
component of Λ; distinct components share no face. Minimising over Λ gives the formula. ∎

**Lemma 31.11 (U0 formula; batch 13).** U0 = n₃ − n₁ − 2n₀ + Σ_runs e_R − 1, where n_c is the number of blocks of type Bc and
e_R = M_run(∅) − (number of windows in the run).
*Proof.* Unpriced block costs are −2, −1, 0, +1, 0 for c = 0, …, 4 (a B4 counts like a B2). F(∅) = −k + Σ_R (e_R + |R|) and the runs
partition the k − 1 windows. ∎

**Lemma 31.12 (batch 13).** If U0 ≤ 2ν₄, where ν₄ is the largest number of face-disjoint structures of ≤ 4 facets each saving ≥ 2, then
game ≤ 0. (If U0 ≤ 0 take Λ = ∅. Otherwise ν₄ ≥ ⌈U0/2⌉; take that many of the structures. By Theorem 31.10 their changes add, so
cost ≤ U0 − 2⌈U0/2⌉ ≤ 0.) The target **(C″) U0 ≤ 2ν₄** therefore suffices.

**Lemma 31.13 (parity of U0; batch 13).** U0 ≡ Σ_H ι + k (mod 2), equivalently U0 ≡ (number of crossing H-facets) + k.
*Proof.* At τ = 0 only H-facets carry weight. The four tile facets of a face are the edges t₀t₃, t₃t₂, t₂t₅, t₅t₀ of a closed 4-cycle,
so a face cycle that contains all four is exactly that 4-cycle; otherwise it contains at most three of them, plus at most two
singletons. Either way at most five facets carry nonzero weight, so no face is an alternating 6-cycle, and Lemma 31.0 gives each face's
LP as 2A_f − w_f (A_f the largest cyclic-interval weight, w_f the total weight). Every
H-facet is on exactly one face and each interior singleton's weight goes to one window, so Σ_f w_f = Σ_H ι for every μ, and
U0 = Σ_f LP_f − k² ≡ Σ_H ι + k² ≡ Σ_H ι + k. A second proof uses only the tables: the empty block row gives LP ≡ c (mod 2), and (T1) at
τ = 0 gives each window's LP ≡ its number of nonzero weights. ∎

**Proposition 31.14 (parity rule; batch 13).** A structure's cost change is even unless it prices all four ports of a B2 or both ports
of a window with an exception key. (Blocks: change ≡ #priced ports except B2 with four priced, read off all 165 entries of Table 31.1;
runs: Corollary 31.7; every priced facet is a port of exactly two faces, so the priced ports number 2|Λ|.)

**Lemma 31.15 (batch 13).** Let n₃^iso be the number of B3 blocks with no shared port, and n₃^ni = n₃ − n₃^iso. Then
**(L_iso) n₃^iso ≤ n₁ + 2n₀ − Σ_R e_R + 2** is equivalent to U0 ≤ n₃^ni + 1 (one line from Lemma 31.11), and, trivially (at unbounded
distance a max-flow is min(demand, supply)), to "the demands n₃^iso + Σ_{e_R>0} e_R can be paid from the supplies
n₁ + 2n₀ + Σ_{e_R<0} |e_R| plus 2 free units, at any distance". (L_iso) is evidence only (§7), and it is **not** half of a proof of game ≤ 0: the second step one would need,
n₃^ni + 1 ≤ 2ν₄, fails on at least 952 census states.

## 6. What does not work (proved)

**Proposition 31.16 (face data alone cannot prove (C″); batch 13).** Take a real state with game = 0 and a block with no port on its
cycle that is a B2, and change its type to B3 in the abstract data. No structure touches it, so the game rises by exactly 1. The result
obeys every table and has game 1. Hence no argument whose only inputs are the face types, the shared facets and the tables can prove
(C″) or game ≤ 0: a proof must use at least one realisability fact about the path. Example: the first state of P372's `selA.json`
(V = 15, k = 6; 14 real vectors, all 364 signs exact and nonzero; parity LP = 36 = k², so game ≥ 0 by Proposition R, and game = 0 by
the batch-10 referee's own game solver) has the port-free B2 block B(1, 5). P377 §5 makes this mutation on 534 tight states (225 at
V = 15, 309 at V = 17) and the game becomes positive every time; the batch-10 referee confirms it with its own game (389/389).

**Proposition 31.17 (path decompositions fail; batch 12).** On the 16 states of one family found by search (k = 6, U0 = 1, game −1;
9 of them realised by real vectors), no face-disjoint family of paths or cycles of any length or type reaches cost ≤ 0, and every
labelling of cost ≤ 0 uses a B1 block with three priced ports. An optimal labelling is a "spider" centred at B1(3, 5) (+1) with legs to
B3(2, 5), B3(3, 6) and, through the window relay W(3), to B3(2, 4): −3 + 0 + 1 = −2 against U0 = 1. Game = Φ_P − k² there (Φ_P = 35,
exact, with a rational dual certificate).

**Proposition 31.18 (radius-2 and radius-3 rules fail; batches 12–13).**
- (a) For real paths, whether a window port lowers the row by 1 is **not** a function of the keys of the five windows around it: in 45 of
  60 tested contexts the same five keys give −1 in one real path (k = 10) and +1 in another. It **is** a function of the window's run
  (Theorem 31.6).
- (b) **The radius-2 pairing rule does not pay the isolated B3 blocks**, and neither does the radius-3 rule. The rule: pay each B3 with
  no shared port from a supply (a B1: 1, a B0: 2, a run with e_R < 0: |e_R|) within Chebyshev distance r in the block grid, plus 2 free
  units. A real path at k = 7 (N = 16, three-decimal coordinates; all 560 triple signs exact and nonzero) has five such B3, B(1, 7), …,
  B(5, 7), filling the last grid column, each with only a partnerless Ylo port. Within distance 2, B(1, 7) reaches no supply and the
  other four reach only the run {W(4), W(5), W(6)}, of capacity 2; so 3 free units would be needed against the 2 allowed (at distance 3
  everything is paid). The batch-13 referee also found real counterexamples to the radius-2 rule at k = 8, 9 and to the radius-3 rule at
  k = 10, 11; in its examples the radius needed grows with k, but no rule of radius ≥ 4 has been refuted. (L_iso) holds on all of these
  with slack 13–35 (14 on the k = 7 path). Coordinates: in the batch-13 referee zip, `referee-batch13/counterexamples/x2_clean_k7.json`;
  rebuilt with exact signs by `code/p390/check_ce391.py` (log `code/p390/out/check_ce391.log`).

**Proposition 31.19 (no single-pair identity; batch 13).** The quantity b = n₃^iso − n₁ − 2n₀ (and likewise n₃^iso, Σc, Σ(c − 2),
b + Σe_R, U0) is not a function — linear or not — of the counts of local patterns of the (row, column) pairs the game does not use,
together with near-diagonal sign patterns and the inside/outside transition totals of the path: two real states with identical feature
vectors have different b (exact 2-row certificates, over ℚ and GF(2)). This does **not** exclude identities that use the game's own
pairs, multi-pair configurations or run quantities.

## 7. Evidence (not theorems)

- **Game ≤ 0** on every state computed: 14,696 census states (k ≤ 7, real and abstract), the 16-state family of 31.17, the 14,917
  states of the batch-13 part-A referee, about 2 M walk steps of earlier searches (in the P378 B-walks only accepted moves were tested,
  and the P385 walk states were not stored), and two unreviewed adversarial searches on real paths: (P391b) 307,570 steps at k = 8, 9, 10 started from near-tight
  k = 7 paths — at k = 8 the search reached the boundary game = 0 exactly (stored states with U0 = 2) and never went above it; and
  (P392) 333,330 steps climbing one size at a time — at k = 9 it reached game = 0 exactly on 8 stored states (U0 = 2) and never went
  above it; at k = 10 no step had exact game > 0, but the best verified value is −2 (two thirds of the k = 10 steps were scored by a
  loose upper bound, so the boundary there was not really tested). The census is known to miss hard cases at k = 7
  (Proposition 31.18 (b)).
- **(C″)** on all 2,362 census states with U0 > 0 and on 14,917 states of an independent referee (tight on 368 of these); the fractional
  packing LP equals ν₄ on all of them.
- **(L_iso)** on all data and on all adversarial searches of both batch-13 referees; tight (slack 0) on 302 census states.
- **Where the binding blocks sit.** Every census B3 with no shared port lies in row 1 (47 %), column k (47 %) or the corner B(1, k)
  (6 %); 136 of 32,923 have no port at all (hexagram pairs, 0.4 %); none lies in the interior. So the extra mass sits at the two ends of
  the path. (Random Gaussian configurations do have a few interior ones.)
- **A candidate rule that survives:** pay each isolated B3 from supplies in the same grid row or column, at any distance, plus 2 free
  units: passes all data, 629 stored search states (k = 7–11) and about 3.3 M adversarial steps (batch-13 referee).

## 8. What is not claimed

**Game ≤ 0 is not proved for any k**, and neither are (C″) and (L_iso); they hold on every state computed (§7). Conjecture P is proved
only at V = 9 (thirtieth addendum, Theorem 30.6), and R1\* only at V ≤ 9 and on the family Z_k. Proposition R is a one-way reduction: a
path with game > 0 would refute this route, not Conjecture P. The theorems of §§2–6 hold for every k; the census numbers in §7 are
statements about the states computed, not about all paths.

## 9. Files

- `records/` — P375, P376, P377, P378–P381a (P380/P381a: saving identity), P382–P389 as they were reviewed, and the four outcome
  registers (`register-batch10.md` … `register-batch13.md`). **The registers win over the records.** Also the unreviewed records P390
  (location census, k = 7 rebuild), P391 and P392 (searches at k = 8–10), marked as such in their headers.
- `data/` — `selA.json` (from P372; its first state is the example of Proposition 31.16) and `x2_clean_k7.json` (the path of
  Proposition 31.18 (b), from the batch-13 referee).
- `referee/` — the batch-10, 11, 12 and 13 (parts A and B) cold-review reports with the referees' code zips, the write-up review of
  this addendum, and the write-up reviewer's `par375.py` and `pfb2.py`.
- `code/` — `p375/`, `p377/` (both tables and their logs), `p378/` (walk and evaluator library), `p382/`–`p392/` drivers with logs and
  command lines; `p390/check_ce391.py`. Large data files are omitted; the referee zips rebuild what they need.
- `verify31.py` — reruns in a few seconds with Python 3 alone: the read-off of all 165 entries of Table 31.1 (single-valued; the
  unpriced values; the parity rule's block half, Proposition 31.14); the port-free B2 of Proposition 31.16 with exact signs; and the k = 7
  path of Proposition 31.18 (b) with exact signs (the five isolated B3 in column 7 and the B0 blocks). Rebuilding both tables from all
  23,808 chirotopes, Proposition R on random labels, the run lemma and the census numbers are rerun by the referees' own code in
  `referee/*.zip` (batches 10, 12 and 13).

## 10. How this was done

Found and proved in the Math Discovery sessions of 2026-12-11 (records P375–P391) by Claude (Opus 5.5; P377 and P386 by Fable 5.1), with
prereg entries before every computation. Checked by independent cold reviews in fresh sessions run by Laughing Bear: batch 10
(P375–P377), 11 (P378–P381a), 12 (P382–P384), 13 part A (P385–P386, Opus 5.5) and part B (P387–P389, Fable). P390 and P391 were not
cold-reviewed; P390's location census matches the batch-13 referee's, and its k = 7 rebuild reproduces the referee's counterexample. The
reviewers wrote their own code; their corrections are applied here and listed in `referee/`. Reviewer contributions used here: exact
integrality in Lemma 31.0, the table facts (T0)–(T3) and the run lemma, the realisation of all 6,662 pairs, the repaired step in Lemma
31.13, the narrow form of 31.16, the stronger form of 31.17, and the counterexamples of 31.18 (b). Not peer-reviewed. Responsibility for
errors is ours.
