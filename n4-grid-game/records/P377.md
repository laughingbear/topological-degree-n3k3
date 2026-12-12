# P377 — the grid labelling lemma is an exact finite "grid game": the window row is local, both local tables are chirotope-free, and the one missing input is a law for isolated three-crossing blocks (2026-12-11, 11:31–11:58 PT by the clock tool, Fable 5.1; code `math-lab/p377/`, runs in the PC kernel)

**Status.** §1 (Lemma I) is a finite exact statement proved by exhaustion (floating-point LP, all values half-integers; unreviewed). §2 (window table) is exhaustive over all 23,808 chirotopes (unreviewed). §3 (the reduction: game value ≤ 0 ⇒ Conjecture P) is a short hand argument from reviewed inputs plus the two tables. §4 (the game is exact and ≤ 0 on all data; window locality) and §5 (mutations) are evidence. **No proof of the grid labelling lemma.** The brief (`claude/fable-brief-P-grid-labelling-2026-12-11.md`) asked to prove it or find out exactly what extra input it needs; §6 gives that answer. Prereg: `math-lab/g1arch/prereg11.txt` (P377).

## 0. Results in one paragraph
- **Lemma I (interval formula), proved for all cycles of length ≤ 6 and weights in {−1, 0, 1}:** the local LP of one face cycle equals 2·(largest cyclic-interval weight sum) − (total weight), which is also the maximum over ±1 patterns with at most two sign changes. The only exceptions are the two fully alternating 6-cycles (LP 3, formula 2). 1,080 weight vectors, 2 exceptions.
- **The window row is local.** Assign every interior singleton S(s), s = 2..k−1, wholly to one of its two windows (bit μ_s). Then the window-chain LP equals the minimum over μ of the sum of single-window LPs: equality on all 792 (state, price-vector) rows tested, and, through the game below, on every state in the data. Splitting the singleton ½/½ is not enough (fails on about half the rows).
- **The window table is chirotope-free** (like P375's block table): the local value of a window depends only on which of a3, a4, b3, b4, Sl, Su cross, which of its two ports lie on its cycle, the port prices, and the two assignment bits. 956 rows, each a single value over the chirotopes.
- **The Grid Game (exact reduction).** Faces = blocks and windows on the tile grid; labels = τ ∈ {0,1} on every shared X/Y facet and μ ∈ {0,1} on every interior singleton; cost = Σ_faces (table value − nominal). **Game value ≤ 0 implies Conjecture P** (hand, §3). On the data the game value is exactly the P376 optimum minus k² (every one of 1,152 checked states) and is **≤ 0 on all 3,968 stored, 1,200 walk, 607 tight and 2,071 abstract-chirotope states.** The game uses no coordinates and no signs: only the six-label crossing pattern of each face.
- **What is missing (§6).** At every tight state the game has zero slack against **isolated B3 blocks** (three crossing tile pairs, no shared facet on the cycle): turning any port-free B2 or any B4 into an isolated B3 breaks the game on 100% of 1,007 trials, while turning a B2 with a port into a B3 with the same port never does (320/320). So the extra input is one geometric law: **the number of isolated B3 blocks is paid for by the window-row deficit (plus B1/B0 blocks).** Isolated B3 has a clean geometric meaning: the row triangle Δ_{2s−1} and the antipodal column triangle −Δ_{2t} are maximally interlaced (boundaries crossing six times, hexagram position; §6).

## 1. Lemma I — the interval formula (finite, exact; `lemmaI377.py`, `out/lemmaI377.log`)
**Setting.** A face cycle of length m ≤ 6 with facet weights w ∈ {−1, 0, 1}^m. Local LP: max Σ w_e η_e over |η_e| ≤ 1 and |η_a − η_b + η_c − η_d| ≤ 2 for every cyclically ordered 4-subset. (This is the parity LP restricted to one face, with the weights ι on H-facets and the prices on ports.)

**Lemma I.** For every m ∈ {3,4,5,6} and every w ∈ {−1,0,1}^m,
  LP(w) = 2·max_I Σ_{e∈I} w_e − Σ_e w_e  (I over cyclic intervals, the empty interval allowed),
except for m = 6 and w = ±(1,−1,1,−1,1,−1), where LP = 3 and the formula gives 2.

*Proof.* Finite: 1,080 weight vectors, each LP solved (HiGHS); every optimum is a multiple of ½ (0 exceptions), and LP = formula on 1,078 of them, the two exceptions as stated. (Referee note: the LP values are half-integers far from the tolerance; an exact-rational rerun is a five-minute check.) ∎

**Lemma I′ (hand).** The formula equals the maximum of Σ w η over ±1 patterns with at most two cyclic sign changes. *Proof.* Such a pattern is +1 on a cyclic interval I and −1 elsewhere (I empty or everything included), and its value is 2·w(I) − w(total). ∎

**Consequences.** (a) The LP relaxation of a face is exactly its "two-change" combinatorial value except on alternating 6-cycles. (b) By hand check (not needed, the tables are exhaustive) the block table of P375 is reproduced by the formula with the gluing-lemma weights: e.g. c = 3 with one anchored port: weights (−,+,−,+)·ι(H₁) consecutively, total 0, best arc 1, value 2; two ports: (−,+,−,+,−), total −1, best arc 1, value 3; B2 with all four ports priced: the alternating 6-cycle, the only place where LP (3) and formula (2) differ, which is the "+1" entry of P375's table.

## 2. The window table (exhaustive; `table377w.py`, `out/table377w.log`, 956 rows)
Window W(s), labels t₀…t₅ = a−1…a+4, a = 2s−1 (P370 dictionary): Sl = (a,a+2) = t₄t₅, a3 = t₂t₅, a4 = t₂t₃, b3 = t₀t₅, b4 = t₀t₃, Su = (a+2,a+4) = t₀t₁; ports X-upper t₁t₂ (price +τ·D_X, D_X = χ(t₃,t₄,t₅)) and Y-lower t₃t₄ (price −τ·D_Y, D_Y = χ(t₀,t₁,t₂)). Assignment bits σ_l, σ_u ∈ {0,1}: Sl carries weight ι·σ_l, Su carries ι·σ_u. Nominal = 2 + σ_l + σ_u (so that the window row's nominal is 3k − 2 whatever the assignment). Excess = local LP − nominal.
- Every one of the 956 (tile set, singleton set, ports, τ, σ) keys has a single excess value over all chirotopes (0 keys with two values).
- Readable regularities (from the log; all consistent with Lemma I): a window with 3 tile crossings and no port behaves like a B3 (excess +1 at σ = (0,0)); assigning a non-crossing singleton costs −1 (nominal up, value unchanged); assigning a crossing singleton whose ι is against the window's best arc also costs −1 (its weight splits the arc; e.g. tile a3a4b3 + Su: +1 → −1); a priced port on a window with ≥ 3 crossings gives −1 and on one with ≤ 2 gives +1, exactly P376's single-port law, and the P376 "exception" (Y port of W2/1 next to a B3) is simply the rows where the Y port is not next to a crossing H-edge (e.g. tile a3b3, sing Su, port Ylo: +1).
- One alternating 6-cycle also occurs in windows (e.g. tile a3b4, sing SlSu, both ports priced, σ = (1,1): excess −1 by the LP where the formula gives −2); harmless for upper bounds.

## 3. The Grid Game and the reduction (hand, from reviewed inputs and the two tables)
**Data of a state (abstract).** For every block (s,t): c ∈ {0..4} and which of Xlo = t₀t₁, Xup = t₁t₂, Ylo = t₃t₄, Yup = t₄t₅ are facets (a boundary one, with no partner face, is kept with price fixed to 0). For every window W(s): which of a3,a4,b3,b4,Sl,Su cross and which of its two ports are facets.
**Labels.** τ_Q ∈ {0,1} for every shared X/Y facet Q; μ_s ∈ {0,1} for every interior singleton (μ_s = 1: S(s) goes to W(s) as Sl, else to W(s−1) as Su; S(1) and S(k) are fixed).
**Cost.** Σ_blocks (table375 value − 2) + Σ_windows (table377w excess). **Game value** = min over labels.

**Proposition R (reduction).** For every generic path, Φ_P ≤ k² + (game value). Hence **game value ≤ 0 for all states (the grid labelling lemma in this form) implies Conjecture P.**
*Proof.* Fix labels. Split every shared X/Y facet Q into one copy per face with weights −τ_Q D_Q (lower) and +τ_Q D_Q (upper), which sum to 0, and every interior singleton into one copy per window with weights ι·(1−μ) and ι·μ, which sum to ι. By Lemma G (reviewed) these are all the facets shared between parity faces, so the split faces have disjoint variable sets. For any η feasible for the parity LP, Σ_H ι η = Σ_faces (the face's split objective at η|_face), and each term is at most the face's local LP. The face's local LP, as a function of the abstract data, is the table entry (tables exhaustive over all uniform rank-3 chirotopes on six labels; every real six-vector configuration is one of them). Summing the tables' nominals gives 2·#blocks + Σ_windows (2 + σ_l + σ_u) = k(k−1) + k = k². ∎

So the whole of Conjecture P now rests on a statement about a finite game on the grid with two finite rule tables. The only non-abstract ingredient is which abstract data (c, availability, window patterns) can occur together; that is where the geometry must enter (§6).

## 4. The game on the data (`game377.py`, logs `out/game377_*.log`)
`game377.py` builds the abstract data from a state, looks the costs up in the two tables and solves the game by a small MILP (one binary per face and label combination). It is compared with P376's geometric 0/1-price optimum (`flow376.solve01`, which solves the real LP dual with prices as variables).
| set | states | game = val01 − k² | game ≤ 0 |
|---|---|---|---|
| stored (p364 walks, V = 11/13/15/17) | 3,968 (every 8th checked: 200+132+114+50) | 496/496 | 3,968/3,968 |
| walks (p368 device walks) | 1,200 (every 6th checked: 200) | 200/200 | 1,200/1,200 |
| tight class A (P372 selA, selA2; LP = k²) | 607 (every 3rd checked: 203) | 203/203 | 607/607 |
| abstract chirotopes (P373 walk373_N10..16) | 2,071 (every 6th checked: 346) | 346/346 | 2,071/2,071 |
Maximum game value: 0 on every set. Since val01 ≥ LP and val01 = LP on all but 4 known states, the game is tight (= 0) exactly on the tight states.

**Window locality** (`wsplit377.py`, `out/wsplit377_stored.log`): 60 states (V = 13: 42, V = 15: 18), per state the price vectors τ = 0, the P376 optimum, every single window port, and 10 random 0/1 vectors on the window ports (792 rows). W_chain = min over μ ∈ {0,1} of Σ_s w_s on 792/792 rows; with μ fixed to ½: equality on 519/792 only (gap up to 2); with μ ∈ {0, ½, 1}: 792/792 (so ½ never helps). The game's agreement with val01 on 1,245 further states is the same statement again.

## 5. Mutations: where the game has no slack (`mutate377.py`, `out/mutate377_tightA.log`, all 607 tight states)
Change one face's abstract type, keep every shared-facet bit, re-solve the game from the tables alone.
| mutation (on tight states, game = 0) | V = 13 | V = 15 | V = 17 |
|---|---|---|---|
| port-free B2 → isolated B3 | — | 0/225 stay ≤ 0 | 0/309 |
| B4 → B3 with no ports | 0/13 | 0/240 | 0/220 |
| B2 with ports → B3, same ports | — | — | 320/320 stay ≤ 0 |
| B1 → B2, same ports | 11/11 | — | — |
| window: one more tile crossing | 8/8 | 272/274 | 99/308 |
So at a tight state every port-free over-full block is fatal and every over-full block with a port is harmless (it always finds a partner). The extra crossings in windows are mostly harmless at V = 15 and mostly fatal at V = 17 (the window row is the bank, P366).

## 6. What extra input the lemma needs (the answer to the brief)
1. **The abstraction is complete.** Nothing beyond the six-label crossing pattern of each face is needed to evaluate the bound: no ι signs, no D signs, no coordinates, and the window row needs no chain (0/1 singleton assignment is exact). A proof of P = a proof that the game is winnable for every pattern that a chirotope on N labels can produce.
2. **The game is not winnable for arbitrary patterns**, and the binding patterns are precisely the **isolated B3 blocks** (and, at V = 17, extra crossings in windows). Writing I = #isolated B3, game value = I + (game value of the same data with those blocks made B2). The missing geometric law is therefore of the form
   **(L) I ≤ (window-row deficit, as the window table measures it after optimal assignment and prices) + #B1 + 2·#B0 + (savings from partner paths),**
   and P366 already shows the window row must be treated as one global pool, not row by row.
3. **Geometric meaning of an isolated B3** (hand, from the edge dictionary of P368): the face cycle of a parity face is the intersection pattern of the row triangle Δ_s = (g_{2s−2}, g_{2s−1}, g_{2s}) with the antipodal column triangle −Δ'_t = (−g_{2t−1}, −g_{2t}, −g_{2t+1}): side–side crossings are the tile pairs, a vertex of one triangle inside the other is a port (p or r inside −Δ'_t: Xup/Xlo; −x or −z inside Δ_s: Yup/Ylo) or a private facet (q, −y), and crossings involving a chord (pr or −x−z) are the private chord facets t₁t₃, t₁t₅, t₀t₄, t₂t₄, t₁t₄. With c = 3 and no port, the only way to close the 6-cycle is H₁H₂H₃ + (chord–side) + (chord–chord) + (side–chord): **the two triangles are in hexagram position** (boundaries crossing six times, every vertex of each outside the other). Isolated B3 blocks are exactly the hexagram pairs (row triangle, antipodal column triangle) with the three side–side crossings on the tile. Windows are the same picture for the consecutive triangles Δ_s, −Δ'_{s+1}, which share the arc g_{2s}g_{2s+1}.
   So law (L) is a statement about a spherical polygon γ and its antipode: **how many (row triangle, antipodal column triangle) pairs can be in hexagram position, against how far the consecutive pairs fall short of their nominal.** The parity identity c(s,t) ≡ (#ports of the block) + [chord–chord facet] (mod 2) is the local shadow of this picture (each vertex of the cycle has even degree).
4. **What does not work** (do not repeat): any accounting that pays an isolated B3 from deficits in its own row or column (P366), uniform prices (P375), plain induction (P366). What has not been tried: a global count of hexagram pairs along the two interleaved triangle fans of γ (e.g. via the winding/turning structure of γ against −γ in ℝP², where the crossing pairs are the antipodal self-intersections of the projected polygon).

## 7. Proved / not proved
- **Proved (finite exact, unreviewed):** Lemma I (1,080 cases). **Hand (trivial):** Lemma I′. **Hand (from Lemma G and the tables):** Proposition R.
- **Exhaustive (unreviewed):** the window table (23,808 chirotopes, 956 keys, all single-valued).
- **Evidence:** window locality (792 rows + 1,245 states through the game); game ≤ 0 on 7,846 states; the mutation table.
- **Not proved:** the grid labelling lemma (game value ≤ 0 for all chirotopes/paths), law (L), Conjecture P.

## 8. Next steps
1. **(Opus, small) Hexagram census.** For every state, list the hexagram pairs (isolated B3) by (s, t) and the window excesses after optimal labels; test candidate laws (L): per row s, per column t, per "band" |t − s|, and the parity law Σ_t c(s,t) ≡ σ_s + [−g_{2k+1} ∈ Δ_s] + (chord crossings of row s) from §6.3 (it is a theorem; check it, then use it to tie #odd tiles per row to the singleton and the chord facets).
2. **(Fable, hand) Law (L) from the two triangle fans:** bound the number of hexagram pairs by the shortfall of the consecutive pairs. Suggested first statement: in each row s, the hexagram pairs (s, t) force the chord pr of Δ_s to be crossed by −γ at least once per pair, and the window row "sees" the row through the singleton S(s), which is exactly the containment −g_{2s+1} ∈ Δ_s (the first odd vertex of −γ after the row's own labels), while the Y facets of the row are the containments −g_{2t+1} ∈ Δ_s for t ≥ s+1. The inside/outside sequence of these odd vertices along −γ, the side–side crossings (tiles) and the chord crossings (private facets) are tied by the parity identity of §6.3 column by column. Test on data before proving.
3. **Cold review (batched):** Lemma I (ask for an exact-rational rerun), the window table, Proposition R, with P375/P376. Everything downstream depends on Proposition R, so it should be reviewed before further building (per Bear's 12-11 preference).

## Files (`math-lab/p377/`)
`lemmaI377.py` (69cce1bc…), `table377w.py` (a38e5781…), `wsplit377.py` (9f4647da…), `game377.py` (6ddb5bef…), `mutate377.py` (fd5bf77e…); `p377_logs_data.tar.xz` (SHA256 c778535a…a8ec), unpacked in `out/`: `lemmaI377.log`, `table377w.log` (the full window table), `wsplit377_stored.log/.json`, `game377_{stored,walks,tightA,chiro}_{chk,all}.log`, `game377_tightA_all.json`, `mutate377_tightA.log`. Every log records its command line. The scripts import `p376/flow376.py`, `p375/price375.py`, `p373/chiro373.py` and the referee's `reflib8.py`; the block table is read from `p375/out/table375.log`, the window table from `p377/out/table377w.log`. Run in the PC kernel (scipy 1.15.3); the device shell has no scipy.
