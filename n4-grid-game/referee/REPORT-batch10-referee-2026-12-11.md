# Referee report — batch 10 (P375–P377), 2026-12-11

Package checked: `batch10-review-2026-12-11-package.zip`, SHA256 `f25a2b8e4142d491290903fe7389ba53a1b7aacbb24d1e9ead139d7276a2cd57` (matches the prompt).
Own code and logs: `referee-batch10-2026-12-11.zip` (`sh run_all.sh` from any folder, about 3–4 minutes, python3 + numpy + scipy). Tested from a fresh unpack in an unrelated folder; every log reproduced.

## Plain summary

- **Proposition R is correct, and "game value ≤ 0 for every path ⇒ Conjecture P" is now PROVED.** It assumes only the section-0 inputs. I re-checked Lemma G myself as set combinatorics. Both local tables were recomputed exactly with my own code and agree with the shipped logs key by key.
- **The game is only a sufficient condition.** It is not equivalent to Conjecture P. On 37 stored states the game sits 1 above LP − k² (always with LP = k² − 2). Record 3 §6.1 says "a proof of P = a proof that the game is winnable". That wording is too strong.
- **"Isolated B3" is used with two different meanings, and the mismatch matters for the next step.** The hexagram picture is correct for a B3 with *no port at all*. The game penalises every B3 with no *shared* port, and that includes boundary blocks whose only port has no partner face. On the 607 tight states there are 2,176 such blocks, and only 9 of them are hexagrams. The other 2,167 are boundary B3s: row s = 1 with only the port Xup, or column t = k with only the port Ylo. A law about hexagrams alone cannot pay for those.
- There are several small numerical errors in record 3: "max game 0 on every set", "1,152 states", "all but 4 states". None of them affects a theorem.

## Verdicts

| Claim | Verdict | Basis |
|---|---|---|
| 1a Lagrangian split | **CONFIRMED** | Hand check. Validity needs only that the weights of each facet sum to its true objective weight. The sign law is not needed for validity. |
| 1b Block table | **CONFIRMED (wording fix)** | OWN exact computation over all 23,808 chirotopes: 165 keys, all single-valued, identical to `table375.log`. "600" is the number of distinct (cycle, ι, D) patterns, not the number of keys (E6). |
| 1c Sign-restricted / 0/1 prices (evidence) | **CONFIRMED as evidence** | OWN check: sign-restricted optimum = Φ_P on 202 states. The τ ∈ {0,1} bound ≤ k² follows from game ≤ 0 on all 8,696 states. Authors' scripts were rerun on subsets. |
| 2a Lemma I | **CONFIRMED** | OWN exact computation (exact vertex sets of the polytopes P_m) on all 1,080 vectors: exactly the 2 stated exceptions. In fact all LP values are integers (every P_m with m ≤ 6 is a 0/±1 polytope). |
| 2a Lemma I′ | **CONFIRMED** | Hand check, and code. |
| 2a Is Lemma I needed by Prop R? | **No** | The tables are exhaustive. Lemma I is explanatory only. |
| 2b Window table | **CONFIRMED** | OWN exact computation: 956 keys, all single-valued, identical to `table377w.log`. Coverage is complete. |
| 2c Proposition R | **CONFIRMED — PROVED** | Checked line by line (§1 below). Tested: no violation of game ≥ LP − k² on 8,696 states. On 17,392 random label vectors, split LP = k² + table cost exactly. |
| 2d Game evidence | **CONFIRMED WITH FIXES** | game ≤ 0 on every state (own game, own LP). The game matches the shipped / oracle values on 2,290 states. E3, E4, E5. |
| 2e Window locality | **CONFIRMED as evidence; not used in Prop R** | OWN check: 714/714 rows. |
| 2f Geometric dictionary | **CONFIRMED for "no port at all"; record's usage CORRECTED** | Hand proof plus exhaustive check over 23,808 chirotopes plus 1,914 blocks on data. E1: the game's "isolated" is a different class. |
| 2g Mutation table | **CONFIRMED as evidence** | OWN game: port-free B2→B3 breaks the game 389/389. B2 with a shared port → B3 never breaks it (111/111). Latent condition issue in `mutate377.py` (E8). |
| 3 P376 | **NOT CHECKED in substance** | Evidence only, superseded by the window table. `flow376.py` was rerun on a subset and runs as logged. |
| §6 "missing input" | **CORRECTED** | The reduction is one-way (E2). The definition of I is wrong for the hexagram reading (E1). (L) is not yet a precise statement. See §8. |

## 1. Proposition R, line by line (item 1)

**Setting used.** I used only CLAIMS §0: the definitions, F1, the parity LP and Lemma G. I re-derived Lemma G independently (below).

**(a) The split is a valid upper bound for every label choice.**
- Fix τ ∈ {0,1} on every shared X/Y facet on the cycles, and μ ∈ {0,1}^{k−2}.
- The split LP has one variable per (face, facet) for facets that lie in two parity faces, and one variable otherwise.
- Its objective puts:
  - ι on every tile H-facet;
  - ι·μ_s on the copy of S(s) in W(s), and ι·(1−μ_s) on the copy in W(s−1);
  - ι on S(1) in W(1) and on S(k) in W(k−1);
  - −τD on the lower copy and +τD on the upper copy of each shared X/Y facet;
  - 0 on everything else.
- Take any η feasible for the parity LP and set every copy equal to η. Each face's constraints are exactly that face's own 4-term relations and the box, so this point is feasible for the split LP. Its objective is Σ_H ιη, because the weights of each facet sum to its true weight. Hence Φ_P ≤ split LP.
- **This step does not use the sign law.** Any real weights that cancel give a valid bound. D only has to be the same number in both copies. It is, because D_Q = χ of a fixed triangle of labels (Δ_{2t} for X(s,t), Δ_{2s−1} for Y(s,t)), which is the same global sign in both faces.

**(b) What Lemma G is needed for.**
- The weight bookkeeping must be right: a tile H-facet must lie in one parity face only, or its ι would be counted twice. A singleton must lie in exactly the two windows the split assumes.
- After splitting, the faces must share no variable, so that the split LP is the sum of the face LPs. Strictly, a sum of local maxima bounds the joint maximum even with sharing, so validity needs only the bookkeeping.

My check (`item2b`, k = 2..12): a facet lies around the parity face T iff its complement 4-set Q ⊂ T. So "shared" means "Q lies in two parity 6-sets", which is pure set combinatorics and does not depend on the chirotope. Results:
- no 4-set lies in three parity faces;
- the shared 4-sets are exactly X(s,t) (faces (s,t) and (s+1,t)), Y(s,t) (faces (s,t) and (s,t+1)) and the singletons S(s) (faces W(s−1) and W(s));
- no tile H-facet is shared;
- S(1) and S(k) each lie in one face only;
- a block contains exactly its 4 tile pairs, and a window exactly its 6 pairs.

**Boundary cases.** A block's Xup has a partner iff s ≥ 2; its Ylo has a partner iff t ≤ k−1; its Xlo and Yup always have partners. A window's Xup has a partner iff s ≥ 2; its Ylo has a partner iff s + 2 ≤ k. A window's t₀t₁ and t₄t₅ are the singletons Su = S(s+1) and Sl = S(s), so a window plays the roles X-upper and Y-lower only. All 880 block ports and 132 window ports at k = 2..12 pass. Partnerless ports are private facets (weight 0), so "τ fixed to 0" is correct.

**(c) Each face's local LP is exactly the table entry for its key.**
- The face's local LP is a function of χ restricted to its 6 ordered labels, together with the labels τ and σ.
- Which edges are facets, the cycle order, every ι and both D's are all read from that restriction. I derived the edge dictionary from S_ij = {i−1, i, j−1, j} and checked it in code for every face, k = 2..12:
  - block: (a,b) = t₂t₅, (a,b+1) = t₂t₃, (a+1,b) = t₀t₅, (a+1,b+1) = t₀t₃, with ι = −χ(t₁t₃t₄), −χ(t₁t₄t₅), −χ(t₂t₃t₄), −χ(t₂t₄t₅);
  - block ports: Xlo = X(s,t) with this block as lower face; Xup = X(s−1,t) upper; Ylo = Y(s,t) lower; Yup = Y(s,t−1) upper; D_X = χ(t₃t₄t₅), D_Y = χ(t₀t₁t₂);
  - window: Sl = t₄t₅ with ι = −χ(t₁t₂t₃); Su = t₀t₁ with ι = −χ(t₃t₄t₅); a3, a4, b3, b4 as claimed;
  - window ports: Xup = X(s−1,s+1) upper, D = χ(Δ_{2s+2}) = χ(t₃t₄t₅); Ylo = Y(s,s+1) lower, D = χ(Δ_{2s−1}) = χ(t₀t₁t₂).
- In every one of the 8,696 states, the code also asserts that the ι of every H-edge read inside a face equals the global ι_ij.
- **No hidden dependence.** The block table stays single-valued when D_X and D_Y are dropped from the key: 564 keys with D collapse to 165 keys without D, with no conflicts.
- The restriction is a uniform chirotope on 6 labels. That set has 23,808 members, and the tables cover all of them (§2).
- Direct test (R2): for 17,392 random label vectors on the 8,696 states, I built the split LP from the actual cycles and solved it globally (HiGHS). It equals k² + Σ table costs every time.

**(d) Nominal sum.**
- Blocks contribute 2·(k−1)(k−2)/2 = (k−1)(k−2).
- Windows contribute Σ(2 + σ_l + σ_u) = 2(k−1) + k. Every singleton, crossing or not, goes to exactly one window: S(1) to W(1), S(k) to W(k−1), and S(s) by μ_s.
- Total: (k−1)(k−2) + 2(k−1) + k = k². ✓ The record's "k(k−1) + k" is the same number.
- Tiles and singletons partition all pairs (checked for k ≤ 12).

**(e) Empty cycles.** If the complement of T is not a face, the cycle is empty: 11,904 of the 23,808 chirotopes. The table then gives value 0 − nominal, which is correct.

**Conclusion.** For every generic path, Φ_P ≤ k² + game value. Since every 6-label chirotope's edge graph is empty or one simple cycle (checked for all 23,808), the same holds for every uniform rank-3 chirotope on N labels. **"Game value ≤ 0 for every path ⇒ Conjecture P" is PROVED.** Its inputs are CLAIMS §0 (F1, the parity LP definition, Lemma G, which I re-verified) and the two tables (now independently verified exactly). The batch-9 sign law is not needed for this implication.

**Test R1 (refutation search).** I compared my own game, solved exactly by a row-by-row dynamic programme (identical to brute force on all 2,075 states with k = 4), with my own parity LP:
- all 3,968 stored states;
- all 607 tight states;
- all 1,200 device-walk states;
- all 2,071 abstract-chirotope states;
- 850 bw369 walk states.

game ≥ LP − k² held on all 8,696. **No violation.** My LP agrees with the batch-8 referee's `reflib8` (oracle) on 183 states.

## 2. Tables (item 2, OWN)

- **Chirotopes.** My GP enumeration uses all 3-term relations, in every order and with every pivot, and finds 23,808. Independently, 3,000 random real configurations, closed under relabelling × reorientation, meet 4 orbits and give the same 23,808. So every one is realisable, consistent with batch 9.
- **Exact LP.** I enumerated the vertices of the one-cycle polytope P_m exhaustively, over all m-subsets of constraints, and re-verified each one exactly: P₃ 8, P₄ 14, P₅ 22, P₆ 36 vertices, all with integer coordinates. The local LP is then the maximum over vertices, in exact rationals. This matches HiGHS on 1,200 random objectives.
- **(a) Single-valuedness.** Blocks: 165 keys (c, ports on the cycle, priced ports), 0 multi-valued. Windows: 956 keys, 0 multi-valued.
- **(b) Key-by-key comparison.** Own keys = shipped keys, with 0 value mismatches for both tables. The shipped `table375.log` has 201 rows for 165 keys, because the port list follows the cycle direction. Duplicate rows agree.
- **(c) Coverage.** Every price vector appears for every (c, ports) that occurs, and every price × σ for windows. Every face of a real or abstract state has a restriction among the 23,808, so its key is in the table. My game never missed a key on 8,696 states.
- **(d) Dictionary.** Derived and checked as in §1(c).
- The P375 claim "interval formula on 1,544 of 1,548" is confirmed: 600 patterns give 1,548 (pattern, τ) cases, with 4 exceptions, all alternating 6-cycles.

## 3. Lemma I (item 3, OWN)

- All 1,080 vectors were solved exactly. LP = formula except m = 6, w = ±(1,−1,1,−1,1,−1), where LP is 3 and the formula gives 2. The values are integers.
- Lemma I′ by hand: a ±1 pattern with at most 2 cyclic sign changes is +1 on a cyclic interval I and −1 elsewhere (cyclic change counts are even). Its value is 2w(I) − w(total). It is feasible, since any 4 positions in cyclic order see at most 2 changes. So formula ≤ LP always. Confirmed by code on all vectors.
- The authors' `lemmaI377.py` rerun gives a log identical to the shipped one.
- **Not needed by Proposition R.**

## 4. The game on data (item 4, OWN)

| set | states | game ≥ LP − k² | game = LP − k² | game ≤ 0 | max game |
|---|---|---|---|---|---|
| stored | 3,968 | 3,968 | 3,931 | 3,968 | −1 |
| tight (selA + selA2) | 607 | 607 | 607 | 607 | 0 |
| device walks (p368) | 1,200 | 1,200 | 1,200 | 1,200 | −5 (V = 11) … −29 (V = 17) |
| abstract chirotopes (p373) | 2,071 | 2,071 | 2,071 | 2,071 | 0 |
| bw369 walks (every 4th) | 850 | 850 | 850 | 850 | −1 |

- **Comparison with the authors' values.** My game equals the shipped `game377_tightA_all.json` on all 607 tight states. It also equals `game377.py`, run as an oracle, on 992 stored and 691 chirotope states. That is 2,290 states with 0 mismatches.
- **Comparison with the true LP.** The 37 states where game ≠ LP − k² (36 at V = 17, 1 at V = 15) all have LP = k² − 2 and game = −1. game = 0 ⟺ LP = k² on all 8,696 states.

## 5. Lagrangian split and 1c (item 5)

- **1a.** Correct (§1a). The only requirement is cancelling weights. The sign law motivates the sign choice but does not affect validity.
- **1c (evidence).** My own sign-restricted LP has τ ∈ [0,1] eliminated by minimax: max_η Σιη + Σ_Q min(0, D_Q(η_up − η_lo)), with singletons coupled. It equals Φ_P on 100 stored and 102 tight states.
- The 0/1 claim (≤ k²) follows on all 8,696 states from game ≤ 0, because coupling singletons can only lower the bound.
- I reran `signlp375.py` (stored, every 200th) and `milp375.py` tau01 (walks, every 100th). Both produce the logged pattern (UB = LP, value ≤ k²).

## 6. Window locality (item 6)

**Not used in Proposition R.** Prop R fixes μ and decouples the singletons, which is a relaxation, so no chain statement is needed.

Spot check (OWN): window-chain LP with prices on the window ports, against min over μ of Σ single-window table values. I tested 80 stored states with τ = 0, each single port, and 5 random vectors (714 rows). Equality held on 714/714. I reran `wsplit377.py` on a subset; it reproduces the logged pattern.

## 7. Geometric dictionary (item 7)

**Hand derivation.** Let p, q, r = g_{t₀}, g_{t₁}, g_{t₂} and −x, −y, −z = −g_{t₃}, −g_{t₄}, −g_{t₅}. A 4-set crossing means its dependence has positive coefficients. A 3+1 split is "a vertex inside the other triangle"; a 2+2 split is "two arcs cross".

| edge(s) | 4-set split | meaning |
|---|---|---|
| tile edges t₂t₅, t₂t₃, t₀t₅, t₀t₃ | 2+2 | pq or qr crosses −x−y or −y−z (side–side) |
| Xlo = t₀t₁ | 3+1 | r inside −Δ′ |
| Xup = t₁t₂ | 3+1 | p inside −Δ′ |
| Ylo = t₃t₄ | 3+1 | −z inside Δ |
| Yup = t₄t₅ | 3+1 | −x inside Δ |
| t₀t₂ | 3+1 | q inside −Δ′ (private) |
| t₃t₅ | 3+1 | −y inside Δ (private) |
| t₁t₃, t₁t₅, t₀t₄, t₂t₄ | 2+2 | side–chord crossings |
| t₁t₄ | 2+2 | chord–chord crossing |

**Parity identity.**
- A segment crosses the boundary of a spherical triangle an odd number of times iff exactly one endpoint is inside. Applied to the path pq ∪ qr: c + #{t₂t₄, t₀t₄} ≡ [p in] + [r in] = #X-ports.
- Likewise for −x−y ∪ −y−z: c + #{t₁t₃, t₁t₅} ≡ #Y-ports.
- The total number of boundary crossings is even: c + #side–chord + [t₁t₄] ≡ 0.
- Adding the first two and subtracting the third: **c ≡ #ports + [t₁t₄] (mod 2)**. ✓
- Exhaustive check: holds on all 11,904 chirotopes with a cycle. Data check: holds on all 1,914 blocks with a cycle in 200 states.

**No-port B3 ⇒ hexagram.**
- With c = 3 and no port, the two tile endpoints of degree 2 are saturated. The only remaining non-port edges force the cycle tile, tile, tile, side–chord, chord–chord, side–chord. Example: missing t₀t₃ forces t₂t₅, t₅t₀, t₀t₄, t₄t₁, t₁t₃, t₃t₂.
- That gives 6 crossings and no containment (t₀t₂, t₃t₅ absent): a hexagram.
- Exhaustive: 8 chirotopes are B3 with no port, and all 8 are hexagrams. Hexagrams also occur with c = 2 (4 chirotopes), so the qualifier "three side–side crossings on the tile" is needed, and the record has it.
- Data: 4/4.

**But see E1.** The B3s that the game actually penalises are mostly not hexagrams.

## 8. Evidence logs and the "missing input" (item 8)

**Logs against scripts.**
- `lemmaI377` reruns identically.
- `signlp375`, `milp375`, `wsplit377`, `flow376` and `game377` run on subsets as logged.
- My own recomputation replaces the evidence claims of 2d, 2e, 2g and 1c as described above.
- **Evidence only:** 1c, 2d, 2e, 2g, all of P376, and the "readable regularities" of the window table. I checked the examples quoted in record 3 §2 against my own table: they hold.

**The missing input (record 3 §6).**
1. **The reduction is one-way (E2).** Proposition R gives game ≤ 0 ⇒ P. It does not give P ⇒ game ≤ 0. The game is strictly weaker than the LP on 37 stored states. Nothing excludes a path with LP ≤ k² and game = +1. "Prove game ≤ 0" is a sufficient strategy, not a reformulation of P.
2. **The identity "game = I + game(those B3 made B2)" is correct**, provided I counts B3 blocks with no *shared* port. In the table, c = 3 unpriced is +1 and c = 2 unpriced is 0 for every port set; such a block carries no label.
3. **With that I, the geometric reading is wrong for most blocks (E1).** I = I_hex + I_bdry:
   - I_hex = B3 with no port at all (hexagram pairs);
   - I_bdry = B3 whose ports are all partnerless. These are row-1 blocks with only Xup, meaning g₀ lies inside −Δ′_{2t}, and column-k blocks with only Ylo, meaning −g_{2k+1} lies inside Δ_{2s−1}.
   - On the tight states: I_hex = 9 and I_bdry = 2,167. On every 4th stored state: 11 and 1,497.
   - A law (L) about hexagram pairs alone cannot pay for the binding blocks seen in the data. The boundary class has its own clean geometric meaning: the two end vectors g₀ and −g_{N−1} lie inside antipodal triangles. It may be the easier half.
4. **(L) is not yet a statement.** "Savings from partner paths" is undefined. The exact statement is game ≤ 0 itself. The record's preferred test (P366: the window row as one pool) is a reasonable way to look for a sufficient inequality.
5. The record's claim that windows with an extra crossing are mostly fatal at V = 17 is evidence only (mutation log); I did not recheck it.

## 9. Errors and their locations

- **E1 (substantive).** Record 3 §0 ("isolated B3 blocks (three crossing tile pairs, no shared facet on the cycle)"), §6.2–6.3 ("Isolated B3 blocks are exactly the hexagram pairs") and §8 steps 1–2 use "isolated" for the no-shared-port class. This is also how `game377.py` and `price375.py` count `iso3`. The hexagram theorem holds only for the no-port class, which is CLAIMS 2f's definition. On tight states the two classes have 2,176 and 9 members. **Fix:** define I_hex and I_bdry separately and run the census (next step 1) on both.
- **E2 (overstatement).** Record 3 §6.1: "A proof of P = a proof that the game is winnable …". Should read: game ≤ 0 is sufficient for P. On 37 stored states the game is 1 above LP − k².
- **E3.** Record 3 §4: "Maximum game value: 0 on every set". Wrong: stored max −1, walks max −5 to −29. This is the logs' running-max artifact noted by the packager.
- **E4.** Record 3 §4 last sentence: "val01 = LP on all but 4 known states". The 4 comes from P375's sampled run of 1,018 states, where it is correct for that sample. On the full stored file, game exceeds LP − k² on 37 states. The conclusion "game = 0 exactly on tight states" still holds on all 8,696.
- **E5.** Record 3 §0: "1,152 checked states". §4 and CLAIMS 2d have 1,245 = 496 + 200 + 203 + 346.
- **E6 (wording).** CLAIMS 1b and P375: "600 distinct patterns" are (cycle, ι, D) patterns. The table has 165 keys (201 log rows).
- **E7 (wording).** Record 3 §1 / CLAIMS 2a: the LP optima are "multiples of ½". In fact they are integers: every P_m with m ≤ 6 is integral.
- **E8 (latent, no effect on the logged numbers).** `mutate377.py`, test "B2(ports)→B3 same ports": the condition `fc['ports']` is true also when all ports are partnerless (`None`), and such a mutation always adds +1. On the tight states (every 3rd) no B2 has only partnerless ports, so the logged 320/320 is unaffected.

## 10. What is now PROVED and what may be built on

**PROVED** under CLAIMS §0 (definitions, F1, parity LP, Lemma G, with Lemma G also re-verified here combinatorially for k ≤ 12 and its general form being the reviewed batch-8 lemma):
- Lemma I and I′ (finite, exact).
- The block table and the window table (exhaustive, exact).
- **Proposition R: Φ_P ≤ k² + game value for every generic path, and for every uniform chirotope on N labels.**
- Hence: **if the grid game value is ≤ 0 for every path, Conjecture P holds**, and with it R1* and the constant 1/8 via the reviewed chain.
- The parity identity c ≡ #ports + [chord–chord] (mod 2).
- A B3 with no port on its cycle is exactly a hexagram pair.

**Safe to build on:** Proposition R and both tables as the reduction; the game as a finite target; the row-DP structure (the game has an exact transfer-matrix solution).

**Not safe:**
- treating the game as equivalent to P;
- identifying the game's binding blocks with hexagram pairs;
- the record's E3–E5 numbers.

**Open:** game ≤ 0 for all paths (the grid labelling lemma), law (L), Conjecture P for V ≥ 11.

## Suggested next path

1. **Cheap falsification test first (Opus, small).** Run a mutation or annealing walk on chirotopes that maximises game value, and separately maximises game − (LP − k²).
   - Any chirotope with game > 0 kills the route while leaving P open.
   - Any state with game > LP − k² + 1 shows how loose the game can be.
   - This protects the proof effort before Fable time is spent.
2. **Redo the "hexagram census" with I = I_hex + I_bdry** and test candidate inequalities on both parts separately. The boundary part involves only the two end vectors g₀ and −g_{N−1}, so it may admit a direct counting argument.
3. Only then attempt law (L) by hand, stated as an exact inequality whose sum gives game ≤ 0.
