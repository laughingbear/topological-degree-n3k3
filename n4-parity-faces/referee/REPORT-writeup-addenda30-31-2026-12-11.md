# Write-up review of Addenda 30 (n4-parity-faces) and 31 (n4-grid-game) — 2026-12-11

Reviewer: Claude (Opus 5.5), fresh session, run by Laughing Bear. Package `addenda30-31-writeup-review-2026-12-11.zip`, SHA256
`48a13b15709f96905f9fc4078752b3f1858c2d7752134216c0c180023ffba572` (computed here; no reference SHA was found next to the zip, so please
compare it with the one you hold). All 685 files listed in the package's own `MANIFEST.sha256` pass it.

Read: `SOURCES.md`, both drafts, the seven outcome registers (batches 6, 8, 9, 10, 11, 12, 13, as project docs), the seven referee
reports in `referee/` plus the batch-13 part-A report (project doc), the records the drafts cite (P358, P360, P361, P364, P366, P372,
P377, P391 in full or in the relevant sections), the published twenty-eighth and twenty-ninth addenda (`math-lab/add28/`, `add29/`; the
package copy of the 29 README is byte-identical to `add29/`), and the logs in `code/`.

Own checks (scripts in `math-lab/writeup30-31-review/`):
- **Block-table parity, full read** (`par375.py` on `p375/out/table375.log`, identical to the package copy): 165 entries over 46
  (c, ports-on-cycle) keys, all single-valued. Unpriced −2, −1, 0, +1, 0 for c = 0..4; B4 never has a port. Change on pricing: B0 +1, +2;
  B1 +1, +2, +1; B2 +1, {0, +2}, +1, +1; B3 −1, 0. **Exactly one entry has change ≢ #priced ports (mod 2): B2 with all four ports
  priced (+1).** This closes the one gap the batch-13 part-A referee left open (its B4/A7: "becomes PROVED once the full table375 is
  read"), so Proposition 31.14 is now fully proved.
- **A named state for Proposition 31.16** (`pfb2.py`): P372 `selA.json`, index 0 (V = 15, k = 6, class A, parity LP 36 = k²): all 364
  triple determinants exact (from the stored floats as rationals) and nonzero; block B(1, 5) has c = 2 and none of Xlo, Xup, Ylo, Yup
  on its cycle. (Indices 1, 2 likewise; `selA2.json` indices 56–58 have the port-free B2 at B(1, 4).)
- Reran `code/p364/check_partA.py 16`: 0 failures (Lemmas 30.3a–d, k ≤ 16).
- Logs checked against the drafts: `p361/check_z*.log` (objectives 37, 55, 77, 103, 133, 167, 205 for N = 14..26, all checks True),
  `p364/check_cert_V9_par_*.log` (241/241, cost ≤ 8, weights all 1; windows 343 = 166 + 177, end block 167),
  `p390/out/check_ce391.log` (N 16, 560 triples, 0 zero determinants, U0 −13, n₃^iso 5, slack 14, 3 free units needed at radius 2),
  `p390/out/loc390.log`, `p391/out/*.log` (P391b steps 75,844 + 63,956 + 49,790 + 51,575 + 31,684 + 34,721 = 307,570).

**Corrected READMEs** with every fix below applied: `README-n4-parity-faces-fixed.md`, `README-n4-grid-game-fixed.md` (diffs:
`diff-addendum30.patch`, `diff-addendum31.patch`). The fix list gives each replacement text; the fixed READMEs are the reference
wherever a replacement is long.

---

## Verdicts

| addendum | verdict |
|---|---|
| **30** (n4-parity-faces) | **READY AFTER THE LISTED FIXES.** No theorem is wrong. Four statements say more than the registers: the §1 equivalence (R1\* is stated as Φ_face ≤ k², which is only sufficient), Proposition 30.13 (stated for all k, computed for N ≤ 12/16), the §8 sentence "k² reached only at U = k²" (refuted later by P372), and Theorem 30.2's attribution (the sphere list was certified by the batch-5, not the batch-6, referee). One citation is wrong (30.2 points to P358's fractional certificates, the theorem uses P360's weight-1 file), one cross-reference is wrong (30.11 → 30.16 should be 30.18), one definition is wrong (F\*'s end triangle Δ_n should be Δ_{n−1}). `verify30.py` and §9 must exist before publishing. |
| **31** (n4-grid-game) | **READY AFTER THE LISTED FIXES.** All proofs check. Must fix: the claim that "every fixed-radius pairing rule" is refuted (only radius 2 and 3 are), §8 ("open beyond V = 9" implies game ≤ 0 is known at V = 9; "nothing for k ≥ 8 except evidence" contradicts the all-k theorems), the exact statement of Lemma 31.5, 31.17 attaching one spider to "every labelling", and the unreviewed status of P391 in §7 and the intro. `verify31.py` and §9 must exist before publishing. |

---

## 1. Faithfulness: every numbered statement against its register

✓ = matches its register. "Fix n" refers to the fix list in §8.

### Addendum 30
| stmt | register entry | status |
|---|---|---|
| §1 setting | b5 D1–D4 (Thm 29.4); 29.2(d) | **Fix 30-2**: "R1\* is Φ ≤ k² with Φ = max over admissible η" is wrong; R1\* ⟺ max over *realisable* patterns ≤ k²; admissible gives Φ_face ≥ Φ, a sufficient condition |
| 30.1 Fact, weak duality | b6 3a, 3b, E10 | ✓ |
| 30.2 | b6 P1; 3c, 4a, 4b, 5a | **Fix 30-3**: wrong file (P358 = fractional, 6-term; the weight-1 window+end-block list is P360 `cert_V9_Fstar.json`); sphere list certified by the batch-5 reviewer, not "redone by the batch-6 referee" (b6 redid the 1,821,120 labellings); it is the last sentence of Theorem 29.6 |
| 30.3a–d | b8 Theorem A (Z1, Z2, A1–A4) | ✓ (say "of Z_k" in 30.3c/d) |
| 30.4 | b8 §1 Theorem A | ✓; drop the cosmetic-fix note; the Φ_face(Z_6) = 29 remark is an unreviewed MILP value (Fix 30-4) |
| 30.5 Lemma G | b8 Lemma G + E3 | ✓ statement; proof wording (Fix 30-5) |
| Conj P, P′ | b8, P364 §3 | ✓ (define Φ_P here, Fix 30-6) |
| 30.6 | b8 §1 (P at V = 9), E7 | ✓; "the middle window T(2,5) is never needed" is misleading (T(2,5) is not a parity face) (Fix 30-7) |
| Consequence (duality) | b8 report §4.3 ("standard Lagrangian decomposition") | ✓ |
| 30.7 | b8 Z2 | ✓ |
| F\* | b8; P361 | **Fix 30-8**: end triangle is Δ_{n−1} = {N−3, N−2, N−1}, not Δ_n (Δ_n would contain label N) |
| 30.8 | b8 §1, E5, E6 | ✓ (numbers checked) |
| 30.8 remarks | — | fit and variant LPs are floating-point, unreviewed (Fix 30-9) |
| 30.9 | b6 5b | ✓ |
| 30.10 | b6 2b, E7 | ✓ |
| 30.11 | b9 "unrestricted sign law false" | **Fix 30-10**: cross-ref 30.16 → 30.18; the 368 count has no recorded command (b9 correction 5): use the reproducible 394/1,342 |
| 30.12 | b6 P2, E1, E9 | **Fix 30-11**: cell definition missing (⟨check⟩); "partition" of overlapping cells; "exactly three good crossing pairs" is ambiguous (must be: exactly three crossing pairs, all good); "(odd tails, §3)" → 30.13 |
| 30.13 | b6 1b, E2; b8 3b | **Fix 30-12**: stated for all k; only computed (N = 6..12 for U, Φ_face; N = 8..16 for tiles) |
| 30.14 L1–L5 | b8 §1 (L5 without last sentence), E2 | ✓; L2 uses σ, δ_T undefined; the corrected L5 rule is from the b8 report, not P361 §3 (Fix 30-13) |
| 30.15 Lemma S | b9 §2, correction 6 | ✓; E, D clash with E = [N] ∖ T and D_Q; W_d imprecise (Fix 30-14) |
| 30.16 | b9 P368 in full | ✓ |
| 30.17 | b9 P370, correction 1 | ✓ |
| 30.18 | b9 P371, correction 2, referee item 9 | ✓ |
| 30.19 | b9 reduction, correction 3 | ✓ |
| §8 | b8, b9 §4 | **Fix 30-15**: 250,950 = 175,944 LP + 75,006 clean (not "parity LP on 250,950"); 3,464 includes 2,000 abstract spheres; "k² only at U = k²" and "no tested state tight" are superseded by P372 |

### Addendum 31
| stmt | register entry | status |
|---|---|---|
| §1 | b10 report §1(b),(c) | ✓; add window partnerless ports and the edge-naming convention (Fix 31-3) |
| 31.0 | b10 Lemma I, I′, E7 | ✓ |
| Table 31.1 | b10; b12 §4; b13 | ✓ — all rows confirmed on the full table (own check); give the full change list (Fix 31-4) |
| Table 31.2 | b10 | ✓ |
| 31.2a | b10 (2f), E1 | **Fix 31-5**: "exactly a pair in hexagram position" needs "with three crossings on tile pairs" (hexagrams also occur with c = 2); ⟨check⟩ → b10 report §7 |
| 31.3 Prop R | b10 PROVED | ✓; proof's nominal sum elided (Fix 31-6) |
| E2 remark | b10 E2 | ✓ |
| 31.4 T0–T3 | b11 structural fact; b12 §2 | ✓; define c in T1; (T3) notation unreadable (Fix 31-7) |
| 31.5 | b11 4a, E6 | **Fix 31-8**: ⟨check⟩ — exact statement with both precisions |
| 31.6 | b12 §2.1 | ✓ but drops "and whether the run touches a chain end" (Fix 31-9) |
| 31.7, 31.8 | b12 §2.2, §2.3 | ✓ |
| 31.9 | b12 1a, E4 | ✓ ("distance 2 or 3" → "distance 2 and ≥ 3", Fix 31-10) |
| 31.10 | b13 §1 | ✓ |
| 31.11 | b13 Lemma 1 | ✓ |
| 31.12 | b13 Lemma 2 | ✓ (the U0 ≤ 0 case is implicit; Fix 31-11) |
| 31.13 | b13 Lemma 3 (repaired step) | ✓; "at most 3 of the 4 tile facets" is literally false for B4/W4 (the cycle *is* the 4-cycle then) — reword (Fix 31-12) |
| 31.14 | b13 parity rule ("confirmed on all rows seen") | ✓ and now **fully proved** (own full read of Table 31.1) |
| 31.15 | b13 (L_iso) ⇔, R3 | ✓; supplies/demands formula garbled (Fix 31-13) |
| 31.16 | b13 narrow no-go | ✓; ⟨check⟩ resolved with a named state (Fix 31-14) |
| 31.17 | b12 3b, 3d, E5, E7 | **Fix 31-15**: the spider is one optimal labelling (E5), not a description of "every labelling" |
| 31.18 (a) | b12 1e, E2 | ✓ (add k = 10) |
| 31.18 (b) | b13 R1, R2 | **Fix 31-16**: "No fixed-radius pairing rule" — only radius 2 and 3 are refuted; the rule must be defined |
| 31.19 | b13 P387 §2, R5 | ✓ |
| §7 | b11, b13 §4; P391 (unreviewed) | **Fix 31-17** |
| §8 | — | **Fix 31-18** |

---

## 2. Proofs as written

**Addendum 30.**
- **30.3a** correct. One-signed dependence ⇒ 0 ∈ int conv uses that every three g's are independent (the unique dependence has all
  coordinates nonzero), which the text states (b8 E8 resolved).
- **30.3b–d, 30.4** correct; I reran `check_partA.py 16` (0 failures). The count in 30.4: (k−1)(k−2)/2 block groups and k − 1 window
  groups give 2·((k−1)(k−2)/2 + (k−1)) + 1 = k² − k + 1; the draft's "2·k(k−1)/2 + 1" is the same number but skips a step (Fix 30-4).
  The partition claim checks: 2(k−1)(k−2) + 4(k−1) + k = 2k² − k = number of pairs (i, j), j ≥ i + 2; minus k − 1 non-crossing gives U.
- **30.5** statement correct. In the proof, "consecutive windows, meeting in H(a, a+2)" is right only if the windows are named
  T(a−2, a+1), T(a, a+3) (as in P364 and the b8 report); with the statement's naming T(a, a+3), T(a+2, a+5) the 4-set is
  {a+1, …, a+4} = H(a+2, a+4). The uniqueness paragraph (copied from b8 E3) lists three facts without saying why they suffice. I give
  a two-line replacement that derives uniqueness from the case list (I checked that the possible intersections are pairwise
  different, including the window cases) — Fix 30-5.
- **30.7** correct. **30.8** correct: U_free = Σ_{d=5}^{2k−4}(2k−3−d) = (k−4)(2k−7); > k² iff k² − 15k + 28 > 0, i.e. k ≥ 13.
- **Record sections exist and contain the proofs:** P358 §5.1 (cells; the draft never gave the definition, now given), P361 §3 (L1–L5),
  P364 §2 (Lemmas A1–A4, Theorem A), P366 §1 (Lemma S, with W_d defined there), P368, P370, P371 and `code/p371/chirotable371.json`
  (exists), P360 (`realise_fail9.py`, `cert_V9_Fstar.json` exist), P357 for 30.10. 30.2 pointed to the wrong record (Fix 30-3).

**Addendum 31.**
- **31.3** correct. The proof needs: tile H-facets in one face only, singletons in exactly the two windows, partnerless ports private
  (τ fixed 0), and the face LP a function of the 6-label restriction; all are in the b10 report §1. The nominal sum
  (k−1)(k−2) + 2(k−1) + k = k² should be written out (Fix 31-6). "every real six-vector configuration is one of them" should also cover
  abstract chirotopes, since the proposition is stated for them.
- **31.10** correct; "a block's cost depends only on its c and its ports" should say "its key" (c and which ports are on the cycle).
- **31.11** correct (F(∅) = −k + Σ(e_R + |R|) = Σ e_R − 1).
- **31.12** correct; U0 ≤ 0 is the trivial case and should be named.
- **31.13** correct in substance. The four tile facets are the 4-cycle t₀t₃, t₃t₂, t₂t₅, t₅t₀ for blocks and windows alike; if all four
  are on the hull cycle, the cycle is that 4-cycle. So at most five facets carry weight. The draft's "at most 3 of the 4 tile facets
  (they form a closed 4-cycle)" reads as if a B4 cycle had three tile facets. Also add the last line U0 = Σ LP_f − k² ≡ Σ_H ι + k.
- **31.14** correct, and its block half is now verified on every entry of Table 31.1.
- **31.15** the max-flow form must count run demands on the demand side (Fix 31-13).
- Record pointers: P375 and `table375.log` exist; P377 §2 is the window table, §5 the mutations (used now in 31.16).

---

## 3. Numbers

All numbers were checked against a register, a referee report or a log. Mismatches and imprecisions only:

| place | draft | correct | source |
|---|---|---|---|
| 30.2 | P358 certificates, `code/p358/` | P360 `out/cert_V9_Fstar.json` (241, all weight 1, costs 186/31/24, window 343 + end block 174) | b6 report item 4a table; P360 §2 |
| 30.11 | 368 failing occurrences | 394 non-anchored failures, 1,342 anchored never failing (the only reproducible command) | b9 correction 5; b9 report |
| §8 (30) | parity LP on 250,950 real configs V = 11–17; 3,464 stored | LP on 175,944 (V = 11–17); clean ≤ k² on 75,006 (V = 11–15); 3,464 = 2,000 abstract spheres + 1,464 real | P364 §3.3; b8 report |
| 30 remark | fit 2k² − 8k + 13 for k = 3..14 | floating-point LP; referee's own LP agrees for k = 3..10 | P361; b8 report §4.2 |
| 31.18 (b) | radius 3 at k = 8, 9; radius 4 at k = 10, 11 | equivalent to the register (radius 2 fails at k = 7, 8, 9; radius 3 at k = 10, 11); "no fixed radius" is not shown | b13 R1; b13 report §3 |
| §7 (31) | "game = 0 on 232 states" | 232 evaluated walk steps with game 0 (`hist_game[0]` counts proposals, not distinct states) | `walk391b.py`, w391b logs |
| §7 (31) | "about 2 M walk steps" | 1,129,830 (P378) + ~0.9 M (P385); B-walk rejected moves untested; P385 states not stored | b11 1a; b13 part A A10 |

Confirmed exactly (sample): U = 2k² − 2k + 1; 37, 55, …, 205 > 36, …, 144; 241 / 186 / 31 / 24; 166 + 177 + 167; 1,030; 1,821,120;
23,808 / 198 / 114 (57 + 57); 165 and 956 keys; 239 / 96 / 19; 8,080 = 6,662 + 1,418; 35,426,304; 37 states (E2); 14,696; 2,362;
14,917; 368 tight; 952 and 11,637; 302; 32,923 = 15,510 + 15,326 + 1,951 + 136 by P390's split (the register's 15,539 / 15,390 / 1,994
puts the 136 hexagram blocks into row 1, column k and the corner; both sum to 32,923); 45/60; 560 signs, slack 14, 3 free units; 629;
3.3 M = 1.15 M + 2.18 M; 307,570; −4, −6.

One unresolved bookkeeping difference, not in the drafts: P389 counts 32,971 isolated B3 (register §3), P390 counts 32,923. Probably
different state sets; worth one line in the records, not in the addendum.

---

## 4. The ⟨check⟩ markers

| marker | resolution |
|---|---|
| 30 §1 "Notation … ⟨check: §2 and §4 there⟩" | correct sections: twenty-ninth addendum §2 (planar model) and §4 (Gale duality) |
| 30 §1 "⟨check: numbering of D1/D4⟩" | Theorem 29.4 (D1), (D3), (D4) |
| 30 §1 "⟨check: the exact form of this equivalence⟩" | Theorem 29.2(d) and the last display of Theorem 29.4: R1\* ⟺ for every generic planar path and every y ∈ ℝ^{2k−1}, Σ_{F H-facet} ι_F sign⟨x_F, y⟩ ≤ k². Φ_face (admissible patterns) is ≥ that maximum, so Φ_face ≤ k² is sufficient, not equivalent. Replacement in Fix 30-2 |
| **30.12 cell definition** | P358 §5.1 + b6 E9: phantom arcs 0, n+1; cell (a, b), 0 ≤ a < b ≤ n, = the valid pairs among (a,b), (a,b+1), (a+1,b), (a+1,b+1); nominal 2 / 1 / 0 for 3–4 / 1–2 / 0 valid pairs. Full replacement in Fix 30-11 |
| 30 §9 Files, `verify30.py` | must be done before publishing (the twenty-ninth addendum ships `verify29.py`) |
| 31.2a parity identity | batch-10 referee's report §7, "Parity identity" (proved by hand; exhaustive on all 11,904 chirotopes with a cycle) |
| **31.5 saving identity + E6** | Fix 31-8 (statement with face-disjointness, B3 ends, change-0 relays; both precisions) |
| 31.16 tight state | Fix 31-14: P372 `selA.json` index 0, port-free B2 at B(1,5); P377 §5 (534 mutations) and the b10 referee's own game (389/389) |
| 31 §9 Files, `verify31.py` | must be done before publishing; add the block-parity read-off and the 31.16 state to its checks |

---

## 5. Consistency with the published addenda (28, 29)

- **The R1\* reduction in 30 §1 is misstated** (Fix 30-2). The twenty-ninth addendum states R1\* as a bound over *realisable* height
  patterns (29.2(d), 29.4) and notes in §7 that the edge rule is a strict relaxation. The draft defines the target as the max over
  admissible patterns and calls that R1\*. Every later use in the draft (Fact 30.1: Φ ≤ Φ_face ≤ LP) is consistent with the correct
  reading, so only §1 needs the change.
- **R1\* and 1/8.** The twenty-eighth addendum (Corollary 28.10(c), §6) is the place that says R1\* gives the constant 1/8; the drafts
  should cite it there. "at every odd V = 2k + 3" in both intros reads as if 1/8 were only for odd V; 28.10(c) gives it for all V.
- **Already published, presented correctly:** Theorem 30.2 and the first half of 30.6 are the last sentence of Theorem 29.6 ("If K has
  at least ten H-facets the sum is at most 8"); the draft says "logically the same theorem" — make it explicit (Fix 30-3). The sharpness
  "Φ_face = 9 only on the three odd-tail labellings of ∂C(8,4)" is Theorem 29.6's equality case; the new part is the batch-6 referee's
  decision over the 1,030 complexes with U = 9 and the identification with odd tails.
- **Erratum to the published 29 §7.** It names "C(2k+2, 2k)" as the conjectured extremal case; the Gale polytope is (2k−2)-dimensional
  (29.4 (D1)), so it must be C(2k+2, 2k−2) (= C(8,4) at k = 3), as the draft's 30.13 says. The fixed §1 notes this; the published
  README could get a one-line erratum.
- The same 29 §7 conjecture (Φ_face ≤ k²) was "not tested" there; Addendum 30 now has evidence (§8), and should say so (done in Fix 30-2).
- **Numbering** follows the published scheme (Theorem 29.x, Lemma 28.x). Addendum 31 starts at "Lemma 31.0" and has "Proposition
  31.2a"; both are harmless, but if you renumber at assembly, do it once and mechanically (tables are numbered in the same sequence).
- **Notation.** Published: Gale polytope P, H-facets, ι, D1–D4 (all used consistently). Clashes introduced by the drafts: **P** (polytope,
  Conjecture P, priced set P in 31.5/31.6/31.10), **E** ([N] ∖ T and the block excess), **D** (D_Q and the window-row deficit), **τ**
  (prices and L3's auxiliary sign), **σ** (facet orientation and σ_l, σ_u). The fixed READMEs rename the priced set to Λ (as the
  batch-11 referee does), the excess/deficit to E_B, D_W, and drop L3's τ.
- Published addenda end with "Not peer-reviewed. Responsibility for errors is ours." Both drafts lacked it (added).

---

## 6. Honesty of scope

- **30 §8** was fine except the evidence bullets (Fix 30-15). After P372 (607 real tight states with U > k², LP = k², P′ and P‴ at
  exactly k²), the batch-9 warning "no tested state was tight" is history, and "k² reached only at U = k²" must not be read as a
  general fact. Also add Φ_face ≤ k² and the general odd-tail values to "not proved".
- **31 §7** presented P391b like the reviewed census. P391 and P390 are unreviewed records; the fixed text says so in §7, the intro and
  §10. Also: P378's B-walks tested game > 0 on accepted moves only (b11 1a), and P385's walk states were not stored (part A, A10).
- **31.18 (b), the k = 7 counterexample.** Stated correctly in its numbers (N = 16, 560 exact signs, five B3 in column 7 with only a
  partnerless Ylo, one reachable run of capacity 2, 3 free units needed, slack 14), which I confirmed from `check_ce391.log`. Three
  problems: the rule being refuted is never defined; "within distance 2 they reach only one run" is not quite true (B(1,7) reaches no
  supply at all); and the heading "No fixed-radius pairing rule" overstates — radius 2 and 3 are refuted, radius ≥ 4 is not. The
  register's "no fixed radius works" is an extrapolation from the radius needed growing with k in the referee's examples. The intro
  bullet "every fixed-radius pairing rule, refuted by real paths" has the same problem. Fix 31-16, Fix 31-1.
- **"Game ≤ 0 is not proved".** Clear in the intro paragraph, but it comes after four bullets that read as progress toward it, and
  §8 then says "open beyond V = 9", which suggests it is known at V = 9 (it is not: Conjecture P is proved at V = 9, the game is only
  sufficient). The fixed README puts one bold sentence at the very start and rewrites §8 (Fix 31-18).
- **31 §8** "No statement here is claimed for k ≥ 8 except as evidence" is wrong: Proposition R, the run lemma etc. are theorems for
  every k. Replaced.

---

## 7. Readability: the most important wording changes

1. Put the open question first in Addendum 31 ("we do not know whether the game value is ≤ 0 for every path") and say in Addendum 30
   §1 exactly which statement is R1\* and which is only sufficient.
2. Define before use: the cells (30.12), σ and δ_T (L2), Φ_P (at Conjecture P), W_d (30.15), F(Λ), U0 and "saving" (before 31.5), c in
   (T1), the pairing rule (31.18 b), and the edge notation t_u t_v (31 §1).
3. Remove the notation clashes listed in §5 (P, E, D, τ, σ).
4. Remove review-process asides from statements ("Cosmetic fix from batch 8", "record's remark …", "corrected in batch 8") or move
   them to §10; keep only corrections that change what a reader would otherwise believe (e.g. E1 in 30.12, E2 after 31.3).
5. (T3): write the exception as a 2 × 2 table with its axes named.
6. Prefer the reviewed, reproducible number over the record's number (30.11: 394/1,342, not 368).
7. Long single-sentence statements (30.17, 31.17, 31.19) read better as two sentences: hypothesis, then conclusion.

---

## 8. Fix list with replacement texts

(Each replacement is applied verbatim in the fixed READMEs.)

### Addendum 30

**Fix 30-1 (header and intro).** Replace the draft banner (it says §5–§7 are still to be written; they are written) and the first
intro sentence by:
> **DRAFT after the write-up review of 2026-12-11 — not published.** Every statement below is taken from an outcome register of
> cold-review batches 6, 8 and 9 (in `referee/`), which win over the frozen records in `records/`. Still to do before publishing:
> assemble §9 and write `verify30.py`.
>
> Thirtieth addendum. The twenty-eighth addendum ([n4-vertex-calculus/](../n4-vertex-calculus/README.md), Corollary 28.10(c)) shows
> that **Conjecture R1\*** (x_v ≤ k² at every vertex, odd V = 2k + 3) would give the conjectured constant 1/8 for the degree on C(V,4).
> The twenty-ninth addendum ([n4-gale-dual/](../n4-gale-dual/README.md)) reduced R1\* to a statement about one planar path with free
> heights, and proved it at V = 7 and V = 9. Here:

**Fix 30-2 (§1: the equivalence; resolves three ⟨check⟩s).** First paragraph of §1:
> Notation of the twenty-ninth addendum (§2, the planar model, and §4, Gale duality). N = 2k + 2 generic vectors g_0, …, g_{N−1} ∈ ℝ³
> (the planar path; every three independent), arcs 1, …, n with n = 2k + 1. A facet of the Gale polytope is named by its complement, a
> 4-set of labels.

Replace the bullets "By the Gale dictionary …" and "Admissible sign patterns …" by:
> - By the Gale dictionary (Theorem 29.4 (D1), (D3), (D4), reviewed in batch 5), the crossing 4-sets are the complements of the facets
>   of one simplicial polytope P (the Gale polytope), the crossing pairs are its H-facets, and ι is the facet orientation up to one
>   global sign. For a 6-set T = [N] ∖ E with E a face of P with 2k − 4 vertices, the facets around E are E ∪ {u, v} with T ∖ {u, v}
>   crossing, and they form a cycle (the **face cycle** of T).
> - By Theorem 29.2(d) and Theorem 29.4, **R1\* at V = 2k + 3 holds iff Φ ≤ k² for every generic planar path**, where
>   Φ = max over heights of Σ_{crossing pairs} ι_ij η_ij and η_ij = sign ⟨x_F, y⟩ is the realisable (visibility) pattern.
> - **Admissible sign patterns** η (signs on all facets) have at most two sign changes around every face cycle; by (D4) every realisable
>   pattern is admissible. So Φ ≤ Φ_face := max over admissible η of Σ ι η, and Φ_face ≤ k² for every path implies R1\* (it is the
>   natural conjecture of the twenty-ninth addendum §7, there misprinted with C(2k+2, 2k) for C(2k+2, 2k−2)).

**Fix 30-3 (Theorem 30.2: file, attribution, overlap with 29.6).**
> **Theorem 30.2 (batch 6, second proof of R1\* at V = 9).** Let k = 3, N = 8. For every labelled simplicial 3-sphere on at most 8 of
> the labels 0, …, 7 with U ≥ 10 (241 labelled complexes), a list of weight-1 4-term relations on windows and on the end block
> {0,1,2,5,6,7} certifies Φ_face ≤ 8 = k² − 1 (exact check, max certified cost 8; costs 6, 7, 8 on 186, 31, 24 complexes). Complexes
> with U ≤ 9 satisfy Φ_face ≤ U ≤ 9 = k² trivially. So R1\* holds at V = 9, and the bound is sharp: Φ_face = 9 exactly on the three
> odd-tail labellings of ∂C(8,4) and nowhere else (batch-6 referee, by an exact decision over all 1,030 complexes with U = 9).
>
> The proof rests on the reviewed Gale dictionary and on the list of simplicial 3-spheres on ≤ 8 vertices (1, 2, 5, 39, matching the
> literature; certified complete by the batch-5 reviewer, twenty-ninth addendum §6). The batch-6 referee enumerated all 1,821,120
> labellings of these spheres independently and found exactly the 241 complexes with U ≥ 10. It is the same theorem as the last
> sentence of Theorem 29.6; the new content is that the proof is a short list of linear certificates
> ([records/P360.md](records/P360.md), `code/p360/out/cert_V9_Fstar.json`, checked by `code/p360/check_cert.py`).

**Fix 30-4 (30.3c/d titles; 30.4 last line and remarks).** "Lemma 30.3c (windows of Z_k)", "Lemma 30.3d (blocks of Z_k)". Last line of
the proof: "Σ ι η ≤ 2·((k−1)(k−2)/2 + (k−1)) + 1 = k² − k + 1. ∎". Remarks:
> *Remarks.* The exact value k² − k + 1 of this LP on Z_k (computed for k ≤ 24) is not proved. Φ_face(Z_k) = 29 < 31 at k = 6 (MILP,
> P361; a computation, not reviewed), so the theorem does not give the exact R1\* value of Z_k.

**Fix 30-5 (Lemma 30.5 proof, from "so |T ∩ T′| ≤ 4" to ∎).**
> so |T ∩ T′| ≤ 4 with equality only if |a − a′| = |b − b′| = 2 and one cross term is 2, which forces two consecutive windows
> T(a, a+3) and T(a+2, a+5), meeting in {a+1, a+2, a+3, a+4}, the 4-set of the pair H(a+2, a+4). In each case the intersection has four
> elements, so it is the only possible shared facet. **Uniqueness:** by the case list, the parity faces meeting T = T(a, b) in four
> labels are T(a, b ± 2), T(a ± 2, b) (whenever these are faces) and, if T is a window, the two neighbouring windows; the intersections
> Δ_a ∪ {b ± 1}, {a ± 1} ∪ Δ_b and the two sets of four consecutive labels are pairwise different. So a 4-set of T lies in at most one
> other parity face, and no shared facet lies in three parity faces. (The batch-8 referee also checked this by brute force for
> N = 8, …, 20.) ∎

**Fix 30-6 (Conjecture P).** "the LP with the 4-term relations of the parity faces only (its value is written Φ_P, the **parity LP**)
has value ≤ k²."

**Fix 30-7 (Theorem 30.6, the parenthesis and the last sentence).**
> (241 complexes; costs 6, 7, 8 on 186, 31, 24 of them; the certificates are LP-optimal, so the parity LP maximum at V = 9 is exactly 8);
> complexes with U ≤ 9 satisfy the bound trivially. Certificates `code/p364/out/cert_V9_par.json`, accepted by `code/p360/check_cert.py`,
> by the batch-6 referee's `check_certs.py` and by the batch-8 referee's own checker, which also verifies that every relation lies on a
> parity face.

**Fix 30-8 (Conjecture F\*).** "the **end blocks** (Δ_1 = {0, 1, 2} or Δ_{n−1} = {N−3, N−2, N−1} against a corner triangle at gap ≥ 5)".

**Fix 30-9 (remarks after 30.8).**
> *Remarks.* The LP values on Z_k fit 2k² − 8k + 13 for k = 3, …, 14 (floating-point LP, not proved; the batch-8 referee's own LP gives
> the same values for k = 3, …, 10). Adding 6-term relations, end blocks of every gap, or all gap-4 blocks does not repair F\* (LP values
> 37 at V = 15 and 53 > 49 at V = 17; floating-point, not reviewed). … Theorem 30.8 does not contradict R1\*: Theorem 30.4 gives
> k² − k + 1 for every k (and Φ_face(Z_k) = 7, 13, 21, 29 for k = 3, …, 6 by MILP, P361).

**Fix 30-10 (Proposition 30.11, last two sentences).**
> … on the stored states (`code/p371/lawall371.py --every 40 --max 100` on `bw369_stored.json`) it fails at 394 non-anchored occurrences
> and holds at all 1,342 anchored ones, and one failure was redone by hand by the batch-9 referee. It does hold whenever Q is *anchored*
> (Theorem 30.18 below).

**Fix 30-11 (Proposition 30.12, whole statement; resolves the ⟨check⟩).**
> **Proposition 30.12 (batch 6, all k).** Call a pair (i, j) with 1 ≤ i, j ≤ n, j ≥ i + 2 *valid*, and add phantom arcs 0 and n + 1.
> For 0 ≤ a < b ≤ n the **cell** (a, b) is the set of valid pairs among (a, b), (a, b+1), (a+1, b), (a+1, b+1). Its **nominal value**
> is 2 if it has 3 or 4 valid pairs, 1 if it has 1 or 2, and 0 if it has none (only the cells (0, 1) and (n−1, n)). Every valid pair
> lies in exactly four cells, and the nominal values sum to 4k². For a colouring η put x = ι η on crossing pairs and x = 0 on other
> valid pairs, and σ(cell) = Σ x over the cell. Then 4Φ(η) = Σ_cells σ(cell), where Φ(η) = Σ_{crossing pairs} ι η. For every admissible
> η, every cell has σ ≤ nominal + 1, with equality only for an **interior cell** (b ≥ a + 3) with exactly three crossing pairs, all good
> (x = +1), or an **end half-cell** {(1, b), (1, b+1)} or {(a, n), (a+1, n)} with both pairs crossing and good. Hence, for every
> admissible colouring, **Φ(η) ≤ k² iff the number of over-full cells is at most the total deficit of the other cells.** (Cells with
> b = a + 2 have σ ≤ 2 because the complement of five consecutive labels is a ridge or not a face, so at most two of its three 4-sets
> cross; batch-6 E9.)
> *Correction from the review (batch-6 E1):* the odd-tail types (Proposition 30.13) are **not** at nominal on every cell. Only the
> standard labelling is; for odd 3 ≤ t ≤ N − 3 the all-good colouring has exactly four cells off nominal (the end half-cells (0, N − t)
> and (N − t − 1, n) are over-full, the cells (0, n) and (N − t − 1, N − t) have deficit 1). The parity tiling of §1, by contrast, *is*
> at nominal on every tile for every odd tail (Proposition 30.13).

**Fix 30-12 (Proposition 30.13, first two sentences).**
> **Proposition 30.13 (batch 6/8: the odd-tail family; exact computation, N ≤ 16).** Let ∂C(2k+2, 2k−2) be labelled by the standard
> order with a tail of length t reversed. For N = 6, …, 12 these complexes have U = Φ_face = k² for odd t and k² − k + 1 for even t (k
> distinct complexes each); at N = 8 the three complexes with Φ_face = 9 are exactly the odd tails (exhaustive decision over all 1,030
> complexes with U = 9). For N = 8, …, 16, every odd-tail type has U = k² and, in the parity tiling, **every tile exactly at its nominal
> value**. None of this is proved for general k.

(The sentence on the explicit realisation stays.)

**Fix 30-13 (Lemma 30.14: L2, L3, L5).**
> - **(L2)** Let σ(F) be the orientation sign of the facet F (so ι = ±σ on H-facets, with one global sign; Theorem 29.4 (D3)). Then
>   σ(E ∪ {t_u, t_v}) = δ_T · dir(u → v) · (−1)^{e(u,v)}, where δ_T = ±1 depends only on T, dir = +1 if the counter-clockwise boundary
>   runs from the smaller to the larger label, and e(u, v) is the number of labels of E strictly between t_u and t_v.
> - **(L3)** … For a window, the sign that is σ on the mixed edges {even < odd} and −σ on {odd < even} alternates along the mixed edges.
> - **(L5)** … an alternating 4-term relation. Moreover, for consecutive cycle edges uv, vw, σ(uv) = σ(vw) iff [v between u and w] +
>   e(u, w) is **odd** (this follows from L2; the record's last sentence of L5 had the parity reversed — batch-8 E2).
> Proofs: [records/P361.md](records/P361.md) §3; the corrected parity rule: batch-8 report, E2.

**Fix 30-14 (definitions before 30.15, and 30.15).**
> Write c_f for the number of crossing pairs in the tile of a block f (the block is a "Bc"), cap(c) = c for c ≤ 3 and cap(4) = 2. Let
> W_d = max Σ ι η over the crossing pairs of the window tiles and the singletons S(1), …, S(k), subject to |η| ≤ 1 and the 4-term
> relations of the window cycles only (the window chain alone). Put E_B = #B3 − #B1 − 2·#B0 (the **block excess**) and
> D_W = (3k − 2) − W_d (the **window-row deficit**).

and in 30.15: "Hence **Φ_P − k² ≤ E_B − D_W**, and Conjecture P holds on every path with E_B ≤ D_W."

**Fix 30-15 (§8, the three bullets).** See the fixed README §8 (replaces "Not proved", "Evidence only" and "Reviewers' warnings"); key
sentences:
> - parity LP ≤ k² on 175,944 configurations of adversarial walks on real paths at V = 11–17 (P364; reproduced by the batch-8 referee),
>   and on 3,464 stored states (2,000 abstract flip-walk spheres, 1,464 real states);
> - clean packings of cost ≤ k² (hence parity LP ≤ k²) on 75,006 further walk configurations at V = 11–15;
> … Later searches (P372, evidence) found real tight states with U > k² at V = 13, 15, 17 (607 states); on all of them both the best
> integral certificate and the best guaranteed packing cost exactly k². So "k² is reached only at U = k²", true on the P364 walks, is
> false in general. These states are used in the thirty-first addendum.

and "Not proved" gains "Φ_face ≤ k²" and "the odd-tail values for general k".

**Fix 30-16 (§9, §10).** §9: "Files (to assemble before publishing)"; add P362/P363 to `records/`, `p360/out/cert_V9_Fstar.json` to
`code/`; `verify30.py` "(to write; required before publishing, as for `verify29.py`)", including the Theorem 30.2 certificates. §10:
"by Claude (Opus 5.5; P358 by Fable)" (P358's header says Fable), and end with "Not peer-reviewed. Responsibility for errors is ours."

### Addendum 31

**Fix 31-1 (header, intro).** Banner as for Addendum 30. Intro:
> Thirty-first addendum. **The main open question stays open: we do not know whether the game value below is ≤ 0 for every path.** The
> thirtieth addendum ([n4-parity-faces/](../n4-parity-faces/README.md)) showed that Conjecture R1\* — which would give the conjectured
> constant 1/8 for the degree on C(V,4) (twenty-eighth addendum, Corollary 28.10(c)) — follows from **Conjecture P**: the LP with the
> 4-term relations of the parity faces (value Φ_P) is at most k² for every generic planar path of N = 2k + 2 vectors. Here:

("reduced R1\* to P" suggested an equivalence; P is sufficient.) Fourth bullet:
> - Several natural routes to "game ≤ 0" are **proved not to work** (§6): arguments from face data and the tables alone, decompositions
>   into face-disjoint paths, and pairing rules of radius 2 or 3, refuted by real paths.

Closing paragraph:
> Game ≤ 0 is **not** proved, for any k. It holds on every state examined (§7), including, in an unreviewed search, real paths at k = 8
> that reach the boundary game = 0. The theorems here were checked in four independent cold reviews (batches 10–13; reports, code and
> logs in [referee/](referee/)). No novelty is claimed beyond the statements themselves. Found with Claude.

**Fix 31-2** — (merged into 31-1.)

**Fix 31-3 (§1, window sentence).**
> … Su = S(s+1) = t₀t₁ (an edge t_u t_v names the facet whose complement is T ∖ {t_u, t_v}); its tile is {a3, a4, b3, b4}; its ports are
> Xup = t₁t₂ (partnerless on W(1)) and Ylo = t₃t₄ (partnerless on W(k−1)). A partnerless port is a private facet and carries no label.

**Fix 31-4 (Table 31.1, "Rows used below …").**
> … −2, −1, 0, +1, 0 for c = 0, 1, 2, 3, 4 (a B4 has no port). The change caused by pricing ports, read off all 165 entries: B0 +1, +2
> for 1, 2 priced ports; B1 +1, +2, +1 for 1, 2, 3; B2 +1, {0 or +2}, +1, +1 for 1, 2, 3, 4; B3 −1, 0 for 1, 2. So the change is
> ≡ #priced ports (mod 2) in every entry except B2 with all four ports priced.

**Fix 31-5 (Proposition 31.2a).**
> **Proposition 31.2a (batch 10).** A block is a B3 with **no port at all** on its cycle iff the row triangle Δ_{2s−1} and the antipodal
> column triangle −Δ_{2t} are in **hexagram position** (boundaries crossing six times, no vertex of either inside the other) with three
> of the six crossings on tile pairs. (Hexagram position alone also occurs with c = 2.) **Parity identity:** for every block,
> c ≡ #ports + [chord–chord facet t₁t₄ on the cycle] (mod 2). Both are proved by hand and checked exhaustively in the batch-10 referee's
> report, §7. *Warning …* (unchanged)

**Fix 31-6 (Proposition 31.3, proof from "and each term is at most").**
> … and each term is at most the face's local LP, which is nominal + table entry (the tables are exhaustive over all uniform rank-3
> chirotopes on six labels, and the restriction of a path, or of any uniform chirotope on N labels, to six labels is one of them). Every
> singleton goes to exactly one window, so the nominals sum to 2·(k − 1)(k − 2)/2 + 2(k − 1) + k = k². ∎

**Fix 31-7 (Lemma 31.4, T1 and T3).**
> - **(T1)** W′ ≡ c + [Sl]·x + [Su]·y (mod 2), where c counts the crossing tile facets and the priced ports (all nonzero weights except
>   the singletons) and [Sl], [Su] say whether the singleton is on the cycle, except the two-port entries of the two **exception keys** …
> - **(T3)** Pricing two ports changes W′ by 0 or +2 at every (x, y) (19/19), except at the exception keys, where the base W′ is
>   ((0, 1), (1, 2)) and the change is ((+2, 0), (0, −1)) (rows x = 0, 1; columns y = 0, 1).

(The reading of c follows the batch-13 part-A report's "reading note", which says the batch-12 register states T1 this way.)

**Fix 31-8 (Lemma 31.5; resolves the ⟨check⟩).** Insert before it the definitions, then the statement:
> Write F(Λ) for the window-row minimum, i.e. the minimum over μ of the windows' total cost when exactly the shared facets in Λ are
> priced, and U0 for the game cost at Λ = ∅ (every τ = 0, best μ).
>
> **Lemma 31.5 (saving identity; batch 11).** Let 𝒫 be a set of paths of shared facets that is **face-disjoint** (no game face lies on
> two paths, and a path visits each face at most once), such that every block at an end of a path is a **B3** and every block inside a
> path (a **relay**) has table change exactly 0 when its two path ports are priced. Let Λ be the set of facets of 𝒫, and
> saving(𝒫) = U0 − (cost with exactly Λ priced, best μ). Then
> saving(𝒫) = #(B3 ends of 𝒫) + F(∅) − F(Λ).
> *Precisions (batch-11 E6).* The proof uses only face-disjointness, the B3 ends (a B3 with one priced port has change −1, Table 31.1)
> and the change-0 relays; the restriction property of an optimal μ is not used. Partnerless ports never carry a label, and the fixed
> assignments of S(1) and S(k) are inside F, so the identity is exact at the ends of the chain. (Proof: batch-11 report §1(iv). It is
> also the special case of Theorem 31.10 in which every structure is a path.)

(Use Λ instead of P for priced sets throughout §§4–5; the fixed README does.)

**Fix 31-9 (Theorem 31.6, last sentence).** "… the change caused by a port depends only on the keys of its own run and on whether the run
touches an end of the chain."

**Fix 31-10 (Proposition 31.9, last sentence).** "(pricings at distance 2 and at distance ≥ 3 can fail to add; realised examples on 3 and
4 windows)".

**Fix 31-11 (31.10 proof; 31.12 parenthesis).**
> *Proof.* A block's cost depends only on its key and its own priced ports (Table 31.1); the window row is −k + Σ_runs M_run
> (Theorem 31.6). So for a priced set Λ, cost(Λ) − U0 = Σ_blocks Δ_f + Σ_runs ΔM_run, and each term is touched by exactly one connected
> component of Λ; distinct components share no face. Minimising over Λ gives the formula. ∎

31.12: "(If U0 ≤ 0 take Λ = ∅. Otherwise ν₄ ≥ ⌈U0/2⌉; take that many of the structures. By Theorem 31.10 their changes add, so
cost ≤ U0 − 2⌈U0/2⌉ ≤ 0.)"

**Fix 31-12 (Lemma 31.13 proof, first sentence).**
> *Proof.* At τ = 0 only H-facets carry weight. The four tile facets of a face are the edges t₀t₃, t₃t₂, t₂t₅, t₅t₀ of a closed 4-cycle,
> so a face cycle that contains all four is exactly that 4-cycle; otherwise it contains at most three of them, plus at most two
> singletons. Either way at most five facets carry nonzero weight, so no face is an alternating 6-cycle, and Lemma 31.0 gives each
> face's LP as 2A_f − w_f (A_f the largest cyclic-interval weight, w_f the total weight). Every H-facet is on exactly one face and each
> interior singleton's weight goes to one window, so Σ_f w_f = Σ_H ι for every μ, and U0 = Σ_f LP_f − k² ≡ Σ_H ι + k² ≡ Σ_H ι + k. …

**Fix 31-13 (Lemma 31.15, the equivalences).**
> **(L_iso) n₃^iso ≤ n₁ + 2n₀ − Σ_R e_R + 2** is equivalent to U0 ≤ n₃^ni + 1 (one line from Lemma 31.11), and, trivially (at unbounded
> distance a max-flow is min(demand, supply)), to "the demands n₃^iso + Σ_{e_R>0} e_R can be paid from the supplies
> n₁ + 2n₀ + Σ_{e_R<0} |e_R| plus 2 free units, at any distance".

Also in 31.14: "(Blocks: change ≡ #priced ports except B2 with four priced, read off all 165 entries of Table 31.1; runs: Corollary
31.7; every priced facet is a port of exactly two faces, so the priced ports number 2|Λ|.)"

**Fix 31-14 (Proposition 31.16; resolves the ⟨check⟩).**
> **Proposition 31.16 (face data alone cannot prove (C″); batch 13).** Take a real state with game = 0 and a block with no port on its
> cycle that is a B2, and change its type to B3 in the abstract data. No structure touches it, so the game rises by exactly 1. The result
> obeys every table and has game 1. Hence no argument whose only inputs are the face types, the shared facets and the tables can prove
> (C″) or game ≤ 0: a proof must use at least one realisability fact about the path. Example: the first state of P372's `selA.json`
> (V = 15, k = 6; 14 real vectors, all 364 signs exact and nonzero; parity LP = 36 = k², so game ≥ 0 by Proposition R, and game = 0 by
> the batch-10 referee's own game solver) has the port-free B2 block B(1, 5). P377 §5 makes this mutation on 534 tight states (225 at
> V = 15, 309 at V = 17) and the game becomes positive every time; the batch-10 referee confirms it with its own game (389/389).

(Ship `selA.json` with the addendum, or name the state's coordinates in `verify31.py`.)

**Fix 31-15 (Proposition 31.17).**
> **Proposition 31.17 (path decompositions fail; batch 12).** On the 16 states of one family found by search (k = 6, U0 = 1, game −1;
> 9 of them realised by real vectors), no face-disjoint family of paths or cycles of any length or type reaches cost ≤ 0, and every
> labelling of cost ≤ 0 uses a B1 block with three priced ports. An optimal labelling is a "spider" centred at B1(3, 5) (+1) with legs to
> B3(2, 5), B3(3, 6) and, through the window relay W(3), to B3(2, 4): −3 + 0 + 1 = −2 against U0 = 1. Game = Φ_P − k² there (Φ_P = 35,
> exact, with a rational dual certificate).

**Fix 31-16 (Proposition 31.18).** Title: "Proposition 31.18 (radius-2 and radius-3 rules fail; batches 12–13)." (a): add "(k = 10)"
after "one real path" and "(Theorem 31.6)" at the end. (b):
> - (b) **The radius-2 pairing rule does not pay the isolated B3 blocks**, and neither does the radius-3 rule. The rule: pay each B3 with
>   no shared port from a supply (a B1: 1, a B0: 2, a run with e_R < 0: |e_R|) within Chebyshev distance r in the block grid, plus 2 free
>   units. A real path at k = 7 (N = 16, three-decimal coordinates; all 560 triple signs exact and nonzero) has five such B3, B(1, 7), …,
>   B(5, 7), filling the last grid column, each with only a partnerless Ylo port. Within distance 2, B(1, 7) reaches no supply and the
>   other four reach only the run {W(4), W(5), W(6)}, of capacity 2; so 3 free units would be needed against the 2 allowed (at distance 3
>   everything is paid). The batch-13 referee also found real counterexamples to the radius-2 rule at k = 8, 9 and to the radius-3 rule
>   at k = 10, 11; in its examples the radius needed grows with k, but no rule of radius ≥ 4 has been refuted. (L_iso) holds on all of
>   these with slack 13–35 (14 on the k = 7 path). Coordinates: in the batch-13 referee zip,
>   `referee-batch13/counterexamples/x2_clean_k7.json`; rebuilt with exact signs by `code/p390/check_ce391.py` (log
>   `code/p390/out/check_ce391.log`).

(The draft's path `referee/batch13B/counterexamples/…` does not exist; use whatever layout §9 settles on.)

**Fix 31-17 (§7, first two bullets).**
> - **Game ≤ 0** on every state computed: 14,696 census states (k ≤ 7, real and abstract), the 16-state family of 31.17, the 14,917
>   states of the batch-13 part-A referee, about 2 M walk steps of earlier searches (in the P378 B-walks only accepted moves were tested,
>   and the P385 walk states were not stored), and (P391b, unreviewed) 307,570 steps of adversarial searches on real paths at k = 8, 9,
>   10 started from near-tight k = 7 paths — at k = 8 the search reached the boundary game = 0 at 232 evaluated steps (not deduplicated)
>   and never went above it; at k = 9, 10 it did not reach the boundary (closest −4, −6). The census is known to miss hard cases at k = 7
>   (Proposition 31.18 (b)).
> - **(C″)** on all 2,362 census states with U0 > 0 and on 14,917 states of an independent referee (tight on 368 of these); the
>   fractional packing LP equals ν₄ on all of them.

**Fix 31-18 (§8).**
> **Game ≤ 0 is not proved for any k**, and neither are (C″) and (L_iso); they hold on every state computed (§7). Conjecture P is proved
> only at V = 9 (thirtieth addendum, Theorem 30.6), and R1\* only at V ≤ 9 and on the family Z_k. Proposition R is a one-way reduction:
> a path with game > 0 would refute this route, not Conjecture P. The theorems of §§2–6 hold for every k; the census numbers in §7 are
> statements about the states computed, not about all paths.

**Fix 31-19 (§9, §10).** §9 `records/`: "P375, P377, P378–P381a (saving identity), P382–P389, each with its correction notes, the four
outcome registers (batches 10, 11, 12, 13), and the unreviewed records P390 (location census, k = 7 rebuild) and P391 (k = 8–10
searches), marked as such; P372 (`selA.json`, for Proposition 31.16)." `verify31.py` "(to write; required before publishing)", adding
the block-parity read-off on all 165 entries and the port-free B2 of 31.16. §10 adds: "P390 and P391 were not cold-reviewed; P390's
location census matches the batch-13 referee's, and its k = 7 rebuild reproduces the referee's counterexample." and "Not peer-reviewed.
Responsibility for errors is ours."

---

## 9. Files delivered

In `math-lab/writeup30-31-review/`:
- `REPORT-writeup-addenda30-31-2026-12-11.md` (this report; also at `math-lab/` top level);
- `README-n4-parity-faces-fixed.md`, `README-n4-grid-game-fixed.md` — the drafts with every fix applied;
- `diff-addendum30.patch`, `diff-addendum31.patch` — unified diffs against the drafts;
- `README-n4-parity-faces-DRAFT.md`, `README-n4-grid-game-DRAFT.md` — the reviewed drafts, unchanged;
- `par375.py` (full block-table parity read-off), `pfb2.py` (port-free B2 finder with exact signs); run with
  `python3 par375.py p375/out/table375.log` and `python3 pfb2.py p372/out/selA.json` from `math-lab/`.

Not done here (author's side): §9 assembly and `verify30.py` / `verify31.py`.
