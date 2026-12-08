# Cold review: rung-3 lock families on the six-view-shape relaxation F6 (P287, record of 2026-12-08)

Referee: Fable 5.1, 2026-12-08. Material: `lock-closure-review-2026-12-08.zip` (README, record, `p287g_closure.py` + helpers,
JSON summaries, `p287g_closures.tgz`). Everything below was recomputed with the referee's own encoder
(`referee-lockclosure-2026-12-08/ref_f6.py`, written from the record's section 0: own chirotope variables and permutation signs,
own 3-term GP clause generator, own one-directional sink encoding with explicit xor auxiliaries, ε from exact determinants on the
moment curve, totalizer cardinality instead of seqcounter). The package's scripts were run as asked (`verify`, `mirror`) and
otherwise used only for comparison (its step was imported as a library for the three-way transition comparison in item 3).

**Verdict: CONFIRMED (with minor fixes to the record's wording).** Every number in the record was reproduced; the certificate
holds with the referee's encoder on 64/64 anchor vectors (8 required, all 64 done); no mathematical gap. Two corrections to
statements (round count, ranges) and one simplification (the mirror family is the forward family under an explicit symmetry of F6,
which the data confirm exactly) are listed under "Fixes".

Commands (from `referee-lockclosure-2026-12-08/`, python-sat; PKG = the unpacked package folder with the closure pickles):
```
python3 item1_interface.py                               -> item1.log           (1 s)
python3 item2_start.py                                   -> own_start.log       (32 s)
python3 item2_certificate.py PKG 100010 000011 100011 001101 101011 010100 110000 111111 -> own_cert8.log (18 min)
python3 item2_certificate_all.py PKG all                 -> own_cert_all.log    (the other 56 vectors, ~25 min)
python3 item3_translation.py                             -> item3.log           (36 s)
python3 item4_sink_soundness.py                          -> item4.log           (20 s)
python3 item5_controls.py                                -> item5.log           (2 s)
python3 symmetry_check.py PKG                            -> symmetry.log        (10 s)
```

---

## Item 1 — own encoder, interface claim: CONFIRMED

One column c of F6 as I encoded it: the 15 three-term GP relations (16 clauses each) of each of the six 6-sets A ∪ {c, c+1},
A ∈ {0123, 0234, 0345, 0456, 0135, 0156}; for each cell G = {i, i+1, c, c+1}, i = 1..6, literals p_i → (ε_G χ(G) = +1 and the four
coordinates χ(G with g_k → 0)·χ(G) < 0) and (ε_G χ(G) = −1 and four coordinates negative) → n_i; gain ≥ g as
atleast(p_1..p_6, ¬n_1..¬n_6; g + 6). 1707 clauses per column at g = 3 (package: same relation 6-sets, 61 chirotope variables per
column in both).

Shared chirotope variables, computed from the clause sets (`item1.log`, V = 16):
```
columns 9 and 10:  24 variables = the 17 sets T ∪ {10} (T = 012,013,015,016,023,024,034,035,045,046,056,123,135,156,234,345,456),
                   (0,6,7,10), and the six anchors χ(A)          -> exactly the record's list: True
columns 9 and 11, 9 and 12:  the six anchors only                 -> True
columns 8 and 9:   the same pattern at label 9                    -> True
of the 56 sets T ∪ {10}, T ⊂ {0..7}: 18 occur in some column, 38 occur nowhere (free)
```
The 19 sets with both 9 and 10 belong to column 9 alone, the 19 with 10 and 11 to column 10 alone; so the interface is exactly
17 + 1 + 6 = 24 signs, of which the 6 anchors are constants along the word and the 18 others are the state. Consequently the
clauses of a word form a path-structured system (consecutive columns share I(j), non-consecutive columns share only anchors), and
reach(w B) = T_B(reach(w)) exactly — the transfer argument of section 2 is the correct semantics, not an approximation.

ε: from the geometry (sign of the 5×5 determinant [hom barycentre; hom G] on the moment curve, normalised at (0,1,2,3)), ε = +1 on
all 78 staircase cells at V = 16 and all 136 at V = 20, and my ε agrees with the package's `orient` on every facet at
V = 12, 16, 20. Proof for every V: for points on the moment curve the sign of det[hom v; hom G] (G sorted) is (−1)^{#{g ∈ G : g < v}},
which is 0, 2 or 4 for every vertex v outside a non-wrapping facet {i,i+1,j,j+1}; so every vertex, hence the barycentre, lies on
the positive side, and (0,1,2,3) is itself non-wrapping, so the normalisation changes nothing. (Equivalent to the ridge-move proof
in the rung-2 review.)

## Item 2 — package reruns and certificate with the referee's encoder: CONFIRMED

Package `verify` (from the saved closures, JSON removed first and regenerated): 64/64 `certificate: true`, closure sizes
308–7,821, sum 109,434, output byte-identical to the packaged `p287g_VERIFY.json` (1373 s here).
Package `mirror` (recomputed from scratch, `p287g_mstart.pkl` kept): 64/64 `certificate: true`, sizes 308–7,821, sum 109,434,
rounds ≤ 8, all `complete`; JSON byte-identical to the packaged `p287g_MIRROR.json`, and the 64 recomputed mirror closure
pickles are identical as state sets to the packaged ones (2260 s here).

Own encoder:
* Start states of "23" (columns 9, 10 → I(11)), own enumeration over anchors × state: **54,630 states over 64 anchor vectors,
  126–3,030 per vector, identical state sets to `p287g_start.pkl` anchor by anchor.**
* Certificate for the 8 requested vectors (`own_cert8.log`): start ⊆ C (start recomputed), T_13(C) ⊆ C, T_22(C) ⊆ C,
  T_3(C) = T_23(C) = ∅:
```
anchor  closure start  T13 succ  T22 succ  T3  T23  certificate
100010   7821   1878     3069      6549     0   0    True   (largest)
000011   6561   3030     3348      5066     0   0    True
100011   6481   1521     2008      5292     0   0    True
001101   5163   1351     2149      4582     0   0    True
101011    311    126      291         0     0   0    True   (smallest)
010100    310    208      188         0     0   0    True
110000   1665   1253     1402       928     0   0    True
111111    774    766      731         0     0   0    True
```
* The other 56 vectors with the same script (`own_cert_all.log`): all `certificate: True`. **Over all 64: closure sizes sum
  109,434 (308–7,821), recomputed start states sum 54,630, every start set inside its closure, T_13 successors 69,581 and T_22
  successors 58,388 all inside the closures, T_3 and T_23 successors 0 everywhere.** Closure sizes per vector match
  `p287g_VERIFY.json` exactly (they are the same pickles; what is independent is the start sets and the four successor maps).

## Item 3 — translation invariance: CONFIRMED

Transition relation (T_13, T_22, T_3, T_23) computed three ways for 300 (anchor, state) pairs — 240 closure states of six anchor
vectors and 60 random pairs — with the own encoder at J = 9 / V = 16, the own encoder at J = 12 / V = 20 (interface relabelled
T ∪ {9} → T ∪ {12}), and the package's `column_clauses` at J = 9 / V = 16: **0 mismatching successor sets** (`item3.log`).
101 of the 300 sources have successors; summed successor counts 12,931 (T_13), 11,240 (T_22), 72 (T_3), 8 (T_23) — the last two
come only from the random states, i.e. the kill tests are not vacuous. Reason, as in the record: every variable of a column is a
4-subset of {0..7, c, c+1}, the relabelling is order-preserving for c ≥ 8, ε = +1 throughout.

## Item 4 — soundness of the relaxation chain: CONFIRMED; sharper ranges

* **F6 ⊆ F3 ⊆ all-GP as clause sets.** F6's six 6-sets A ∪ {c,c+1} are among F3's 6-sets (part outside {0..6} in ≤ 2 consecutive
  labels), and both are among all 6-subsets of the V points. The sink definitions and gain constraints are the same. So every
  model of the full system is a model of F6, and a word UNSAT in F6 is UNSAT in F3 and with all 3-term GP relations. Checked by
  running 233 (UNSAT) and 33 (SAT) with all 222,561 GP clauses at V = 12.
* **Sink encoding exact for "≥".** For a real configuration, p := positive-sink indicator and n := negative-sink indicator satisfy
  every sink clause and give the exact gain; conversely any model has Σp − Σn ≤ actual gain. So the chirotope projections of the
  models of "gain ≥ g" are exactly the chirotopes with actual gain ≥ g. Verified exhaustively for one cell (32 sign patterns ×
  g ∈ {−1,0,1}, 0 mismatches, rows 1 and 6) and on 4000 random 25-sign patterns × g = 0..3 for a whole column with both encoders
  (0 mismatches each, `item4.log`).
* **Free left context.** The theorem's instances constrain only the word's own columns; any additional constraint (earlier
  columns, other relations, anchored start) shrinks the model set, so forbiddenness is inherited.
* **Therefore the Theorem holds with all 3-term GP relations** — in particular for every chirotope, hence every real point
  configuration, with the staircase/sink/ε conventions of the setting — **at every column position j ≥ 8 and every
  V ≥ j + len + 1.** The record's "j ≥ 9, V ≥ j + len + 4" is correct but not sharp: j ≥ 8 is what makes (6, j) a staircase cell
  and the relabelling order-preserving (7 < j); V ≥ j + len + 1 is what makes the last cell {i,i+1,j+len−1,j+len} exist (no spare
  column is used by any clause). Confirmed directly: 233 UNSAT at J = 8, V = 12; 23133 at (8, 14); 2322223 at (8, 16); 33 SAT at
  (8, 11). Not claimed, and not covered: instances starting at columns ≤ 7 (fewer than six rows), i.e. the anchored start rules.

## Item 5 — sanity controls: CONFIRMED

Direct whole-word SAT, own encoder, J = 9, V = J + len + 4 (`item5.log`): **233 UNSAT, 23133 UNSAT, 2322223 UNSAT; 33 SAT**
(also 3, 22, 23, 32, 323 SAT; 332, 333 UNSAT; mirror words 332, 33132, 3222232 UNSAT). All in < 0.2 s each.

## Item 6 — statements in the record

1. **"complete in ≤ 6 rounds" (forward family, section 2) is wrong; it is ≤ 8.** `p287g_RESULTS.json` holds 52 of the 64 vectors
   (max 6 rounds); `p287g_close_all.log` shows anchor (0,0,0,0,1,1) closing in 8 rounds and (0,0,0,0,0,1) in 7. By the symmetry
   below the forward round count at a equals the mirror count at ā, and the mirror JSON reaches 8. Harmless (closedness is what
   the certificate checks, and `verify` covers all 64), but the sentence and the "RESULTS.json" reference should say 64 vectors, ≤ 8.
2. **Ranges** (item 4): "j ≥ 9, V ≥ j + len + 4" → provably "j ≥ 8, V ≥ j + len + 1"; the stated ranges are safe.
3. **The mirror family is the forward family under a symmetry of F6 — section 3 is a consistency check, not new content.**
   Let π reverse the column labels of the word's window (π(c) = 2J + n − c on {J..J+n}, identity on {0..7}) and put
   Φ(χ) = −χ∘π (χ on ordered 4-tuples). Φ maps the 6-sets A ∪ {c,c+1} onto the 6-sets A ∪ {π(c+1), π(c)}, i.e. column c onto
   column π(c+1), and preserves every 3-term GP relation (the relation is invariant under relabelling and under global negation).
   Coordinate products χ(H_k)χ(G) are invariant under both. For a cell G = (i,i+1,c',c'+1) of the image column,
   Φ(χ)(G) = −χ(i,i+1,π c', π(c'+1)) = −(−1)·χ(i,i+1,π(c'+1),π c') = +χ(cell of the source column), because the two column labels
   come out in decreasing order (one transposition) — so the signed sink value of every cell is preserved, and with ε = +1 the gain of
   column c becomes the gain of column π(c+1). Hence Φ is a bijection between the F6 models of a word w at columns J..J+n−1 and the
   F6 models of reverse(w) at the same columns, with the anchor vector complemented and the interface bits complemented (the sets
   T ∪ {j} are sorted with j last, so they are just negated). Consequences, all confirmed
   exactly on the package's data (`symmetry.log`): mirror start states at a = bitwise complement of the forward start states at ā
   (64/64 as sets); mirror closure at a = complement of forward closure at ā (64/64 as sets, hence the "same multiset of sizes");
   mirror rounds at a = forward rounds at ā on the 52 documented vectors. The same Φ (extended by the identity) is a symmetry of
   F3 and of the all-GP system too, so in all three systems the forbidden middle words are closed under reversal — which the
   pipeline record observed empirically ("closed under reversal"). The record may keep section 3 as a check, but the Theorem's
   second half follows from the first by this lemma.
4. Packaging: `p287g_RESULTS.json` is cited as the closure results but covers 52 vectors; 11 more are in `p287g_close_all.log`;
   the only complete record of the 64 closures is `p287g_VERIFY.json` + the pickles. The mirror certificate is computed in the same
   run as its closure (it does re-enumerate all successors of the full closure, so it is a genuine closedness check), not from
   saved pickles by a separate phase as `verify` is; worth one sentence. F3 is used in section 0 without definition in this record
   (it is defined in the pipeline record).
5. Section 1 (interface), section 2 (induction: start ⊆ C, C closed under T_13, T_22, T_3(C) = T_23(C) = ∅, hence every word
   2 3 B^t 3 and 2 3 B^t 2 3, including t = 0), the ≥-semantics of the letters, the one-fixed-column step for the first blocks
   after the start (the start instance is itself two columns of the same step at the same labels, so nothing special happens at
   columns 11–12): all correct as written.

---

## Fatal issues
None.

## Must-fix issues
None in the mathematics. Two sentences to correct: forward closure "≤ 6 rounds" → "≤ 8 rounds" (and RESULTS.json covers 52 vectors);
and, if the sharper range is wanted, "j ≥ 9, V ≥ j + len + 4" → "j ≥ 8, V ≥ j + len + 1".

## Minor fixes for the doc
1. State the reversal symmetry Φ = −χ∘π and derive the mirror family from the forward family; keep section 3 as the exact
   consistency check it is (complemented closures at complemented anchors).
2. Replace "ε = +1 ... (rung-2 record §2b, reviewed)" by the one-line Vandermonde argument or the ridge-move proof.
3. Define F3 in the record, or point to the pipeline record's definition.
4. Say explicitly what is not covered: instances of the families starting at columns ≤ 7, and the anchored start rules.

## Most likely way the claim could still be wrong
Not in this package: two independent encoders agree on every state set (54,630 start states, 64 closures) and on every transition
tested; the certificate is a finite object rechecked from scratch; direct whole-word SAT agrees. The residual risk is upstream, as
for rung 2: whether the SAT object (rows 1–6 at view 0, coherent ε normalised at (0,1,2,3), one-directional sinks, gain = signed
sinks) is exactly what the rung-3 programme needs, and — the record says this itself — that the lock families are only one part of
the rung-3 middle language; the start rules, the long-range families and the unclassified 21/31-chains are still open.

## Suggested next path
1. Insert the two wording fixes and the symmetry lemma into the record; mark it cold-reviewed (CONFIRMED).
2. Use Φ to halve all future mirror work (every reversed family comes for free in F6, F3 and all-GP).
3. Proceed as the record's section 6 says: long-range anchor lemmas (finite SAT checks), then shape families + explicit closure for
   the unclassified 21/31-block chains, then exactness of the rule set against F3 to n ≈ 12 and the automaton certificate.
