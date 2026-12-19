# n = 4: the maximal topological degree on C(17,4) is 28 and on C(19,4) is 36 — one SAT question at one vertex (2026-12-17)

> **Status:** cold-reviewed. The mathematics was reviewed in batch 46 (CONFIRMED, with an independent encoder and DRAT proofs checked by
> drat-trim for every V listed; wording and attribution fixes applied), the write-up in batch 47 (CONFIRMED WITH FIXES, applied). The
> referees' reports are in [referee/](referee/).

Thirty-ninth addendum. For every vertex map on the boundary of the cyclic polytope C(V,4) (all 4 × 4 minors nonzero, as throughout) the topological degree satisfies
|deg| ≤ D(V) at V = 17 and V = 19, and the bound is attained. Together with the earlier addenda this gives the exact maximum for every
V ≤ 15 and for V = 17, 19. The method is one SAT question per V: the one-vertex count of the twentieth addendum, with only the
three-term Grassmann–Plücker relations through that vertex. It needs no case split and no symmetry breaking, and every proof is a
DRAT certificate checked by drat-trim. V = 16 and V = 18 remain open. *(Update 2026-12-18: V = 16 (21) and V = 21 (45) are settled
in the fortieth addendum, [n4-max-degree-V16-V21/](../n4-max-degree-V16-V21/README.md).)* No novelty is claimed beyond the two values at V = 17 and 19. Found with Claude.

## 1. Statement

D(V) = ⌊(V−3)/2⌋·(⌊(V−3)/2⌋ + 1)/2 as in the twentieth addendum ([n4-same-sign/](../n4-same-sign/README.md)); with m = ⌊(V−1)/2⌋
this is C(m, 2). D(17) = 28, D(19) = 36.

**Theorem 39.1.** For V = 17 and V = 19, the largest |deg| of a vertex map on C(V,4) (all 4 × 4 minors nonzero) is exactly D(V).

The same certificate re-proves |deg| ≤ D(V) for every V ≤ 15 (known: [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md), Theorem
M14 and the table there). The sparse-and-V14 addendum listed the maxima at V = 16 and 17 as "computed but not reviewed"; V = 17 is
now proved; V = 16 is not proved here (see §4; it is proved in the fortieth addendum,
[n4-max-degree-V16-V21/](../n4-max-degree-V16-V21/README.md)).

**Lower bound.** C_k = (−1)^k(1, k, k², k³), k = 0, …, V − 1, has deg = D(V) (`witness.py`, exact integers, V = 5..23 by default, `python3 witness.py N` for V ≤ N; the same family
was checked in batch 46 by three independent methods for V = 5..22). Its vectors y_k = (−1)^k C_k lie on the moment curve, so every
4 × 4 minor of y is positive. (At odd V the cyclic family of Theorem C, [n4-bounds/](../n4-bounds/README.md), also attains D(V).)

## 2. The reduction to one formula

**The one-vertex count** (twentieth addendum, §2). For a map in general position and any vertex v, u = −C_v is a regular value and

    deg = M_4(v) = Σ s_G  over the facets G ∌ v of which v is a sink (−C_v in the open cone of G),

since facets containing v never contain −C_v in their cone. (Equivalently deg = ½·lk(Γ, −Γ), [n4-linking/](../n4-linking/README.md).) On C(V,4) take v = 0; the facets not containing 0 are the
F_ij = {i, i+1, j, j+1} with 1 ≤ i, i + 2 ≤ j ≤ V − 2 (the "cells" of the open path C_1, …, C_{V−1}).

**Everything is a sign of a minor.** Put w = −C_0. Whether w lies in the open cone of F_ij is decided by the signs of
det(F_ij) and of the four determinants with w in place of one generator (all four must have the sign of det(F_ij)), and s_G is the sign
of det(F_ij). So deg is a function of the chirotope χ of (w, C_1, …, C_{V−1}) (the signs of its C(V, 4) maximal minors).

**The relaxation.** The chirotope of any real configuration in general position satisfies the three-term Grassmann–Plücker
relations: for a pair σ and x_1 < x_2 < x_3 < x_4 outside σ, the numbers χ(σx_1x_2)χ(σx_3x_4), −χ(σx_1x_3)χ(σx_2x_4),
χ(σx_1x_4)χ(σx_2x_3) are not all of one sign. (Replacing C_0 by w = −C_0 changes the sign of every minor containing that label, which
preserves these relations.) The formula keeps only the relations whose six labels include w.

**Formula G(V).** Boolean variables: the C(V, 4) signs χ(Q). Clauses: the three-term relations through w; for each cell a variable P
(true only if the cell is positive and contains w) and a variable N (forced true if the cell is negative and contains w); a
cardinality constraint Σ P − Σ N ≥ D(V) + 1 (sequential counter, python-sat). Every real map with deg ≥ D(V) + 1 gives a model, so
**G(V) unsatisfiable ⇒ deg ≤ D(V) for every map on C(V,4)**; the mirror map (reflect one coordinate) gives deg ≥ −D(V).

**Proof of Theorem 39.1.** G(17) and G(19) are unsatisfiable, by CaDiCaL with DRAT proofs verified by drat-trim (§3). The lower bound is
the map above. ∎

The encoder `enc.py` (batch 46's, written from the definitions) was tested both ways (`logs/t_C2_*.log`):
- on 152 exact real maps (V = 5..12; random, perturbed and exact moment curves) the real chirotope satisfies every clause of the version
  with all relations, and with χ fixed to that chirotope the formula is SAT at threshold J and J − 1 and UNSAT at J + 1, where J is the exact count;
- at threshold D(V) it is SAT for V = 5..13, and the count recomputed from each model by separate code is exactly D(V);
- without the Grassmann–Plücker relations it is SAT for V = 8..12, so the relations are essential (at V = 6, 7 the membership clauses
  alone suffice); three solver/encoding combinations agree on UNSAT at D(V) + 1 for V = 6..12.

## 3. The certificates

CaDiCaL rel-2.1.3 (f13d744) with a DRAT proof, checked by drat-trim (2e3b2dc); one formula per V, no cubes. Times on one core of a
cloud container (`logs/proof_V*.log`):

| V | D(V) | sign variables C(V, 4) | variables / clauses (with counter) | solve | proof | drat-trim |
|---|---|---|---|---|---|---|
| 5–13 | 1, 1, 3, 3, 6, 6, 10, 10, 15 | 5 – 715 | ≤ 2,574 / ≤ 193,920 | ≤ 2.4 s | ≤ 2.2 MB | VERIFIED (≤ 1.3 s) |
| 14 | 15 | 1,001 | 3,880 / 314,780 | 77 s | 35.7 MB | VERIFIED (49 s) |
| 15 | 21 | 1,365 | 5,369 / 488,664 | 6.6 s | 4.6 MB | VERIFIED (2.5 s) |
| **17** | **28** | 2,380 | 10,002 / 1,063,804 | 88 s | 27.9 MB | **VERIFIED** (35 s) |
| **19** | **36** | 3,876 | 17,147 / 2,083,176 | 900 s | 185 MB | **VERIFIED** (283 s) |

(V = 5 is trivial: one cell, and the formula contains the empty clause.) The CNF files are not shipped (the largest is 63 MB);
`prove.sh` rebuilds them (byte for byte with python-sat 1.9.dev27; compare the printed sha256 with the line for `cnf/V…` in
`cnf.SHA256SUMS`) and re-runs solver and checker. It leaves the CNF in the current directory and writes the proof to /tmp (185 MB at
V = 19):

    ./prove.sh 17 PATH/TO/cadical PATH/TO/drat-trim       # needs python-sat; prints the sha256, s UNSATISFIABLE, then s VERIFIED (about 2 min)

## 4. Remarks

1. **What is used.** Only the one-vertex count (twentieth addendum) and the three-term relations through one vertex. The fold lemma
   (Lemma 20.1) is not needed separately: it uses no relation between the signs (twentieth addendum, §2), and the membership clauses of
   the formula already imply it. Neither the relations away from the vertex nor
   any real-geometry fact beyond the relations is used.
2. **Even V is the hard case for the solver.** In the finder's runs G(16) and G(18) gave no answer within 1150 s (about 19 minutes;
   not reviewed, logs not included). Odd V needs no separate content: by Lemma A of the fifth addendum
   ([n4-two-removal/](../n4-two-removal/README.md), Corollary in §2) the maximum on C(V,4) is at most the maximum on C(V−1,4) plus
   b = ⌊(V−3)/2⌋, and at V = 2m + 1 this turns the bound D(2m) at the even V below into D(2m) + (m − 1) = D(2m + 1). The
   twenty-first addendum ([n4-prefix-law/](../n4-prefix-law/README.md)) reduces the general bound to an inequality needed only at even V.
   So the even values are where the content is.
3. **Rigidity at odd V (checked, not used).** For V = 5, 7, 9, 11, 13, exactly one uniform chirotope on the labels 0, …, V − 1 satisfies
   all three-term relations and has one-vertex count ≥ D(V) at every vertex: the alternating one, χ(a, b, c, d) = (−1)^{a+b+c+d}. For real
   maps this says: deg = D(V) if and only if y_k = (−1)^k C_k is totally positive (deg = −D(V): totally negative). (Exhaustive SAT
   enumeration; uniqueness by a DRAT-checked UNSAT after excluding it; `logs/rigid_*.log`.) At even V there are many (216 at V = 6).
4. **Not claimed.** Nothing at V = 16, 18 or V ≥ 20; nothing beyond cyclic polytopes. The general conjecture (|deg| ≤ D(V) for all V,
   i.e. the constant 1/8) is open; the best bound proved for every V is U38(V) ≤ (3/20)V² + V/20 + 17/5
   ([n4-heptagon-rate/](../n4-heptagon-rate/README.md)). *(Update 2026-12-19: now min(U38(V), ⌊9V²/64⌋); the second is smaller at
   V = 19 and from V = 22 on (checked to 3000); [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md).)*

## 5. Files

- `README.md`; `enc.py` (encoder: `python3 enc.py n K w seqcounter out.cnf`, n = V − 1, K = D(V) + 1); `prove.sh` (build, solve,
  check); `cnf.SHA256SUMS`; `witness.py` (the lower-bound maps, exact);
- `logs/proof_V*.log` (the batch-46 runs, V = 5..15, 17, 19), `logs/t_C2_*.log` (encoder tests), `logs/rigid_*.log` (rigidity);
- `referee/REPORT.md` (batch 46; it reviews the project record, and its section references are to that record), `referee/REPORT-writeup.md`
  (batch 47, this write-up), `referee/rigid.py`, `referee/t_C2_validate.py` (they keep the referee's working paths and import the referee's
  helper module, which is not included, so they are not runnable as shipped; the scripts behind `t_C2_poscontrol.log`, `t_C2_cross.log`
  and `rigid_drat.log` are not included);
- `SHA256SUMS`.

## 6. Review

The bound was found by a Claude subagent (with its own encoder and solver runs); the cold review (batch 46, 2026-12-17) rebuilt the
encoder independently from the definitions, produced and checked all the DRAT proofs listed here, re-checked the reduction by hand and
on 1,232 exact polygons, and the rigidity and lower-bound claims. It found no critical error; its two moderate findings were about
what is new (only V = 17, 19) and attribution (the one-vertex count, the fold lemma, Lemma A and the parity reduction are earlier
addenda), both reflected here. The write-up review (batch 47, `referee/REPORT-writeup.md`) re-checked every number of this README, re-ran `prove.sh` for V = 5, 9, 11, 13,
15, 17 (all VERIFIED), rebuilt all thirteen CNFs byte for byte, and re-checked the reduction on 60 further exact maps.

## 7. References inside this repository
One-vertex count, fold lemma, D(V): [n4-same-sign/](../n4-same-sign/README.md). V ≤ 15: [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md).
Lemma A and the step from even to odd V: [n4-two-removal/](../n4-two-removal/README.md) (fifth addendum). Reduction to even V:
[n4-prefix-law/](../n4-prefix-law/README.md) (twenty-first addendum).
Linking form: [n4-linking/](../n4-linking/README.md). Cyclic family (Theorem C): [n4-bounds/](../n4-bounds/README.md).
