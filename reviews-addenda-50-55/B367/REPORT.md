# B367: cold reading of Theorem 4 of P832 against Curve/Statement.lean

**Verdict: SAME WITH REMARKS. The Lean proof is complete. No error found in Theorem 4 of the page; three small wording gaps (section 4), all harmless.**

## 1. What the page says, and the differences
Read from P832, P825 3.1 and P829 before opening Statement.lean:
- f, g = minimum of finitely many affine functions of the plane; finitely many hubs (t_x, h_x), t_x > 0.
- Signs (+): in SOME linear coordinates every gradient of f is (>0, >0), every gradient of g is (>0, <0). "Every" includes pieces that are never smallest.
- Member (p,q,x): a point v strictly inside both cells, F_x(v) = 0, F_y(v) < 0 for every other hub. Family: no two members share a pair.
- Conclusion: |M| <= 2|X| + 27 (|P||Q||X|)^(1/2); with at most n of each: <= 29 n^(3/2).
- General position is NOT a hypothesis; the page gets it by a small move inside the proof.

Lean says the same. Differences, none of which weakens the theorem:
| point | page | Lean | effect |
|---|---|---|---|
| pieces, hubs | sets | indexed; repeats allowed | slightly more general; a repeated piece is never in a member (`doubled`; same argument for hubs) |
| empty sets | not discussed | allowed (then M is empty) | harmless |
| cells | f = p, inside the cell | p strictly below all others; f, g not named | same (`page_form`) |
| signs (+) | "linear coordinates" | basis vectors e, d with determinant not 0 | same (`page_form`) |
| family | set of members | Finset of triples | same; finiteness is automatic (`page_form`) |
| types | - | `Type`, not `Type u` | no loss, everything is finite |
| lambda_+(n) | a maximum | written out as a bound for all configurations with at most n of each | same |

`page_form` (my file) derives from `theorem4` the version with finite SETS, f and g as minima, a linear isomorphism for the coordinates, and M any set.

## 2. Is it empty? No
- `nonvacuous` (my file): 2 pieces p, 2 pieces q, 2 hubs in signs (+), a family of 4 members, two on each hub. Four is the most that 2, 2, 2 allows.
  p = (9,7,-1), (2,5,-2); q = (6,-5,-6), (2,-4,-4); (t,h) = (1/4,7), (2,-7); members (0,0,0), (0,1,1), (1,0,1), (1,1,0).
- The square root is of a product of cardinalities, so never of a negative number.
- As the page says, the bound is weaker than the trivial n^2 for small n (up to about 700-800). So small examples cannot test the constant.

## 3. Rebuild
- The Lean files here are identical to those in proj/Curve. All six compiled from source into my own folder, with proj's own build folder taken out of LEAN_PATH. The .olean files are byte-identical to those in proj.
- `theorem4`, `theorem4n`: axioms propext, Classical.choice, Quot.sound only. The same for card_walls, five, main_gen and my three theorems.
- `leanchecker` (kernel replay): exit 0 for all six files and for mine.
- Search: no sorry, axiom, native_decide, set_option, own instance, notation, macro or attribute. Only linter and deprecation warnings.

## 4. The proof against the page
| step | page | Lean |
|---|---|---|
| general position | short argument (small move, shift v, shift all h) | same idea in full: p_i moved by e(mu, mu^2, mu^3), then one shift d of all h; bad e and d are finitely many (`stay`, `gen1`-`gen4`). List differs: different first coefficients, no four pieces in a point, no corner of the f- or g-map on G. It does NOT need the page's conditions on crossings and parallel lines |
| Lemma M+ | quoted from P829 | proved: `on_iff`, `mono`, `Str.between` |
| Lemmas 1, 2 | with pi and L | not used. `no5` is Lemma 1*/2* of P833, with b on or east of the line |
| Lemma 2' | reflection v2 -> -v2 | same `no5` with f and g exchanged (factors s, t) |
| Lemma 3 | at most 10 runs, so r <= 5 | the 10-run statement is NOT proved. `five` proves r <= 5 directly: of six hubs, three lie below and three above one height; on one of the two sides one line stays east, which gives a forbidden word |
| 3n walls | planar map (Euler) | own proof: each wall is charged to a cell and one of three tags (`card_walls`) |
| at least k/2 walls | convex arc meets a line at most twice | same, `cross`, `twice`, `walls_on`; also covers an arc running along a wall |
| count | 180, 27, 29 | same numbers; Cauchy-Schwarz |

**Error in the page?** None found, by the Lean work or by me. I went through Lemmas 1, 2, 2', 3 and the count by hand; the signs and constants are right (2 sqrt(180) = 26.83 <= 27). Small gaps in wording:
1. A hub without members: k = floor((m-1)/2) = -1, and then k^2/4 <= |F_x||G_x| is false. Put k = 0 there. (Lean does.)
2. The general-position list does not exclude that a piece of G runs ALONG a wall line; then the place of the letter in the word is not defined. The page's own shift of all h_x removes this too. Lean does not need it.
3. "At most 3|P| walls" needs walls to be counted as pairs of cells. The page says so in the proof; in Lean it is the definition.

## 5. Not covered by the Lean theorem
- Theorem 5 (all of (PP), n^(3/2) log n): the halving, leaving out gradient 0, the reduction to signs (+).
- M3 with only B in one plane; "every case of M3 with one planar set" (R84); (LQ-B).
- Lemmas 1, 2, 2' in the page's form, and Lemma 3 as stated (10 runs). Only their use, r <= 5, is proved.
- That order n^(3/2) is reached (P825); the guess "6 runs"; the test table; remark T6.
- Everything in P833 except the idea of Lemmas 1*/2* in the constant-h case: not Theorem 6 (direction only, affine w_x), not M3.

## Not checked
That page/P832.md is identical to the project page: I have only the copy given here.

Files: work/Check.lean (my theorems), work/search.py (exact search for the example), work/lc_*.log.

**VERDICT: SAME WITH REMARKS**
