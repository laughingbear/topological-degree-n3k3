# Cold review of `topdeg-cyclic-GP-king-2026-12-06.md` + `p229_edge_king.py` (P229; 2026-12-06, night PT)

Referee: Claude Fable 5.1, cloud session, no prior sight of how the claims were produced. Package: `p229-review-2026-12-06.zip`
(doc, `p229_edge_king.py`, `p226_cyclic_colouring.py`) and `fold-review-2026-12-06.zip` (ORIGINAL `fold.py` / `wsat.py`).
Referee code: `mine/check_original.py` (everything through the original `Fold(V, cyclic(V), gp=True)` + unit clauses) and
`mine/check_geom.py` (solver-free: exhaustive rank-2 enumeration, random real geometry, own exact alpha search). Outputs quoted below.

## Verdict in one line
**The candidate theorem holds, and the edge lemma has a short rigorous proof that does not need SAT at all.** Everything computational
reproduces through the original encoding; the one factual error is "strictly below the 1/8 cap" (false at V = 7 and 9, where
T(k) = floor(V(V-3)/8)); the one over-reach is "the answer appears to be T(k)" (an upper bound on same-sign maps is not a value for
all maps, and nothing in the package shows a same-sign map attaining it).

## R1 (P229: colour class + same-sign + all GP, UNSAT with 2-item core): CONFIRMED
- `python3 -I p229/p229_edge_king.py` (6 s) reproduces the doc's output exactly: facets+GP SAT at V = 11, 13, 14; every colour
  class UNSAT; minimal cores of 2 items, e.g. V = 11 class 0: `[((2,3,8,9),0), ((3,4,7,8),0)]`.
- ORIGINAL encoding (`check_original.py`): `fold.Fold(V, fold.cyclic(V), gp=True)`, unit clauses `chi(G)*eps_G` on all facets, the
  class's sinks asserted via the original's own `m4[v][0]` AND-literals (so the sink definition is the original's, not the copy's),
  Cadical + core minimisation. V = 11 and 13: identical SAT results and identical minimal cores for all three classes
  (`[orig] class 0: 44 items SAT=False; minimal core [((2, 3, 8, 9), 0), ((3, 4, 7, 8), 0)]`, etc.; V = 13 also matches).
- Conventions cross-checked: `fold.cyclic(V)` and `cyclic_facets(V)` give the same facet sets (27/44/77 facets at V = 9/11/14) and
  `wsat.orient` = p226 `orient` up to a global sign (irrelevant: eps -> -eps is chi -> -chi, which fixes GP and the sink conditions).
- Arithmetic: with v = 0 and G = {i,i+1,j,j+1}, `gaps` gives (g1,g2,g3) = (j-i-2, V-3-j, i-1); the anti-diagonal step (i,j) ->
  (i+1,j-1) changes g2-g1 by +3, so the class is constant along anti-diagonals, as the doc says. The two core facets (i,j) = (2,8) and
  (3,7) are the anti-diagonal of the block around edge {3,8}. CONFIRMED.

## R2 (edge lemma): CONFIRMED, with a proof
(a) 7-point check re-run: the copy gives `228 cases ... 0` and `{(1,1): 0, (1,-1): 228, (-1,1): 228, (-1,-1): 228}`. With the ORIGINAL
GP clauses (`Fold(7, cyclic(7), gp=True).cl`, points relabelled 0..6, eps from the full C(V,4)): the same 228 cases give the same
counts `{(1, 1): 0, (1, -1): 228, (-1, 1): 228, (-1, -1): 228}`. Also at full V = 11 (all GP on 11 points, v = 0, block around
{3,8}, both diagonals): other-two signs (+,+) UNSAT, the other three SAT; with no other facet sign imposed SAT. This is the doc's
"minimising the facet-sign part of the core" claim at V = 11.
(b) "Lemma false if either other block facet is negative": CONFIRMED, and strengthened from SAT-SAT to real geometry. 20,000 random
Gaussian 7-point configurations in R^4: 245 double opposite sinks occurred, 0 of them with all four facet signs equal; explicit real
witnesses exist for each of the other-two patterns (+,-), (-,+), (-,-) (coordinates printed in `out_geom.txt`). So the hypothesis
"all four positive" is exactly what is needed, and the failure is realisable, not an artefact of non-realisable chirotopes.
(c) Geometric argument: correct, and here is the clean version, which also covers every 3-term-GP assignment (not only real maps).
Contract by the edge: chi'(p,q) := chi(x,y,p,q) on the five elements a,b,c,d (link cycle) and v. The 3-term GP relations with
sigma = {x,y} are exactly the rank-2 3-term GP relations for chi', so chi' is a uniform rank-2 chirotope; every rank-2 chirotope is
realisable by vectors in R^2 (it is a cyclic order of signed vectors). "v is a sink of (x,y,p,q)" implies chi'(v,q)chi'(p,q) < 0 and
chi'(p,v)chi'(p,q) < 0, i.e. -v lies in the open sector (p,q) of R^2 (only two of the four coordinate conditions are needed).
"All four facets positive" says chi'(a,b) = chi'(b,c) = chi'(c,d) = chi'(d,a): the closed polygon a,b,c,d turns the same way at each
step, by an angle in (0,pi); the total turning is in (0,4pi) and equals 2pi x winding number, hence 2pi: the four open sectors tile
R^2 once and are pairwise disjoint, so -v is in at most one of them. This is the doc's winding argument with "dihedral angle" made
precise (= angle in the quotient R^4/span(C_x,C_y)), and it needs only that -C_v is not in span(C_x,C_y) (general position).
Solver-free verification of this rank-2 form: of the 1024 sign functions on pairs of {a,b,c,d,v}, 384 satisfy rank-2 3-term GP; among
them double opposite sinks with the pair equal-signed occur only with other-two signs (-,-): 16, (-,+): 4, (+,-): 4; with (+,+): **0**.
Consequences: (i) the 228-case run is really one case (the statement is intrinsic to the 7-element OM; V and the position of v only
move sign bookkeeping), (ii) F1 is the same argument with the triangle contracted (rank 1) and needs no GP at all, (iii) the "k-wedge"
generalisation in section 4 (winding <= floor((k-1)/2), so a direction lies in at most that many of the k wedges) is correct by the same
count.
Literature: I am not aware of this lemma stated as such. It is an elementary local-degree fact (consistently oriented simplices around
a codimension-2 face have local winding number 1). One alphaXiv search (topological degree / cyclic polytope / oriented matroid /
winding number) returned only the simplicial-degree papers (e.g. 2512.01137, 2511.10870) and nothing on this. No reference claimed.

## R3 (king bound): CONFIRMED
Staircase: facets avoiding v = 0 are exactly {i,i+1,j,j+1} with 1 <= i, i+2 <= j <= V-2 (no wrap possible, since any wrap facet
contains 0); count (V-3)(V-4)/2, checked V = 7..15. King edges, each checked by hand:
- (i,j)-(i,j+1) and (i,j)-(i+1,j): share a triangle -> F1 edges.
- (i,j)-(i+1,j+1), j = i+2 (staircase diagonal): {i..i+3} and {i+1..i+4} share the triangle {i+1,i+2,i+3} -> F1 edge, as the doc says.
- (i,j)-(i+1,j+1), j >= i+3: block a = i, b = j; all four cells (i,j),(i,j+1),(i+1,j),(i+1,j+1) are in the staircase (j+1 <= V-2 is
  forced by the second cell existing), the link is a 4-cycle ({i,i+1,i+2} and {j,j+1,j+2} disjoint, no wrap, 0 not involved).
- (i,j)-(i+1,j-1), j-1 >= i+3: block a = i, b = j-1; same check. For j = V-2 the diagonal partner (i+1,V-1) does not exist, so no edge
  is claimed there; the blocks around edges {i+1, V-1} contain v and are never used.
So every king edge is an F1 edge or a diagonal of a complete 2x2 block of facets avoiding v, and sinks are independent (F1 holds for
every sign assignment; the edge lemma for every GP assignment). alpha formula: rows i = 1..V-4 have lengths V-3-i, right-aligned;
the clique cover (pairs of columns from the right in row pairs (1,2),(3,4),...) and the construction (every other cell of every other
row) both give sum_{L = V-4, V-6, ...} ceil(L/2) = T(floor((V-3)/2)); redone by hand for V = 9..12. Independent exact search
(own branch-and-bound, no networkx): alpha = 3,3,6,6,10,10,15,15,21 for V = 7..15 = T(k). Script values V = 7..14 reproduce.

## R4 (candidate theorem): CONFIRMED
Derivation complete: for same-sign, M_4(v) = #sinks at v <= alpha(king staircase) = T(k), at every v, whether or not M_4 is constant.
End-to-end in the relaxation with the ORIGINAL encoding (same-sign units + all GP, `atleast` on `m4[0]`): M_4(0) >= T SAT and
M_4(0) >= T+1 UNSAT at V = 9, 10, 11, 12 (T = 6, 6, 10, 10). So the bound is tight in the GP relaxation (not necessarily by a real map).
Hidden assumptions to state: (1) general position (all 4x4 minors nonzero) for real maps; a real map with all facet minors nonzero can
be perturbed to general position without changing the degree (the image misses the origin), so "every real vertex map with all facets
positively oriented" is fine once that sentence is added; (2) "same-sign" = s_G = +1 for ALL facets, including those containing v
(the lemma at v uses only facets avoiding v, so the hypothesis could be weakened to "all facets avoiding v positive" for the bound
at v); (3) degree is only defined when M_4 is constant, but the bound is per-vertex and needs no constancy.
Error: "strictly below the 1/8 cap" is false for V = 7 and 9: T(k) = 3 = floor(21/8) and 6 = floor(54/8). As real numbers
T(k) <= (V-1)(V-3)/8 < V(V-3)/8 always, but the degree is an integer and the integer cap floor(V(V-3)/8) is met at V = 7, 9.
Strictly below holds for V >= 10 (checked to V = 15).

## R5 (comparison with 6, 6, 10, 10, 15): CONSISTENT
T(floor((V-3)/2)) = 6, 6, 10, 10, 15 for V = 9..13, equal to the quoted maxima. Consistency only: the quoted maxima are over all maps,
this bound is over same-sign ones, so the comparison shows same-sign max <= overall max = T(k); whether a same-sign real map reaches
T(k) is not in this package (the relaxation reaches it, R4).

## R6 (scope): CONFIRMED with one over-reach
Section 4 correctly limits the result to same-sign assignments and to C(V,4). Over-reach in section 3: "the answer appears to be
T(floor((V-3)/2))" — the package proves an upper bound for same-sign maps; the identification with the true maximum for all maps rests
on the earlier computations (not here) and on nothing for V >= 14. Also the title's "= the known true maxima" should read "equals the
known maxima for V = 9..13". The section-4 k-wedge remark is correct (see R2c) and could be stated as a lemma rather than a "suggests".

## Fixes needed in the doc
1. Replace "strictly below the 1/8 cap" by "below the integer cap floor(V(V-3)/8) for V >= 10 (equal at V = 7, 9)".
2. Replace the SAT-verified edge lemma by the rank-2 contraction proof above (or keep SAT as a check and state that the 228 cases are
   one intrinsic case); say that F1 is the rank-1 analogue and needs no GP.
3. Add the general-position assumption for real maps and the perturbation remark; note the bound is per-vertex.
4. Section 3 last bullet: "the answer appears to be T(k)" -> "T(k) is an upper bound for same-sign maps and matches the known
   all-map maxima for V = 9..13; tightness by a same-sign real map is open".
5. Add the R4 relaxation result: same-sign + GP reaches T(k) at V = 9..12 (bound tight in the relaxation).
6. Status line: cold-reviewed; sections 1-3 CONFIRMED.

## Most likely way the whole claim could still be wrong
The chain (sink = -C_v in cone(G); M_4(v) = degree; F1; edge lemma; king alpha) now has every link either proven here or reproduced
through the original encoding, so I do not see a hole in the upper bound itself. The residual risk is upstream and definitional: the
identity M_4(v) = deg and the orientation convention come from `wsat.py` (reviewed 11-28), and "same-sign" is defined relative to
that convention; if the reviewed convention were off by a facet-dependent sign the "same-sign" class would not be the class of
positively oriented maps, and the theorem would be about a different (though still well-defined) class. The other way the result
could mislead rather than be wrong: it may describe an empty or small class — if the known maxima 6, 6, 10, 10, 15 are attained only
by mixed-sign maps, the theorem explains the numbers without explaining the maximisers.

## Suggested next path
Ask the solver for a same-sign real-looking witness: same-sign + GP + M_4(0) = T(k) at V = 9, 11, then try to realise the chirotope
(or check whether the known degree-6/10/15 maps are same-sign). If they are, the king bound is the full answer on C(V,4) for that
class and the mixed-sign case is the only gap; the rank-2 contraction proof should generalise to a block with one negative facet by
counting the winding number (0 instead of 1), which gives the case table of section 5.2 for free.
