p=open('P928-proofs.md').read()
def r(a,b):
    global p
    assert p.count(a)==1,(p.count(a),a[:70]);p=p.replace(a,b)
r('as on P922 and P924: common heights','as on P922 and P924; a circle-free family is here always free as well (no two members cross or share an edge, also when two named points lie on one ray) [R1]. Common heights')
r("**So no argument that uses only these patterns, in any number of look-alike copies, gives a contradiction.**","**So no argument that uses only these patterns, or look-alike copies that lie together in one larger pattern of the same kind, gives a contradiction.** Copies glued at private corners are not covered here; see Lemma 3 [R2].")
r("Otherwise y_T - y_T' would vanish on (or be combined from) ker n_T and ker n_T', i.e. be a combination of n_T and n_T'.","Otherwise n_T is a combination of y_T - y_T' and n_T - n_T'; as n_T, n_T' are independent, y_T - y_T' is then a combination of n_T and n_T', so it vanishes on the intersection of their kernels [R3].")
r("So by Lemma 3 this core, and","H has common heights: put p1 < x < p2 < y < p3 < q on the curve (s,s^2,s^3) with heights s^4; for (p1,p2,x) subtract (s-p1)(s-x)(s-p2)^2, for (p2,p3,y) subtract (s-y)(s-p3)(s-p2)^2 (both >= 0 at the six points, 0 only at the three corners); add z, s, r as private corners of the pairs p1p3, xq, qy as in Lemma 2 [R4]. So by Lemma 3 this core, and")
r("(when no accidental coincidences occur).","(when no accidental coincidences occur). [H is our reading of the text of that paper; its picture was not seen.]")
i=p.index('## Statement 4');p=p[:i]
i=p.index('Words. A *linear');p=p[i:]
r('[Two separately written programs: z2.py (390 classes; 217,164 clauses) and z2b.py (495 variables, equalities as clauses; 222,690 clauses): both unsatisfiable.','[Three separately written programs: z2.py (390 classes; 217,164 clauses), z2b.py (495 variables, equalities as clauses; 222,690 clauses), and the reader\'s f2.py: all unsatisfiable.')
r('Satisfiable: with one step only; without equal windows; with crossings allowed.]','Satisfiable: with one step only; without equal windows; with crossings allowed. Any 7 of the 8 windows are enough, no 6 are (B447). Only THREE members are needed for the no-crossing rules: a_01 b_01 c_00, a_11 b_01 c_10, a_11 b_11 c_00, a (6,3) triangle on 6 points; the equal signs of the 12 points do the rest. No short hand proof found.]')
head='''# P928. Families that are not grids: what every dense family must contain, the 14 rules on it, a THEOREM for all group tables, and the new target
Window G, fourth part, 2026-12-25, 21:42 to ~22:45 PT. All work by Claude; no human has checked it. **The wall and (RPS) stay OPEN.** Proofs in part 2: **PROVED (1: B447, own programs; five repairs worked in, marked [R1] to [R4]; the fifth is in part 1, section 3)**. Tests: EXACT unless marked.

# Part 1. Results

## 0. In plain words
1. **New theorem (A): the grid theorem holds for the multiplication table of EVERY finite group,** not only for grids. Any fixed share of such a table contains a crossing, a shared edge or a circle once the group is large. For the groups Z_2 x Z_2 x ... a crossing alone is forced. It rests on P926 (now also proved in Lean, P854), on a published theorem of Long, and on one more small computer lemma.
2. **The small patterns that must appear in every dense family do NOT help.** All of them are harmless: they sit in convex shapes, also in many look-alike copies. No "no solution".
3. **Reason, and new target.** A pattern that must appear in every dense family has at least 3 more points than triangles, in every part of it (Lemma 1). Every such pattern we built (up to 48 points and 45 triangles, as full as allowed) is convex. The 4 x 4 pattern of the grid theorem has only 1 more point than triangles, so it can be avoided. A proof needs a sparse pattern with several parts that look ALIKE, not just the presence of a pattern: section 3.

## 1. What must appear in every family of order n^2 edge-disjoint triangles
Points minus triangles is written v - e. "Forced" = in every such family, n large.
| pattern | v, e | status | source |
|---|---|---|---|
| **triangle (6,3)**: three triangles, each two share a corner | 6, 3 | **forced**, and at least delta n^3 copies | Ruzsa, Szemeredi 1978 |
| K(t,t,t) with a private third corner for every edge, any t ("graph-like" patterns) | v - e = 3t | **forced**, for every t also with homogeneous signs | removal lemma + Ramsey, part 2 |
| "s-configurations" (built from forests, hubs shared by whole matchings) | v - e >= 3 | **forced** | [Gyarfas, Sarkozy](https://arxiv.org/abs/2011.13678) |
| **wicket**: three rows and two columns of a 3 x 3 array | 9, 5 | **forced**, even inside larger patterns with 7 and with 9 triangles | [Solymosi 2024](https://doi.org/10.1016/j.disc.2024.114029) |
| **a closed piece ("core": every point in two or more triangles) on at most 15 points** | up to 15, 10 | **some one of a finite list is forced** | [Solymosi, Solymosi 2017](https://doi.org/10.1016/j.jctb.2016.11.001) |
| some 10 triangles on 14 points; e triangles on e + 2 + log2(e) points; now e + O(log e / log log e) | | **some one of a finite list is forced** | same; Sarkozy, Selkow; [Conlon, Gishboliner, Levanzov, Shapira](https://doi.org/10.1016/j.jctb.2022.08.005) |
| **CONJECTURED (Brown, Erdos, Sos 1973): e triangles on e + 3 points, for every e** | e + 3, e | proved for e = 3 only (November 2026); true in families from groups | [Nenadov, Sudakov, Tyomkyn](https://doi.org/10.1017/S0305004119000203); [Long](https://arxiv.org/abs/1902.07693) |
| **first open case e = 4: "our 2 x 2 window (C14) or its folded form (Pasch)"** | 7, 4 or 6, 4 | OPEN | as reported in Gyarfas, Sarkozy |
| NOT forced: the window alone; the Pasch alone; the sail; six lines of a 3 x 3 array; every pattern with a part of e >= 2 triangles on fewer than e + 3 points; every pattern that is not 3-colourable | | avoidable in dense families | Lemma 1; [Gishboliner, Shapira](https://doi.org/10.1090/proc/15673); [Kwan, Sah, Sawhney, Simkin](https://doi.org/10.4007/annals.2024.200.3.4) |

The list of ALL forced patterns is not known. The first open case is exactly the piece the grid theorem is made of.

## 2. The 14 rules on the forced patterns
**Single patterns.** Exact convex position found for: triangle, window, Pasch, wicket, six lines of the 3 x 3 array, prism, the Fano plane without one line, the 13-point pattern behind Solymosi's wicket theorem. So no rule can exclude them.
**Many look-alike copies.** Graph-like patterns of any size: convex, with homogeneous signs (Lemma 2, proved). The core on 15 points and any number of copies glued on: convex (Lemma 3, proved; exact with 10 copies, 63 points, 50 triangles). The 13-point pattern glued along three points: 3 copies, 40 of 40 ways convex; 5 copies (53 points, 45 triangles), 10 of 10.
**Sparse unions of 3 or 4 look-alike windows** (every part v - e >= 3; random, up to 13 and 16 points), all windows with the same 35 signs, all circle conditions: 300 of 300 and 30 of 30 have a solution in signs (SEARCH, one program). No "no solution".
**Where "no solution" does appear.**
| pattern | windows alike | triangles needed | v - e | forced? |
|---|---|---|---|---|
| 4 x 4 grid (P926) | 8 | 14 of the 16, on 15 points (the same two can be left out each time) | 1 | only in grids and groups |
| 4 x 4 table of Z_2 x Z_2 | 7 or 8 folded windows | 3 (a (6,3) triangle!), no circle rule | 3, but its 12 points carry 16 triangles | only in groups of that kind |

## 3. What larger pattern would be enough: the new target
**(T)** *Find a finite 3-coloured pattern P in which every part of e >= 2 triangles has at least e + 3 points, and a list of parts of P, such that*
*(a) if the listed parts have equal signs, the relations, the no-crossing rules and the circle conditions for the triangles of P have no solution (a finite computer question);*
*(b) for every eps > 0 and every number of colours: however one colours the copies of the listed parts in a family with >= eps n^2 triangles (n large), the family contains P with all listed parts of one colour.*
(T) implies (RPS), hence the wall: colour each part by its signs. The grid theorem is (T) with P = 4 x 4 grid, inside grids only, where the Hales-Jewett theorem gives (b).
**Why these conditions.** The condition "e + 3 points in every part" cannot be dropped (Lemma 1): dense families exist in which every small part obeys it. With an EMPTY list, (a) would ask for a sparse pattern that is impossible by itself: for (RPS) one that cannot be placed circle-free; for the wall one that cannot have common heights [R5]. **We found none:** 28 random patterns, sparse in the strict sense, 3-coloured and as full as possible (v - e = 3) with 12 to 48 points all have an exact convex position (one of them only at the second try of the search); so do all 28 cubic ones (every point in two triangles, up to 39 points), and random ones that are fuller than allowed (e = v at 18 and 27 points, 5 of 5 each; 38 triangles on 36 points, 3 of 4; at 27 points the search first fails at e = 1.2 v). GUESS: every sparse pattern is convex. If that is true, **no finite list of forced patterns, known or still to be found, can prove the wall by its presence alone**; the equal signs in (b) are then needed.
**So the first question for a next step:** a sparse pattern with look-alike windows (or wickets) that has no solution in signs, larger than the unions of 3 and 4 windows tried here. Part (b) is of the kind of the Brown-Erdos-Sos conjecture and is open even for single windows.

## 4. Tests on real objects (EXACT; the 14 rules on all triples of shapes P and Q)
| object | triangles, points | triples tested | rules fire on | (6,3) triangles, with a fired triple | windows, with a fired triple | wickets, with a fired triple |
|---|---|---|---|---|---|---|
| P822 points, V = 12 | 8, 12 | 72 | 2 (the two known circles) | 4, 0 | 2, 0 | 0 |
| P822 points, V = 24 | 32, 24 | 4,368 | 148 | 56, 0 | 52, 12 | 72, 56 |
| P822 points, V = 36 | 72, 36 | 39,160 | 1,370 | 220, 0 | 222, 56 | 600, 440 |
| 7 x 7 grid with 47 | 47, 27 | 13,833 | **0** | 162, 0 | 166, 0 | 507, 0 |
| 6 x 8 complete, no. 1 and 2 | 48, 27 | 14,890 | **0** | 170, 0 | 177, 0 | 540, 0 |
| 5 x 9 complete | 45, 27 | 12,490 | **0** | 140, 0 | 151, 0 | 360, 0 |

("fired" = contains a triple on which a rule fires. A circle that no rule catches is not seen here.) The rules never fire where there is no circle, as it must be.
**How alike are the windows?** On the P822 points all windows have the SAME signs (28 of 28 at V = 24, 110 of 110 at V = 36), and circles are everywhere. In the circle-free grids nearly all windows differ: 85 windows with 85 different sign lists in six of the seven 6 x 8 grids (84 in the other), 91 of 91 in the 7 x 7 grid with 47, 70 of 70 at 5 x 9; their best 4 x 4 part would need 71 to 92 of 280 signs changed. This is the grid theorem at work: circle-free means "no order", and a large grid cannot avoid order.

**Compare other windows (12-25):** window C and "cone" reach o(n^2) for the model problem M3 and the plane problem by going from "nearly additive" to complete grids (P833; P944 is a claim still in review): there the look-alike structure comes from additive structure. Theorem A widens the last step to all groups. High-girth families have no such structure at all; for them nothing is known. The statement of the wall is false one dimension up (R173), so a proof of (T) must use sign rules of 3-space; the rules of P926 do.

## 5. Programs
PC `blitz-G-2026-12-26\\pat-final.tgz`: real.c (search for convex position), lib.py (exact test), glue.py, glue2.py, t3.py to t5.py, lemma2.py (exact test of Lemma 3), z2.py, z2b.py, z2.cnf, z2.drup, z2sub.py, sub17.py (which triangles are needed), amalg.py, amalg4.py, test4.py, alike.py; folder reader447.
**Coverage of the literature:** the papers were read through automatic summaries, not word for word; Ruzsa-Szemeredi, Sarkozy-Selkow and Conlon et al. only as quoted by others.

# Part 2. Proofs
'''
open('P928.md','w').write(head+p)
