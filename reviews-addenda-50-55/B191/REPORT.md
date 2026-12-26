# REPORT, reader 2 of round 16 route 2 (review B191), 2026-12-24 ~22:50 PT to ~23:45 PT
I am a cold reader and wrote none of the texts. I read BRIEF.md, ROUTE-2-REPORT.md, texts/P695-route-B.md, texts/B190.md
and data/. All programs are mine, written from the definitions, in work/ (I did not have or use the author's code).
Exact arithmetic throughout (integer Bareiss signs; the model is finite combinatorics). Details: NOTES.md.

## Verdicts
| # | claim | verdict |
|---|---|---|
| 0 | setting: v,u,w,x,y,z,z' are 7 distinct corners | **CORRECT AFTER REPAIR** (not said in the report; repair below) |
| 1 | Lemma 1 (7 corners are in cyclic position, Gale vectors) | **CORRECT** (one wording repair) |
| 2 | Lemma 2 (degree 3 among 7 iff distance 2, link) | **CORRECT** |
| 3 | Corollary 3, heptagon u x v y w z' z, 4 cases t in {x,y,z,z'} | **CORRECT** |
| 4 | Lemma 4 (swap rule) | **CORRECT** |
| 5 | Lemma 5 (partner pairs: equal / meet / disjoint) | **CORRECT** |
| 6 | Lemma 6 (the corner v forbids uw locally) | **CORRECT** |
| 7 | Theorem A (10 cases) | **CORRECT** |
| 8 | R2 from the E8 lemma (4 cases t = tau a b) | **CORRECT** |
| 9 | E8 lemma, hand proof 8.1 Steps 1-6 | **CORRECT** (one wording repair in Step 6) |
| 10 | 36-case role table | **CORRECT** (my own program; all assignments, 8 instances, 0 failures) |
| 11 | t = abc: reduction to the two views (D), (W) | **CORRECT** (valid relaxation) |
| 12 | t = abc: exhaustive check, 91 extensions, 0 survivors | **CORRECT** (reproduced with my own program); it is a computer check, not a hand proof |
| 13 | exact tests on data/ | **CORRECT**: 0 failures in every lemma |
Overall: **R2 is PROVED in all 15 cases**: 14 by hand (Lemmas 1-6, Theorem A, E8), t = abc by a small exhaustive finite check
(2,981,160 pairs, a few seconds) that I reproduced independently. Nothing wrong found; three small repairs only.

## Repairs (all one line, none changes a result)
1. **Distinct corners** (needed for the heptagon). w in {x,y} is impossible (w would be in the link of vw). w = z forces
   u in link(vz) = {x,y,z'}, so u = z'; then the link of v (a 2-sphere) contains uxy, uyw, uxw, wxy, a closed tetrahedron
   boundary, so v has 4 neighbours: impossible for V >= 6.
2. **Lemma 1**: "g_i != 0 ... else 5 points dependent" — the 5-point reason is for "g_j not on R g_i". g_i != 0 because
   the other six span R^4, so some dependence has lambda_i != 0.
3. **E8 Step 6**: in both survivors (miu,miu) and (ium,ium) four corners have empty intersections, not three; read
   "at least three empty and two one-point". My table checked every choice of O (3 empty) and {a,b} (2 one-point):
   (miu,miu): a,b = u_A,u_B, 4 choices of O; (ium,ium): a,b = m_A,m_B, 4 choices; E8-2 holds in all 8.

## What I derived again by hand
- Lemma 1: Gale plane, sign rule <n_i,g_j> = s_j r_j sin(th_j - th_i), N_i = 3, N_{i+1} - N_i = [s_i = -] - [s_{i+1} = +],
  alternating signs, alternation across the junction. Matches the literature (from memory, no search done: every
  neighbourly 4-polytope with 7 vertices is cyclic, Gruenbaum; neighbourly 4-polytopes are rigid, Shemer 1982). Lemma 1
  is the stronger oriented-matroid form, proved directly.
- Lemmas 2, 4, 5, 6, Corollary 3, Theorem A: every line.
- E8: Steps 1-5 line by line (incl. the matching N-q = Y k a k' X p r and the contradiction for X = b); Step 3's four
  placements also by program; Step 6's D table also recomputed from the definition; R2 from E8.
- t = abc: (D) by heredity + Lemma 5 in {u,w} + K; (W) by Lemma 6 for n = a,b,c; both concern only 6-sets in {u}+J9 or
  {w}+J9, with J9's splits common. Every real configuration gives a pair of one-corner extensions of the heptagon of J9.

## Programs and numbers (all mine, exact)
- work/model.py: one-corner extensions of a heptagon: **91** (each verified cyclic on all eight 7-sets).
- work/all8.py: 360 x 91 = 32,760 labelled 8-corner structures (all distinct).
- work/e8.py, e8b.py: **504** structures with kk'|{tau,a,b} (same as the author), **72** (structure, tau) instances meet the
  E8 hypothesis (24 per fixed tau), **0** failures. Without the "not degree 3 in N-a, N-b" hypothesis: 432 of 504 fail.
- work/step36.py: Step 3 placements and the 36-case table (above).
- work/lem_model.py, lem245.py: Lemmas 2, 4, 5 on the heptagon; Lemma 6, Theorem A and the heptagon order in all 22
  eight-corner structures with vu|xyz, vw|xyz': 0 failures.
- work/abc.py: 360 labellings x 91 x 91 = 2,981,160 pairs; (D) alone 192,672, (W) alone 227,148, both **0**.
  Control abc_meet.py: "meet" alone instead of (W): 13,968 survivors.
- work/contain.py: 600 real 8-corner split systems (random relabelling) all lie in the 32,760 model structures.
- work/geo.py, realtests.py on data/ (431 shapes V = 10 with every 7- and 8-subset; 12 records V = 12..23 sampled):
  Lemma 1: 99,720 seven-sets; Lemma 2: 2,094,120 edges; Cor. 3 / Lemma 4: 104,496; Lemma 5: 88,600; R2: 7,994 ordered
  share-2 pairs; Lemma 6: 31,312; E8: 39,654 instances. **0 failures.** E3 from the shadow test equals every header value.
  Control: of 300 random 7-point sets, exactly the 273 with a non-3|3 split have no cyclic order.

## Not checked
- The SAT claims of section 4 (reduce2.py, mus7.py, "32 of the 7-sets"): superseded by section 8; I ran no SAT solver.
- The remark that data/neighborly10 is the complete list (Altshuler 1977 found 431 polytopal neighbourly 3-spheres with
  10 vertices, from memory): not needed any more.
Nothing was written outside /home/claude/round-15/reader-2.
