# REPORT B446: PROOFS-ladder.md (one group on a line, or on r lines)
Cold reader (Claude), 2026-12-25, 21:12 to 21:25 PT. No human has checked this. Read: COMMON.md, PROOFS-ladder.md. Not opened: sat.py, second.cpp, author's folder.

| statement | verdict |
|---|---|
| Lemma 1 (19 colours, Gallai from Hales-Jewett, colour 0, standard position) | CORRECT |
| Theorem 1 | CORRECT (computer-assisted through Lemma 2) |
| Theorem 2 | CORRECT AFTER REPAIR (one unclear sentence for C, below) |
| Theorem 3 | CORRECT |
| Section 2 (times, heights, general position, D, D13 between) | CORRECT |
| Lemmas K, J, mirror and flip forms | CORRECT |
| Rules S1 to S5 | CORRECT |
| Finite lemma / Lemma 2 (4 x 5) | CORRECT, by my own program |
| Run times, conflict count, val.py, vallem.py of the author | NOT CHECKED |

## Derived again by hand
- Lemma 1: sums of words lie in [n,5n]^2, so M1 = 5n. Colour 0 (i) K_(3,3) on a sphere; (ii) 9 arcs are 9 different gaps between at most 8 corners. Other colours: g_k - th_j lies in (-2pi/3, 5pi/3), so in (0,pi). All bars then lie in an open half plane, so w exists.
- Theorem 2: both index changes, ranges 1..2M'-1. Theorem 3: 19r colours, each cell judged by its own V.
- Common heights <=> free and no circle, for grid members: read in COMMON; I only sketched the duality argument (the y's exist iff d12+d23+d31=0 is solvable with d_st separating; its dual is v).
- d nonzero on V; sign of kappa; D13 = (1-l)D12 + l D23, l = kappa23/(kappa12+kappa23).
- K and J line by line, including the cases b_j inner or outer to b_j2, and c_k2 inner or outer to c_k3. Strictness comes from e > 0 (K) and 1-e < 1 with U' > 0 (J).
- S1 (f[234]-f[123] = (p4-p1)F etc.), S2 to S5 at the time of D.

## Program (rules.py, run.py; checks evalm.py, real.py, pak.py, jk.py, small.py)
Orders of places and times are unknowns. 4 x 5: 2,396 variables, 112,784 clauses.
- 4 x 5 UNSAT (CaDiCaL, Glucose); 5 x 4 UNSAT; 5 x 5 UNSAT (CaDiCaL, Glucose, MiniSat, Lingeling).
- 4 x 5 without J and K: SAT. J alone: UNSAT (CaDiCaL, MiniSat). K alone: SAT. 5 x 5 with K alone: UNSAT. Without any one of S1..S5: SAT.
- 3 x 3, 3 x 4, 4 x 3, 4 x 4, 3 x 5, 3 x 6, 3 x 8, 3 x 10: SAT (signs only; this gives no real grid).
- The models of 3 x 3, 3 x 5, 4 x 4 pass a second evaluator written without the clause generator.
- Real points (FLOAT linear program): 3,516 triples with common heights, no rule broken. K: 151, J: 131 sets with the hypotheses and all pairs free: never common heights.
- Pak's free 4 x 5 and 6 x 6 (exact numbers) satisfy S1 to S5 and break J and K.
- My first run gave 4 x 5 SAT. That was an error of mine (clauses containing variable number 1 were dropped); the second evaluator showed it. All numbers above are from after the correction.
- No machine-checkable proof file (DRAT) was made.

## Repairs
1. Theorem 2, last sentence. Old: "For C use b_(k+i), i = -(i'), in the same way: members a_(-i) b_j c_(j+i), 0 <= i <= M'-1, 1 <= j <= M', with difference group C." New: "For C use the members a_(-i) b_j c_(j+i), 0 <= i <= M'-1, 1 <= j <= M'. Put j' = i+1, k' = M'+1-j: the first corner is a_(1-j'), the second b_(M'+1-k'), the third c_(j'-k'+M')."
2. Optional, section 2, "Generic": add "so small that every three members keep common heights".
3. Optional, finite lemma: Lemma J (four forms) alone suffices for 4 x 5, so Theorems 1 to 3 do not need Lemma K.
