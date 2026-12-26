# REPORT B223: the sign rules derived again from P692 (cold reader)
RULES.md was finished and saved before any other file was opened (sources: P686, P692). No program code of others was read at any time (format header comments of three B220 files only). Setting: ALL pairs joined. The derivations are PROVED by hand there; exact tests in test1.py, sidecheck.py.

## 1. Verdict per rule
| rule (where described) | verdict | mine against theirs |
|---|---|---|
| lambda_i = chi(S)(-1)^i det(S - s_i); three-term relations; mirror freedom | CORRECT | same; the opposite global sign is only a mirror image |
| every six corners split 3 against 3 | CORRECT | same (needs all pairs joined) |
| surface tetrahedra positive | CORRECT | same, 4.8 eta V^2 exceptions |
| level 1: pattern (5) or (1) | CORRECT | same; I get 32 eta V^2, they allow 36 |
| level L >= 2: only the product rule, for each corner beyond | CORRECT | same; (5)/(1) is NOT available there and is not used. Mine: 40 C(L+4,5) eta V^2, theirs 6144*2^L (weaker, safe) |
| rule (iv), parity for g at level L | CORRECT | equals the product rule for g + T when g is not beyond T. For g beyond T it is the OPPOSITE. P702 does not say this; it must read "g not in T and not beyond T". B218 (P3) has it |
| fan: k-2 triangles, border sides +, each inner side negative from exactly one triangle; kinds 5, X, M, B2, B5; w = (k-1-z)/2 | CORRECT | same (my kinds A, C, B) |
| hidden face in the surface => pattern (5) or X; M, B2 => hidden face inner | CORRECT | same |
| mark = degree-3 edge; ear at the OTHER end with hidden face in the surface; five-set all +; never P and Q at one corner; no two equal marks side by side | CORRECT | same |
| shadow picture: every other corner splits {w,p,c} against {q,c-,c+} | CORRECT | same |
| "flip": ac side of fan q, bd of fan p <=> split {a,c,p}/{b,d,q} | CORRECT | same |
| ball: B = {p,q} exactly, product rule with p and with q | CORRECT | same; exactly k-3 tetrahedra (mine); at most V edges pq may have a ball corner off the ring |
| "nobody else beyond T" from the second model with a free corner r | CORRECT | same list of allowed facts for r |
| "nobody else beyond" for fans from the named corners | CORRECT only if ALL ring corners are named | same as B218. New: the same holds for the ball (k >= 5) |
| T + B must contain p or q (P1'); boundedly many edges per statement | CORRECT | same (planar link) |
| p q c c' in the surface used only with a fan triangle on cc' (P2') | CORRECT and needed | holds in all 137 patterns; NOT in the table of one tetrahedron, see 3 |
No rule is WRONG, none is NOT DERIVABLE.

## 2. Own program (my.py, from RULES.md only)
- 12 patterns drawn (seed 223: 0 7 22 29 30 48 85 87 91 100 115 131), the three with most tetrahedra (105, 106, 107; 7 tetrahedra, 10 ring corners), and 61: all 16 IMPOSSIBLE. 61, 106, 107 are the three marked "par" and were run with parity.
- Proof files (drat-trim) and second solver for each learned statement: see cert.txt. Not done for 100, 105 and 61.
- One tetrahedron: all 2,200 types decided, not only 5: 684 impossible, exactly the 684 listed. The 5 drawn (10290, 11506, 15885, 4860, 13288) are among them.
- Weaker patterns (one object left out, with the ring sides belonging to it) of ten small patterns: 44 of 44 POSSIBLE. If ring sides that also lie on another remaining triangle are kept, 10 of 44 stay impossible.
- Control, 14 real shapes with 8 to 11 corners, 56 stars (only 15 of degree >= 5): 6,676 rule instances and 2,008 parity instances broken exactly when a direct computation (outward normals, Cramer) says so; all geometry clauses true; "nobody beyond" forced 1,710 times, never wrong.
- My first version skipped facts with ALL other named corners beyond T; patterns 0, 1, 3, 4 were then POSSIBLE. RULES b covers these facts, so this was my omission. It shows that these facts are really used.

## 3. Points for the other readers
1. **Table of one tetrahedron.** 404 of the 684 listed types contain a ring side cc' with no fan triangle on it in that tetrahedron, and use the plus sign of p q c c'. All 404 become POSSIBLE when that sign is free (label.py). So they do not satisfy P2'. B220's note (relabel the side as "inner, negative inside" when that sign is bad) has to carry this. I did not check that argument.
2. P702 rule (iv) needs the words "g not beyond T".
Not checked: the other 121 patterns, E1 to E6, Lemma L beyond the count of edges per statement, H1, H2', and shapes with missing edges.

## 4. Files (/home/claude/gap1/B223)
RULES.md, RULES-frozen-before-step2.md, NOTES.md, real.py, test1.py, sidecheck.py, my.py, nodetypes.py, alltypes.py, control.py, extra.py, weak2.py, label.py; results pick15.txt, big3.txt, par61.txt, alltypes.txt, control.txt, extra.txt, weak2.txt, label.txt, cert.txt, sidecheck.txt
