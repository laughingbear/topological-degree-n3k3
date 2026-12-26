# B422 on P765 (PC copy, version 2, sha256 b7b3c29f...)
Verdict: Theorem 1, (CR)<=>(NB), Theorem 2 (c <= 12b), (NB)<=>(CALM): CORRECT. No mathematical repair. No gap in the proved chain.
Finite step: own encoding fin.py (uniform rank-5 chirotopes, 3|3 on every 6, three-term GP on every 7). (1) 5/5 UNSAT, (2) 16/16 UNSAT; refutations of all checked by own RUP checker rup.cpp (no drat-trim available).
Without the four extra tetrahedra: (1) SAT in all 5, so they are needed; (2) still UNSAT in 16/16.
Controls: target patterns {a,a'} SAT; 40 real 9-corner parts satisfy the axioms; 60 real (iii) cases satisfy the 7-corner system, each in one ring order (33/27).
Examples (ex.py, exact integers): 11,367 shapes (repeats possible), 116,549 corners, V 6..20; cyclic, sewn, lexicographic extensions, random sub-shapes; 8,489 case (iii) edges. 0 failures. Max c/b 2.25, sum c/beta 3.0.
Added proofs: C2 (leaf count), (CR)=>(NB), structure of D_x. Text notes and items taken as cited: see final answer.
