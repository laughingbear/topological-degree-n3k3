# REPORT 2, reader B447: grid-theorem.tex (2026-12-25)
**Verdict: the theorem and its proof are correct as a computer-assisted proof. No mathematical error found. One gap in Lemma "faces" (two lines close it), four repairs of wording, one update of section 7.**

| item | verdict |
|---|---|
| Definitions | CORRECT AFTER REPAIR (T1); remark "seen from v" too loose (T2) |
| Theorem 1, abstract | CORRECT |
| Lemma heights | CORRECT |
| Lemma faces | CORRECT AFTER REPAIR (T3) |
| Ramsey lemma; words to grids | CORRECT |
| General position | CORRECT (with T1) |
| (E) (G) (F) (C) | CORRECT (wording T4) |
| Lemma rules, eleven rows | CORRECT, own program |
| Finite lemma | CORRECT, own program, own proof file |
| Corollary | CORRECT (Furstenberg-Katznelson quoted) |
| Section 7 | partly checked, see below (T5) |

## Repairs
**T1, section 1.** Old: "Corners matter only up to positive factors." New: "Corners matter only up to positive factors: two corners on one ray count as the same corner, and one vector is chosen on each ray. Families are indexed; two members with the same corners share an edge."
**T2, after the definition.** Old: "If $v$ is the common value of the differences, then seen from $v$ there is a line meeting..." New: "Let $v$ be the common value of the differences. If no two of the triangles cross, then $v\ne0$. If $v$ is a positive multiple of some $(x,1)$, then seen from the point $x$ there is a line meeting... ; if $v$ is a negative multiple, the same holds from that point in the opposite cyclic order; if the last coordinate of $v$ is $0$, $x$ is a direction."
**T3, Lemma faces.** After "So the faces have common heights $h_x$." insert: "Different corners $x\in T$, $x'\in U$ of the faces give different rays: let $\bar x'=\lambda\bar x$, $\lambda>0$. Two corners of one face are independent, so $x'\notin T$ and $x\notin U$, and $\lambda h_x=y_T(\bar x')<h_{x'}=y_U(\lambda\bar x)<\lambda h_x$, a contradiction. So no two faces share an edge as cones either." (The sentence on independence of the $\bar x$, $x\in T$, must then stand before it.)
**T4, (E).** Old: "This leaves $2135$ independent signs." New: "This leaves $2135$ classes of signs, one unknown for each; no sign is identified with its own negative." In (C), old: "For three triangles with common heights," new: "For three triangles with common heights and any four corners independent,".
**T5, section 7.** Old: "The version with exactly the eleven rules of Table 1 was run by one program." New: "The version with exactly the eleven rules of Table 1 was run by two separately written programs; the second reader's program gave the same number of clauses, and its own proof file was accepted by its own checker."

## Own programs (t2.py, pr.py, rup.cpp, t2c.py, trip.py; table read from the .tex)
- Eleven rows: 56 or 126 unknowns; the row and the reversed row have no solution; without the row there is one; no sign of any row can be left out.
- System: 2135 classes; (G) 2,949,296, (F) 706, (C) 94,480; together 3,044,482 different clauses, as stated. CaDiCaL and Glucose: no solution. Own Glucose proof (3,665 lines, 2,669 of them clauses up to the contradiction) accepted by own checker; the checker refuses it for half of the clauses.
- Solutions exist: with only the first seven windows;  without (C); without (F); without (E); with the windows of one step only (each).
- 1,400 random real triples (exact signs; common heights by floating-point linear programming): 834 with common heights, no rule fires; 566 without, a rule fires on 94.
- The eleven rows are P926's P1, P2, P3, P4, P6, P7, P8, Q0, Q1, Q2, Q3, letter for letter.

## Section 7, sentence by sentence
Checked: finite lemma; eleven small problems; the three "has solutions" controls. The count of "five programs": NOT CHECKED (P926 lists them). Two readers' proof files for 14 rules: NOT CHECKED. **drat-trim sentence: NOT CHECKED, and P926 says the opposite ("no standard proof checker (drat-trim) ... run"); bring the two pages into line.** 3,601-line proof: NOT CHECKED (mine is another one). Controls on real circle-free grids and on Pak's grid: NOT CHECKED. Pak preprint number and date, both DOIs, state of the Lean work: NOT CHECKED. Section 1, grids 6 x 8 and 5 x 9 and "7 x 7 is open": NOT CHECKED.
