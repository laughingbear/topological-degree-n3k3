# B540: reading of draft a-one-sixth (Addendum 50), 2026-12-25
**Verdict: READY AFTER REPAIRS.** No wrong theorem and no gap in the mathematics. The two newly written proofs (Theorem 4 = Theorem 2 of P686; Theorem 13 = R2) are CORRECT. The repairs are to status tags (the draft says "not in Lean" for two results that are in Lean), to the literature line, and small additions to the text. No human has checked any of this; I am a Claude session too.

## Findings (each OLD text occurs exactly once in README.md; checked by program)
### 1. SERIOUS 1. Lean status understated (status box). Bound 12|d| <= 2V^2-7V-M, Theorem 4 and I <= 3M ARE in Lean: a second set of files (helper S9, 16 files, 3,993 lines; `bound_1`/`theorem_1`, `rowT`, `missing_le_three`, `sum_newE_le`), definitions read and files rebuilt by S14; ledger R63, page NEW-WAYS-THEOREM-degree-bounds section 8, S9's report in `S14.tgz`
OLD:
```
The sharper forms of section 3, all of section 4 and section 5.6 are not in Lean. Three textbook facts are quoted (section 7).
```
NEW:
```
Also checked in Lean, in a second set of files: Theorem 4 and the sharper bound 12|d| ≤ 2V² − 7V − M of section 3. The identity of Theorem 3, all of section 4, Theorem 13 and section 5.6 are not in Lean. Three facts are quoted, not checked (items 1 to 3 at the end of section 6).
```

### 2. SERIOUS 1b (tag of Theorem 4)
OLD:
```
**Theorem 4 (ONE READER; EXACT tests).** For V ≥ 6
```
NEW:
```
**Theorem 4 (LEAN; ONE READER of a hand proof, a further reader of the full proof below; EXACT tests).** For V ≥ 6
```

### 3. SERIOUS 1c (tag of the sharper form)
OLD:
```
**Sharper form of Theorem 1 (ONE READER).** For V ≥ 7,
```
NEW:
```
**Sharper form of Theorem 1 (LEAN; ONE READER of the hand proof).** For V ≥ 7,
```

### 4. SERIOUS 1d (Lean table: new row, put before the row of `degree_le`)
OLD:
```
| `degree_le` | (12) | a shape and a map in general position |
```
NEW:
```
| `bound_1`, `rowT`, `missing_le_three`, `sum_newE_le` (second set of files) | 12\|d\| ≤ 2V² − 7V − M; Theorem 4 (multiplied out); "at most three" in Lemma 4; I ≤ 3M | a shape with V ≥ 7 corners (V ≥ 6 for `rowT`) and a map, both in general position |
| `degree_le` | (12) | a shape and a map in general position |
```

### 5. SERIOUS 1e
OLD:
```
It states "at most four" in Lemma 4, not "at most three".
```
NEW:
```
It states "at most four" in Lemma 4; "at most three" for V ≥ 7 is in the second set of files.
```

### 6. SERIOUS 1f
OLD:
```
4. The sharper form 2V² − 7V − M, Theorems 3 to 8, Theorem 13 and Theorem 14.
```
NEW:
```
4. Theorem 3, Theorems 5 to 8, Theorem 13 and Theorem 14.
```

### 7. SERIOUS 1g (files)
OLD:
```
- `rounds\round-14\route-3-final.tgz`: first form of Theorem 1, Theorems 3 and 4, programs.
```
NEW:
```
- `rounds\round-14\route-3-final.tgz`: first form of Theorem 1, Theorems 3 and 4, programs.
- `rounds\new-ways-2026-12-24\second-set\S9.tgz`, `S14.tgz`, `S14-lean-sources.tgz`: the second set of Lean files (sharper form, Theorem 4) and the reader who rebuilt them.
```

### 8. MEDIUM 2. The verdict of the big review is there (P1000 no. 4, P1001: P833 CORRECT, three readers, not in Lean; no. 9: a bounded number of ratios, two readers). So the 'waits' mark can go
OLD:
```
states that there are always only o(n²) of these [waits for P1000].
```
NEW:
```
states that there are always only o(n²) of these (three readers, all Claude; not in Lean; the proof rests on the grid theorem of another addendum and on quoted published theorems).
```

### 9. MEDIUM 2b (status line; what is left to wait for is the coordinator's decision)
OLD:
```
It waits for the verdicts of the review of 2026-12-25 (page P1000).
```
NEW:
```
The review of 2026-12-25 is finished; it found no wrong theorem among the statements that this note uses.
```

### 10. MEDIUM 3. `lemma1` has more hypotheses than 'the definitions' (B185's repair on P687)
OLD:
```
"some balls = all balls" | none beyond the definitions |
```
NEW:
```
"some balls = all balls" | `lemma1`: two independent linear functions u, v with u > 0 on A, v > 0 on B, A and B disjoint, \|v(a)\|·\|u(b)\| ≤ k_0·u(a)·v(b); the others: none beyond the definitions |
```

### 11. MEDIUM 4. Only the two inequalities of Theorem 11 are in Lean, not the sentence 'L(n) = o(n^2) if and only if ...' (P687, table 3a)
OLD:
```
**Theorem 11 (LEAN in this form on every finite closed surface of tetrahedra; ONE READER and a second pass in an audit).**
```
NEW:
```
**Theorem 11 (the two inequalities: LEAN, on every finite closed surface of tetrahedra; the last sentence on paper; ONE READER and a second pass in an audit).**
```

### 12. MEDIUM 5. Literature: Google Scholar and X were not searched either (LIT.md, row a). First of two places
OLD:
```
**Not searched: MathSciNet and zbMATH.** arXiv was searched through these services, not directly.
```
NEW:
```
**Not searched: MathSciNet, zbMATH, Google Scholar and X.** arXiv was searched through these services, not directly.
```

### 13. MEDIUM 5b, second place
OLD:
```
Searched: SciSpace, alphaXiv, the web and G. Kalai's blog. **Not searched: MathSciNet and zbMATH.**
```
NEW:
```
Searched: SciSpace, alphaXiv, the web and G. Kalai's blog. **Not searched: MathSciNet, zbMATH, Google Scholar and X.**
```

### 14. MEDIUM 6. LIT.md: no search for the identities of P686 section 4 either (Theorems 3 and 4)
OLD:
```
- **Theorems 5 to 14.** No literature search has been made for these statements.
```
NEW:
```
- **Theorems 3 to 14.** No literature search has been made for these statements, apart from the statement L(n) = o(n²) above.
```

### 15. SMALL 7. Theorem 13, proof: the number of members per window is never stated, and why there are at most 4K windows
OLD:
```
so Lemma 10 applies with κ = 11 and k_0 = 11/13. Each block lies in at most 4 such windows. So for one Y and side
```
NEW:
```
so Lemma 10 applies with κ = 11 and k_0 = 11/13. By F2 and Lemma 8 the members that belong to this window number at most M_0(11/13, ρ)·λ_2(|Y| + |W|). Each block lies in at most 4 such windows, because log_2 12 < 4. So at most 4K windows are not empty, and for one Y and side
```

### 16. SMALL 7b. m can be negative
OLD:
```
Let 2^m ≤ g < 2^(m+1), m a whole number,
```
NEW:
```
Let 2^m ≤ g < 2^(m+1), m an integer, possibly negative,
```

### 17. SMALL 7c. name the 2K choices
OLD:
```
Altogether L(n) = O(n²/K + n + K + K·n^(2−δ)) for K ≤ n.
```
NEW:
```
There are at most 2K choices of Y and side. Altogether L(n) = O(n²/K + n + K + K·n^(2−δ)) for K ≤ n.
```

### 18. SMALL 8. The way from above needs the rule WITH its allowed exceptions
OLD:
```
once the sign rule of Theorem 7 is shown to be impossible for shapes with almost all edges present.
```
NEW:
```
once it is shown that, for some fixed η > 0, no large shape with at most 12ηV² missing edges can obey the sign rule of Theorem 7 with its at most 36ηV² exceptions.
```

### 19. SMALL 9. Checks table, after this reading
OLD:
```
the full proof printed here has not been read again |
```
NEW:
```
the full proof printed here was derived again by B540, with an own exact program (13,958 maps, V = 6 to 9). S8 (a further reader) derived both statements again, and both are in Lean (rebuilt by S14) |
```

### 20. SMALL 9b
OLD:
```
| Theorem 13 | B152 | read and confirmed; the longer form printed here has not been read again |
```
NEW:
```
| Theorem 13 | B152, B540 | read and confirmed; the longer form printed here derived again by B540, block and window counts tested exactly on 138,356 triples of blocks |
```

### 21. SMALL 10. Reader numbers are not explained for an outside reader
OLD:
```
All readers are Claude sessions that did not write the text they read.
```
NEW:
```
All readers are Claude sessions that did not write the text they read. Codes such as B184 or S8 are only names of these sessions.
```

### Remarks without a replacement text
- Section 12 lists PC paths and page numbers (P686, ...). Rightly marked "to be added before posting"; it must be rewritten before posting, since outside readers cannot open these.
- P1020 and the ledger row R53 also do not show that Theorem 4 is in Lean; the ledger row R62 still says UNREVIEWED for Theorem 8, but B193's report confirms it (CORRECT, derived again). The draft's tag for Theorem 8 is right.
- Finding 9 changes the status line only as far as I can see it. Whether the draft becomes final is for the coordinator.

## What I derived again, line by line
- **Theorem 4** in full: (8); the claim n_1 + 2n_0 <= l_v with the case of a corner with four neighbours; N1(v) <= q_v + l_v + 2i_v - 2; the sum. No gap.
- **Theorem 13** in full: both cases, kappa = 5 and 11, at most 4 windows per block, sum 8n + 4K, use of 2 - delta >= 1, choice of K. Correct; three sentences were too short (findings 15 to 17).
- Lemmas 1 to 4, Theorem 1, Theorem 2 (lower bound), Theorem 3, (T1), (T2), Theorems 5 to 8, Lemma 5 with its table of ten, (9), Lemmas 6 to 10, Theorems 9 to 12, (12), Theorem 14. All constants agree.

## Compared with the sources
P686, P687, P672, P692, P648 (clean proof and Theorem 1 of route B2), P652 (Theorem A), P860 (section 2), P903 (P860 paragraph), paper3-draft-v3.tex, NEW-WAYS-THEOREM-degree-bounds, reports of S9 and B193 (part), LIT.md, P1000, P1001. Hypotheses, constants and ranges of V in the draft agree with the pages; nothing is stronger than its page.

## Own exact tests (whole numbers; programs test.py, blocks.py in this folder)
- 13,958 maps on random shapes with 6 to 9 corners (7,609 with missing edges, 4,015 with degree not 0, largest |d| = 6): (2), (3) through its consequences, Theorem 3, (8), the claim, the bound for N1(v), Theorem 4, Theorem 1 and its sharper form, I <= 4M and 3M, Lemma 5, (9), Theorem 8, Theorem 14 for D = 4 to 8. No failure.
- 138,356 good triples of blocks: Lemma 9, kappa/(kappa + 2) <= 5/7 and <= 11/13, at most 4 windows per block (largest seen: 2), sum <= 8n + 4K. No failure. Case 2 occurred 14,539 times.
- Control runs: with the parity of "even" exchanged, with N1(v) <= q_v + l_v + 2i_v - 3, and with windows [2^m, 5*2^m), the programs fail at once, as they must. The sizes are small; the asymptotic statements themselves cannot be tested so.

## Only read, or not done
- Lean files not opened or built; I rely on P687, on S9's report and on the log of S14.
- Literature entries compared with LIT.md and P689 only; no search of my own. Theorem numbers of Paper 2 and of Bihan's papers not looked up.
- Theorem 6: derived by hand, not tested by program. P672 parts U2, U3 and the reports of B184, B188, B150 not checked.
- Wording: no result is called "new", "first" or "novel"; the lines on Claude and "no human" are there; credit to Bihan, Pak, Nevo-Santos-Wilson, Perles and the others is there.
