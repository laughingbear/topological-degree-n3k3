# P574 literature/novelty check: double-wedge identity 2·lk(A,B) = Σ_j I(A, W_j) and the stick-link bound |lk| ≤ mn/4

Date: 2026-12-18. Nobody was contacted. Nothing was posted, pushed or emailed.

## Verdict

1. **Identity, smooth version: KNOWN in substance.** For a closed curve α and any nowhere-zero vector field μ along it, let χ(t,λ) = α(t) + λ·μ(t) be the ruled surface. Montesinos Amilibia & Nuño Ballesteros (arXiv math/9906015, Prop. 2.7) prove that lk(α,β) is one half of the sum, over the points where β crosses χ, of sgn(λ_i) times the local intersection number. Their setting is general (R^n with a 3-plane bundle). In R^3 with the trivial bundle it is exactly this two-curve statement.
   - Taking μ = α′ makes χ the tangent developable. The statement then reads: 2·lk = the signed count of tangent lines of α that meet β, where a forward half-line and a backward half-line get opposite signs. That is the user's smooth analogue.
   - Pohl (1968) used the same ruled-surface/"cross-tangent" mechanism to define and count self-linking. Moskovich (math/0211223, §5) describes Pohl's result as a signed count of cross-tangents.
   - The underlying fact is elementary. The forward-ray surface S⁺ and the backward-ray surface S⁻ are both bounded by α. So lk = I(β,S⁺) = −I(β,S⁻), and adding the two gives 2·lk = I(β, S⁺ − S⁻). A referee will see it as folklore-level.
2. **Identity, polygonal "double wedge" version: NOT FOUND stated anywhere.** For a polygon the forward tangent rays sweep only the vertex sectors, because the rays along an edge stay on that edge's own line. So S⁺ = Σ_j (sector at b_j) and S⁻ = Σ_j (opposite sector), which gives Σ_j W_j. The polygonal identity is therefore the direct discretisation of item 1. Present it as "the polygonal form of a classical ruled-surface formula (Pohl; Montesinos–Nuño)", not as new in principle.
   - **Gap:** I could not read Banchoff 1976 ("Self linking numbers of space polygons", Indiana Univ. Math. J. 25 (1976) 1171–1188). IUMJ blocks automated access and Banchoff's own pages would not load.
   - What I know of Banchoff 1976 comes from citing works only. Panagiotou–Millett–Lambropoulou (0907.3805) and Hebda–Tsau (Ranicki archive) report that it defines polygon self-linking for vertices in general position as writhe + (1/2π)·Σ(signed angles between consecutive vertex-plane binormals), and proves this is an integer (Thm 4).
   - Ghomi–Raffaelli (2412.19266) cite p. 1182 of it for a projection/inflection formula. Banchoff 1976 is the most likely place for a vertex-plane version of the formula, so its text should be checked by hand before claiming the polygonal identity is new.
3. **mn/4 bound (|lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) ≤ Ln/4): NOT FOUND anywhere.** Weaker bounds found:
   - lk < mn/2, with ⌊mn/2⌋ when m and n are both odd (Hsu 2014, Prop. 4.3.1, via spherical-quadrilateral area < 2π per edge pair). This gives s(L) > 2√(2·lk).
   - |lk| ≤ (number of crossings in a projection)/2 ≤ mn/2. This is the folklore Negami-type count. Burkholder–Harrell–Leake 2021 state it in the book-embedding setting and say they believe it can be improved.
   - Hsu states the factor-2 improvement (≈ s(L) ≥ 4√lk) as an aim, not a result.
   - Triangle case lk ≤ n/2 (Hsu Prop. 4.1.1). This agrees with the new bound at L = 3.
   - Lattice/thick polygons: Diao–Ernst–Janse van Rensburg, "Upper bounds on linking numbers of thick links", JKTR 11 (2002), DOI 10.1142/S0218216502001573 (abstract only). It covers a different model and is not a stick bound.
   - No MathOverflow or StackExchange thread found. The refinement |lk| ≤ ¼·#{(edge of A, vertex plane of B) crossing pairs} was also not found.
4. **S^3 / RP^3 item: nothing directly relevant found.**
   - Mikhalkin–Orevkov, "Maximally writhed real algebraic links" (1710.00013): the main proof uses the tangent surface of a real algebraic link. Their Lemma 3.12 computes 2·lk of lines near tangent lines with the link (values d, d−2, a_i). This is the same spirit (tangent lines vs linking) but for algebraic curves in RP^3, with half-integer linking of lines.
   - Viro, "Encomplexing the writhe" (math/0005162): Drobotukhina's local writhe in RP^3. Not related to the identity.
   - No result found on lk(A,B) − lk(A,−B) for spherical polygons.

## Sanity data points from the literature (worth checking against the bound)
- **K_{3,3,1} linear embeddings** (Naimi–Pavelescu, as reported by Flapan–Kozai 1508.01183 §4): a triangle and a quadrilateral can form a (2,4)-torus link, lk = 2. The bound ½·min(1·4, 3·2) = 2, so the bound is **sharp** at (3,4).
- **Huh–No–Oh** (1411.1850, Fig. 4 / §3): explicit vertex coordinates for the link with Conway notation (6), the T(2,6) torus link (lk = ±3), built from two 4-stick components. The bound for (4,4) is 4, so lk = 3 is consistent. The paper also gives explicit 4+4-stick coordinates for (2,2,2) and (1,2,3).
- Hopf link (3+3): the bound is 1.5, so |lk| ≤ 1. Correct.

## Citations a write-up must include
- W. F. Pohl, The self-linking number of a closed space curve, J. Math. Mech. 17 (1967/68) 975–985 (MR222777): the ruled-surface / cross-tangent method.
- A. Montesinos Amilibia & J. J. Nuño Ballesteros, The self-linking number of a closed curve in R^n, arXiv math/9906015 (Prop. 2.7: lk = ½ Σ sgn(λ)·intersection with the ruled surface α + λμ). I did not confirm where it was published.
- T. Banchoff, Self linking numbers of space polygons, Indiana Univ. Math. J. 25 (1976) 1171–1188 (MR431226): the polygonal analogue of Pohl, using vertex planes. It must be checked by hand (see gap).
- G. Călugăreanu (1959/61), J. H. White, Amer. J. Math. 91 (1969), F. B. Fuller, PNAS 68 (1971): standard background for the writhe/twist/self-linking framework.
- B. Hsu, CSUSB REU report 2014 (https://reuatcsusb.github.io/papers/2014/Hsu14.pdf): lk < mn/2, with mn/4 stated as an open aim.
- S. Negami, Trans. AMS 324 (1991): crossing-count stick bounds (the folklore mn/2 route). C. Adams et al., JKTR 6 (1997), and G. T. Jin, JKTR 6 (1997): stick numbers of torus knots and links.
- Optional: Huh–No–Oh (stick realizations of 2-bridge links); Naimi–Pavelescu (K_{3,3,1}); Diao–Ernst–Janse van Rensburg 2002 (lattice/thick analogue); Mikhalkin–Orevkov 2017 (tangent surfaces and linking in RP^3).

## Queries run (web search, standard unless noted)
- linking number of polygons upper bound mn/4 stick number edges
- Banchoff "Self linking numbers of space polygons" Indiana 1976
- Pohl self-linking tangent developable intersection number
- linking number two curves "tangent lines" meeting other curve signed count (extended)
- Banchoff 1976 self-linking polygon osculating plane (extended); Banchoff polygon torsion angles formula
- Røgen index formula self-linking; Aicardi self-linking without inflections
- Pohl 1968 cross-tangent theorem (extended)
- mathoverflow maximum linking number two polygons
- stick number link lower bound linking number (extended)
- "linking number" polygons mn/4 / pq/4 (extended)
- Mikhalkin Orevkov maximally writhed links
- "Self linking numbers of space polygons" abstract (extended)
- alphaXiv discover: (linking number, stick number, polygonal links); (linking number, tangent developable, polygon, self-linking); (self-linking, Pohl, tangent developable, Banchoff; historical); (stick number, linking number, torus links, superbridge index)

## Sources and how much of each was read
Full text read:
- math/9906015 Montesinos–Nuño (the key smooth source)
- math/0211223 Moskovich
- 2412.19266 Ghomi–Raffaelli
- 0907.3805 Panagiotou–Millett–Lambropoulou
- math/0005162 Viro
- 1710.00013 Mikhalkin–Orevkov
- 1508.01183 Flapan–Kozai
- 1411.1850 Huh–No–Oh
- 2608.01277 Kolpakov–Rivin (no linking bound beyond link counts)
- Hsu 2014 PDF (via fetch summary)
- Burkholder–Harrell–Leake 2021 RHIT REU (via fetch summary)

Summary or snippet only:
- Hebda–Tsau (Ranicki archive, Banchoff citations only)
- math/0202236 (Banchoff cited only for a writhe algorithm)
- Aicardi FAA 34 (2000) (abstract)
- Diao–Ernst–Janse van Rensburg JKTR 2002 (abstract)
- Banchoff's Brown/Geometry Center pages (no relevant content)

Not read:
- Banchoff 1976 (IUMJ blocks automated access; the Brown PDF download failed)
- Pohl 1968 (paywalled; content known only via citing works)
- Røgen 2008 (the Ranicki link gave a different paper)
- Calvo's stick-link papers
- Adams et al. 1997; Jin 1997
