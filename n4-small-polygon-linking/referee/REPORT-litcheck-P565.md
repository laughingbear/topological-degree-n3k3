# Literature check P565: linking number of a quadrilateral and an n-gon (and related stick-link bounds)

Date: 2026-12-18. Search and reading only. No emails sent, nothing posted.

## Claim checked
For disjoint closed polygons in R^3, a quadrilateral Q (4 edges) and an n-gon P: |lk(Q,P)| <= n-1, with equality attained for every n >= 3. (Weaker bound known to us: |lk| <= n, from two triangles spanning Q.)

## Verdicts (short)
| Q | Question | Verdict |
|---|---|---|
| (a) | max \|lk\|(4,n) = n-1, or the bound \|lk\| <= n-1 | **NOT FOUND** |
| (b) | \|lk(triangle, n-gon)\| <= floor(n/2) | **PARTIALLY KNOWN** (informal, unrefereed REU report: Hsu 2014, Prop 4.1.1) |
| (c) | edge-count bound better than Hsu's mn/2, or a proof of mn/4 | **NOT FOUND** (mn/4 is stated only as a goal in Hsu 2014, not as a theorem or formal conjecture) |
| (d) | max lk for small (m,n): (4,4)=3, (5,5)=4, (6,6)=8 | **PARTIALLY KNOWN**: lower bound (4,4) >= 3 follows from published stick-number facts. No upper bound, and no (5,5) or (6,6) values found |

## Details

### (a) Quadrilateral with n-gon
I found no statement of either the bound |lk| <= n-1 or the extremal value n-1 for a 4-gon and an n-gon, in any paper, preprint, REU report or online table.
- Hsu 2014, Section 4.1, after Prop 4.1.1, states explicitly as **an open question** the extension of the triangle result "for arbitrary n-gons; for n >= 4, the n-gon is no longer planar". So in 2014 the 4-gon case was posed as open in this line of work.
- Mater 2002 (CSUSB REU, "Stick Numbers of Links with Two Trivial Components", https://reuatcsusb.github.io/papers/2002/am02.pdf) notes that a 4-stick component spans a tetrahedron. It studies 7- and 8-stick links (triangle + quadrilateral, two quadrilaterals, triangle + pentagon) by crossing patterns. It gives no linking-number bound.
- Ventura 2006 (CSUSB REU, "The Stick Number of T_{r,4r}", https://reuatcsusb.github.io/papers/2004/iv04.pdf) argues case by case, informally, about quadrilateral + pentagon and quadrilateral + hexagon. See the caution below.

**Verdict: NOT FOUND.** Unpublished as far as I can tell, and posed as open in Hsu 2014.

**Caution (consistency check for the caller).** Ventura 2006 (unrefereed) claims s(T_{2,8}) = 10 and argues that a quadrilateral + pentagon cannot realise T_{2,8} (lk = 4). If the project's (4,5) example with |lk| = 4 were isotopic to T(2,8), it would contradict that REU claim. More generally, if the (4,n) extremal links were T(2,2(n-1)) torus links, they would give s(T(2,2k)) <= k+5. That is far below the known constructive bounds of about 4k/3 (Insko–Trapp 2013 / Johnson–Mills–Trapp 2013) and below Ventura's conjectured s(T_{2,2k}) = floor(4k/3 + 14/3) (quoted in Hsu 2014, Section 2). Most likely the extremal links are some other link type with the same linking number, not torus links. It is worth identifying the link type of the extremal examples before any write-up, because a referee will ask.

### (b) Triangle with n-gon
- **Hsu, J., "On Relating Linking Number and Stick Number", CSUSB NSF-REU report, 16 Sep 2014. Prop 4.1.1**: "If L = (T,K) is a two component link where T is a triangle and the linking number lk(L) = n, then 3 + 2n <= s(L) <= 3 + 2n + 1." Here s(L) is in effect the number of sticks in a realisation that has a triangle component. The lower bound says the other component needs at least 2|lk| edges, i.e. |lk(triangle, m-gon)| <= floor(m/2). The proof is informal: n edges must pierce the triangle in the same direction, and n more edges are needed to connect them. The upper bound comes from an explicit construction (Fig. 7, lk = 6). URL: https://reuatcsusb.github.io/papers/2014/Hsu14.pdf (read in full).
- Wasiuk 2011 (CSUSB REU rough draft, "Linking Number of a Linear Embedding with Two Components", https://reuatcsusb.github.io/papers/roughdraft.pdf) has a sketchy triangle lemma of the form sigma <= 2V/3 - 1, with an unclear normalisation. It is not reliable.
- Consistent published data: Adams–Brennan–Greilsheimer–Woo 1997 and Podleśny 2001/03 give s(4^2_1) = 7, realised by a triangle + quadrilateral with lk 2 = floor(4/2).

**Verdict: PARTIALLY KNOWN.** The bound appears with a heuristic proof in an unrefereed REU report. I found no refereed source. The argument is elementary (consecutive edges cross the triangle's plane with alternating sign), so a careful write-up should cite Hsu 2014 and give its own proof.

### (c) General m-gon/n-gon bound
- **Hsu 2014, Prop 4.3.1**: lk < mn/2. If m and n are both odd, lk <= floor(mn/2). The proof: each pair of edges maps under the Gauss map to a spherical quadrilateral of area < 2π. **Cor 4.3.2**: 2·sqrt(2·lk) < s(L). Section 4.3 states the *goal* of improving mn/2 by a factor 1/2 (that is, to mn/4). This would make the lower bound s ~ 4·sqrt(lk) sharp against Jin-type "doubles" of T_{p-1,p}, for which Hsu asserts, in a footnote marked "needs formalising", s = 2 + 2·sqrt(1+4·lk). Section 5 (foliation, Stokes, divergence approaches) gives no proof.
- Jin, G. T., "Polygon indices and superbridge indices of torus knots and links", J. Knot Theory Ramifications 6(2) (1997) 281–289, doi:10.1142/S0218216597000170. Stick numbers of torus links T(p,q) for 2 <= p < q <= 2p, by superbridge index. Not read in full. Its linking-number consequence comes only through Hsu's informal remark.
- Diao, Ernst, Janse van Rensburg, "Upper bounds on linking numbers of thick links", J. Knot Theory Ramifications 11(2) (2002) 199–210, doi:10.1142/S0218216502001573. For **lattice** polygons of lengths n1 <= n2, max lk is of order n1·n2^{1/3} (abstract only, symbols garbled). This is a lattice or ropelength setting, not an edge count in R^3. Not read in full.
- Burkholder–Harrell–Leake 2021 (Rose-Hulman REU, "Studying Linking Number in Book Embeddings", https://rhit.edu/academics/academic-departments/mathematics/mathreu/_assets/pdfs/2021_Studying_Linking_Number_Burkholder_Harrell_Leake.pdf), Thm 13–14: max lk of two cycles in a **book embedding** of K_n lies between floor((n-2)/2) and n²/8, and equals floor((n-2)/2) for monotonic cycles. This is a restricted (book) setting, not general R^3.

**Verdict: NOT FOUND.** No published bound better than mn/2 in general R^3, and no proof of mn/4. The mn/4 target appears only as Hsu's stated aim, not as a named conjecture in a refereed paper.

### (d) Small cases
- Adams, Brennan, Greilsheimer, Woo, "Stick numbers and composition of knots and links", JKTR 6(2) (1997) 149–161, doi:10.1142/S0218216597000121, together with Podleśny ("Minimum stick number for knots and links", CSUSB REU 2001, dated 2003, Theorem 1; https://reuatcsusb.github.io/papers/2001/bp01.pdf): s(6^2_1) = s(6^2_2) = s(6^2_3) = 8. Since 6^2_1 = T(2,6) has |lk| = 3, and a triangle + pentagon gives |lk| <= 2 by (b), an 8-stick T(2,6) must be two quadrilaterals with |lk| = 3. The SFU KnotPlot table (https://www.colab.sfu.ca/KnotPlot/sticknumbers/links/) also says minimal 6-crossing links use 4 + 4 sticks. **So (4,4) >= 3 is implicitly known.** The matching upper bound (4,4) <= 3 was not found. Hsu gives <= 7, and the two-disc argument gives <= 4. Adams et al. 1997 was cited through Hsu and Podleśny; I did not read it in full.
- (5,5) = 4 and (6,6) = 8: no values found. For comparison, the Jin-type construction quoted by Hsu gives lk = 6 with 12 sticks (6 + 6), and Hsu's bound gives (6,6) <= 17 and (5,5) <= 12.
- Stick-number literature on T(2,2k) (linking number k): Insko & Trapp, "Supercoiled tangles and stick numbers of 2-bridge links", arXiv:1308.0709 (2013), read in full: Lemma 1 and Thm 1 give s(L) <= (2/3)c + 2n + 3 for 2-bridge links, so roughly s(T(2,2k)) <= 4k/3 + O(1). Johnson, Mills, Trapp, "Stick and Ramsey numbers of torus links", JKTR 22(7) (2013) 1350027, doi:10.1142/S0218216513500272 (abstract only): a polygonal cable construction and bounds for T(2,q). Huh, No, Oh, PAMS 139 (2011) 4143–4152, doi:10.1090/S0002-9939-2011-10832-3: s <= c + 2 for 2-bridge links. None of these is phrased as a max-lk-per-edge-count result.

**Verdict: PARTIALLY KNOWN.** (4,4) >= 3 is a consequence of published stick-number results. Everything else was not found.

## Queries run (web, plus alphaXiv)
1. maximum linking number polygons m edges n edges stick link bound
2. Hsu linking number polygonal links mn/2 REU
3. linking number of a triangle and an n-gon in space bound floor(n/2)
4. "linking number" "stick number" two-component link upper bound number of edges arXiv
5. "linking number" quadrilateral polygon "n-1" spatial polygons maximum
6. linking number linear embedding two cycles number of vertices maximum arXiv geometric
7. Jin polygon indices superbridge torus links stick number T(p,p) linking number
8. stick number of links Hopf link 6 sticks (2,2k) torus link stick number Adams Huh Oh
9. "stick link" linking number maximum "m-gon" "n-gon" Gauss map area bound
10. Pach Pollack Welzl weaving patterns lines segments linking
11. torus link T(2,2k) stick number linking number k polygon edges lower bound
12. stick number 6^2_1 link T(2,6) sticks table two-component links
13. mathoverflow maximum linking number two polygons n edges each
14. "linking number" polygonal curves "number of segments" upper bound Diao Ernst Janse van Rensburg thick links
15. "stick number" link "linking number" lower bound sqrt sticks theorem
16. "Stick and Ramsey numbers of torus links" linking
17. Johnson Mills Trapp "Stick and Ramsey numbers of torus links" JKTR 2013
18. Adams Brennan Greilsheimer Woo "Stick numbers and composition of knots and links"
19. "skew quadrilateral" linked polygon "linking number"
20. Podleśny "Minimum stick number for knots and links" CSUSB REU
21. linking number bounded by product of number of edges ... mn/4 conjecture stick links
22. alphaXiv discover_papers: upper bound on linking number of two polygons by edge counts / stick links with few sticks

## Read in full
Hsu 2014, Insko–Trapp arXiv:1308.0709. Read via fetch summaries: Podleśny 2001/03, Mater 2002, Ventura 2006, Wasiuk 2011, Burkholder–Harrell–Leake 2021.

## Not opened in full (paywalled or abstract only)
- Adams et al. 1997, JKTR 6(2) 149–161 (cited through Hsu and Podleśny)
- Jin 1997, JKTR 6(2) 281–289
- Johnson–Mills–Trapp 2013, JKTR 22(7) 1350027
- Diao–Ernst–Janse van Rensburg 2002, JKTR 11(2) 199–210
- Huh–No–Oh 2011, PAMS (ar5iv abstract page only)
- Pach–Pollack–Welzl, "Weaving patterns of lines and line segments in space" (Algorithmica 1993). Not opened; from the titles and abstracts it is about weaving and cycles of segments, not linking-number-versus-edge bounds.
- Negami 1991 (Trans. AMS) and Calvo's polygonal-knot-space papers. Not opened; they are about stick number versus crossing number and knot spaces, and no linking-number bound was indicated.
- Kolpakov–Rivin, arXiv:2608.01277 (2026). Abstract only; it does not mention linking number.

## Caveats
Bibliographic data for the JKTR and PAMS papers were confirmed through Crossref records. REU reports are unrefereed. A refereed JKTR-type source for the triangle bound may exist that I missed. Preprints from the last few weeks may not be covered.
