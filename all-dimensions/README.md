# Every number of variables, n = 5 included: Bihan's factor 1/2 lowered

> **Who did this and who checked it.** The statements, proofs, programs and text are the work of Claude (Anthropic), working with Laughing Bear. Two readers, also Claude, derived the three theorems again from a longer version, each alone and with programs of their own; one of them also read the note. **No human has checked any of it**, it is not peer-reviewed, and **nothing in this folder is checked in Lean.**

**Note:** [all-dims-note.pdf](all-dims-note.pdf) (seven pages; source [all-dims-note.tex](all-dims-note.tex)). Longer proofs with four additions: [PROOFS.md](PROOFS.md).

## In plain words

Take n polynomial equations in n unknowns that all use the same N monomials. How large can the topological degree on the positive orthant be? F. Bihan asked this and proved that it is less than half the largest number of facets of an n-dimensional shape with N corners. Here the factor one half is lowered in every number of variables n ≥ 3, and for n = 5 the answer is put between two explicit bounds.

## Results

d = degree, K = triangulated (n−1)-sphere with V corners and f facets, r = ⌊n/2⌋.

| | statement | how checked |
|---|---|---|
| **Theorem 1** | For every n ≥ 3, every triangulated sphere and every vertex map: \|d\| < κ_n·f, with κ_3 = κ_4 = 3/8 and κ_n = 3/8 − 1/(8(2r − 1)) for n ≥ 5 (Bihan: 1/2). For n = 5 this is 1/3, for n = 6 and 7 it is 7/20 | TWO READERS (B470, B471); the strict sign for n ≥ 4 by B471 |
| **Theorem 2** | n = 5, convex shapes: 16\|d\| ≤ 5V² − 40V + 76 | TWO READERS |
| **Theorem 3** | n = 5: for every V = 7s + 3 there is a convex shape and a map with \|d\| = 7s² − 4s | TWO READERS |
| So for n = 5 | every limit point of (largest degree)/N² lies between **1/7 and 5/16** (Bihan's bound: 1/2). Cyclic shapes with the alternating map give only 1/8 | TWO READERS |
| **Proposition 4** | Cyclic shapes: degree binom((V−1)/2, r) for even n and odd V, binom((V−2)/2, r) for odd n and even V. So for fixed n the largest degree has order exactly N^r | ONE READER (B471); exact for n = 2 to 8 |
| N ≤ 10, and N = 11 | exact maxima for N ≤ 10 (from known results); for n = k = 5 the maximum lies between 10 and 15 | ONE READER (B471); the example of degree 10 also by [code/n11check.py](code/n11check.py) |
| 5-space | convex 5-dimensional shapes with more than V²/16 triangular faces, no two with a common edge ([PROOFS.md](PROOFS.md), addition III) | TWO READERS |

For n = 3 Theorem 1 is the sharp bound of Paper 1, for n = 4 the bound 3/16 of Paper 1. For n = 4 there is a better bound by now, 1/6 ([Addendum 50](../n4-one-sixth-all-shapes/README.md)); the proof of Theorem 2 uses the same idea.

The last row matters for n = 4: the statement on which the constant 1/8 depends there (Addendum 50, section 5) is **false one dimension higher**. So a proof of it must use something that is special to 4-space.

## Credit

- **F. Bihan** (*Topological degree of sparse polynomial maps*, arXiv:2610.29808; *Descartes' rule of signs for the topological degree*, arXiv:2611.34336): the question, the passage from equations to maps on polytopes, the bound with the factor 1/2, the exchange of n and k.
- **A. Hattori and M. Masuda**, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68 ([arXiv:math/0106229](https://arxiv.org/abs/math/0106229)), Lemma 3.1 with equation (3.1), and Corollary 3.2: the signed counts of facets by the number of positive coordinates, that they do not depend on the direction, their symmetry, and the relations with the degrees of links. **All counting in Theorems 1 and 2 starts from these relations, and they are not ours.** What is added here is an inequality for winding numbers, the way the two are combined, and the constants.
- Known facts used: the Dehn-Sommerville relations, the upper bound theorem, Gale's evenness rule.

## Literature

Searched in December 2026: arXiv, OpenAlex, Hexagon, Zenodo, zbMATH Open, the web. We found no earlier source for a bound better than Bihan's for n ≥ 5 or for the family of Theorem 3. **MathSciNet and Google Scholar were not searched**, and the literature on Todd genera in toric topology only briefly. C. W. Lee, *Winding numbers and the generalized lower-bound conjecture* (1991), was not read. "Not found" does not mean that something was not known.

## What is not claimed

- Not that κ_n, 1/7 or 5/16 is best possible. For n = 5 the factor κ_5 = 1/3 is not best possible (Theorem 2).
- No step towards the constant 1/8 for n = 4.
- Numbers from our searches for larger degrees with 12 and more monomials are left out: no reader has checked them.

## Files

- `code/exact.py` with `code/family17.py` (Theorem 3, exact degrees), `code/latin5.py` and `code/t7_check.py` (triangles in 5-space), `code/n11check.py` with `code/small_exact_11.json` (the example with 11 monomials, by Bihan's facet formula). Run them inside `code/`. `exact.py` needs numpy and scipy.
- `readers/B470/`, `readers/B471/`: the reports of the two readers as they left them, with their own programs and outputs. They speak about earlier versions; what they ask for is repaired in the texts here. The programs contain the paths of the sessions they ran in.
- `SHA256SUMS`.
