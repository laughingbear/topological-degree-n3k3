# Simplicial maps from 3-spheres to the boundary of the 4-simplex: the ten-vertex census, and non-polytopal spheres of every degree

Companion data for the note *Non-polytopal spheres with simplicial maps of every degree, and the ten-vertex census of maps from 3-spheres to the boundary of the 4-simplex* by Laughing Bear and Qihang Wang (`paper/colourings10.pdf`, source `paper/colourings10.tex`).

## Results
- **Basak–Gupta–Trivedi, Question 42** (arXiv:2409.00907v2): answered negatively. For every n ≥ 3 and d ≥ 1 there is a non-polytopal triangulated n-sphere with a non-degenerate simplicial map of degree d to ∂Δⁿ⁺¹ (v3: the case n ≥ 4 by the suspension construction of Q. Wang, checked by `code/v3check.py`).
- **Census.** For every one of the 247,882 ten-vertex triangulated 3-spheres, we determine the set of absolute degrees of all simplicial maps to ∂Δ⁴.
  - The maximum is 6, on exactly one sphere (Lutz `manifold_3_10_248808`).
  - Degree 5 occurs on exactly four spheres.
  - Up to permuting the five colours (the vertices of Δ⁴), the degree-6 map on that sphere is unique, and so is the non-degenerate degree-5 map on Lutz `manifold_3_10_248804` (v2, `code/uniq.py`; v3: a two-line proof via the non-edge graphs, Proposition 8, checked by `code/v3check.py`).
  - On non-polytopal spheres the maximum is 4.
- **Vertex minima, using Q. Wang's preprint** (Zenodo 10.5281/zenodo.23430458, v2.0):
  - For n ≥ 4 and 7 ≤ d ≤ 10, the minimum number of vertices is λ(n,d) = Λ(n,d) = λ*(n,n,d) = n + 8. As Q. Wang pointed out, the lower bound needs no census: the facet count in the proof of part (4) of the corollary rules out degree ≥ 7 on ten vertices directly.
  - λ(n,5) = λ(n,6) = n + 7 for n ≥ 3. This already follows from Wang's paper.
  - 11 ≤ λ(3,7) ≤ Λ(3,7) ≤ 12. The upper bound 12 is implicit in Wang's paper (his Theorem 1.1 with m = d = 5, then his Lemma 4.3), as he pointed out; the 12-vertex example is K5 with its two minority facets subdivided (v4, checked by `code/v3check.py`). Whether λ(3,7) = 11 is open.

## Re-running
```
# 1. Download Firsching's list (not redistributed here) into data/:
#    https://github.com/mo271/polytope-data  ->  data/firsching_polytopalsimplicialspheres10_4.txt.xz
# 2. Optional, for the Lutz numbers: Lutz's 3_manifolds_10_all.txt.gz from
#    https://www3.math.tu-berlin.de/IfM/Nachrufe/Frank_Lutz/stellar/  ->  data/3_manifolds_10_all.txt.gz
./run_all.sh            # QUICK: about 5 minutes
FULL=1 ./run_all.sh     # the whole census: about 35 CPU-minutes on two cores
```
You need gcc and Python 3 with numpy, scipy, python-sat and pynauty. `logs/` holds the output of a QUICK run made on 1 Dec 2026 (`run_all_quick.log` is its transcript), except for logs of checks added or re-run later: `uniq.log` (v2), `v3check.log` (v3, re-run in v4 and v5), `ndsplit.log` (v4, re-run in v5), and `post.log` and `verify.log` (re-generated in v6 with the "facet-injective" labels; no number changed).

## Files
| Path | What it is |
|---|---|
| `code/census.c` | the census: every colouring that uses all five colours, one per orbit of the colour permutations; prints max \|deg\| (all / facet-injective, `bestND`) and the set of attained \|deg\| for each sphere |
| `code/common.py` | orientation, degree on all five target facets, facet subdivision, degree moves |
| `code/spheres.py`, `small.py`, `prep.py` | flip enumeration of spheres (5–9 vertices), validation and input for the census |
| `code/post.py` | summary of the census (Table 1 of the note) |
| `code/brute.py` | brute force over all 5^10 colourings on selected spheres |
| `code/v3check.py` | (v3, extended in v4) suspension construction of Theorem 1(2) checked for S1, S2, S3 and every k ≤ 30 (link/Euler consistency checks, injectivity, signed degree +k on all six targets); K7 = K5 with its two minority facets subdivided (explicit relabelling); non-edge graphs and all proper 5-colourings of K5, K6; log `logs/v3check.log` |
| `code/ndsplit.py` | (v4) for every ten-vertex sphere, all proper 5-colourings and whether they are onto: splits the first column of the non-degenerate rows of Table 1 (exits with an error on any mismatch) (no non-degenerate map: 247,129; non-degenerate maps all of degree 0: 222); log `logs/ndsplit.log` |
| `code/uniq.py` | (v2) all 5^10 colourings on K6 and the four degree-5 spheres: the top-degree colourings form one orbit of the colour permutations; log `logs/uniq.log` |
| `code/hulls.py` | match against Firsching's polytopal list (convex hulls of his realizations) |
| `code/q42nd.py`, `polysat.py` | non-polytopal spheres with non-degenerate maps; rank-5 chirotope SAT test |
| `code/family.py` | the family of Theorem 1 (degrees up to 18) |
| `code/verify.py` | every example: links, injectivity on every facet (facet-injective), degree on all targets, geometric degree in exact arithmetic; exits with an error if a link check fails or the degrees disagree |
| `code/ext11.py`, `v12.py` | 11-vertex search and the 12-vertex degree-7 example (sphere #93 of `ext11.txt`); `v12.py` exits with an error if it does not find that example |
| `code/q3.py` | periodic colourings of cyclic polytopes (Ryabichev's Question 3) |
| `code/notecheck.py` | checks behind every number in the note (exact hulls of Firsching's realizations of K5, K6; shellability; family) |
| `code/lutzmap.py`, `mktables.py` | Lutz numbers; appendix tables of the note |
| `data/spheres10.json.gz` | the 247,882 ten-vertex 3-spheres (our labelling; indices "#…" in the note) |
| `data/c10a.txt.gz`, `c10b.txt.gz` | census output, one line per sphere: index, facets, max \|deg\| all, `bestND` = max \|deg\| over facet-injective colourings (0 also when there are none, so 0 alone does not distinguish the columns "none" and "0" of Table 1; `code/ndsplit.py` does), attained masks (hex), witness colourings |
| `data/polytopal_indices.json` | the 162,004 indices that are polytopal (by Firsching's list) |
| `data/examples.json` | all examples, with facets and colourings |
| `data/lutz_numbers.json` | Lutz numbers of the named spheres |
| `referee/` | the independent check: report (`REPORT.md`), the claims it reviewed, and its code and logs (`referee_colour10_2026-12-01.zip`); it includes exact biquadratic-final-polynomial certificates for sphere #101272 |

## Versions
- v1 (1 December 2026): first release.
- v2 (5 December 2026): after comments by Qihang Wang. Uniqueness of the maps on K5 and K6 stated precisely and checked (`code/uniq.py`, `logs/uniq.log`); the note now says that Corollary 3(3) follows without the census; acknowledgement added. No result changed.
- v3 (6 December 2026): Qihang Wang joins as second author. Theorem 1(2) now gives NON-degenerate maps in every dimension n ≥ 3 (his suspension construction); Proposition 8 gives a short proof of the uniqueness of the extremal colourings (his non-edge-graph argument); the open question of v1–v2 is removed; `code/v3check.py` verifies both.
- v4 (7 December 2026): after comments by Qihang Wang on v3. Table 1 separates spheres with no non-degenerate map (247,129) from those whose non-degenerate maps all have degree 0 (222) (`code/ndsplit.py`; the census column `bestND` is a maximum over facet-injective colourings and alone does not separate the two); Section 2.2 corrected at degree 0 (facet subdivisions keep injectivity; surjectivity follows only when the degree is nonzero); K7 derived from K5, and the bound 12 credited as implicit in Wang's paper; signed-degree check in `code/v3check.py`; scope of the checks and of the independent review stated precisely; smaller wording and citation fixes; Wang's AI disclosure added. No result changed.
- v5 (8 December 2026): after comments by Qihang Wang on v4. Section 2.2 no longer calls facets "minority" at degree 0 (they are the new facets whose sign is opposite to that of the original facet), and the identity-map example names the relative interior of the target facet; `run_all.sh` now stops with an error if any check fails (pipefail, `cmp` failures, each background census process checked), and `code/ndsplit.py` exits with an error on any mismatch; the meaning of `bestND` is documented here and in `code/post.py`; contributions and disclosure wording refined. No result changed.
- v6 (9 December 2026): after comments by Qihang Wang on v5. `code/verify.py` exits with an error if a link check fails or the degrees disagree, and `code/v12.py` if it does not find the 12-vertex example; outputs of `post.py` and `verify.py` that test only injectivity on every facet are labelled "facet-injective"; the FULL branch of `run_all.sh` uses `gzip -cd` instead of `zcat` (portable to macOS); Section 6 explains why colourings using all five colours suffice; the provenance of the logs is stated. No result changed.

## Surjectivity
Nonzero degree guarantees surjectivity. At degree zero, surjectivity must be checked separately.

## AI assistance
The first author's work was done with Claude (Anthropic): the AI system proposed the computations, wrote the code, ran it and drafted the text, including the write-up of the second author's arguments. `code/v3check.py` and `code/ndsplit.py` verify the finite cases described in Section 6 of the note. The second author used OpenAI's GPT-6.2 Astra to help develop and check mathematical arguments. The independent check of the census was run in a separate session that wrote its own code. The authors take responsibility for the content; see the disclosure in the note.
