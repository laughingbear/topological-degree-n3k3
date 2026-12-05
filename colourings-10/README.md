# Simplicial maps from 3-spheres to the boundary of the 4-simplex: the ten-vertex census, and non-polytopal spheres of every degree

Companion data for the note *Non-polytopal spheres with simplicial maps of every degree, and the ten-vertex census of maps from 3-spheres to the boundary of the 4-simplex* (`paper/colourings10.pdf`, source `paper/colourings10.tex`).

## Results
- **Basak–Gupta–Trivedi, Question 42** (arXiv:2409.00907v2): answered negatively. For every d ≥ 1 there is a non-polytopal triangulated 3-sphere with a non-degenerate simplicial map of degree d to ∂Δ⁴. For every n ≥ 3 and d ≥ 1 there is a non-polytopal n-sphere with a map of degree d.
- **Census.** For every one of the 247,882 ten-vertex triangulated 3-spheres, we determine the set of absolute degrees of all simplicial maps to ∂Δ⁴.
  - The maximum is 6, on exactly one sphere (Lutz `manifold_3_10_248808`).
  - Degree 5 occurs on exactly four spheres.
  - Up to permuting the five colours (the vertices of Δ⁴), the degree-6 map on that sphere is unique, and so is the non-degenerate degree-5 map on Lutz `manifold_3_10_248804` (v2, `code/uniq.py`).
  - On non-polytopal spheres the maximum is 4.
- **Vertex minima, using Q. Wang's preprint** (Zenodo 10.5281/zenodo.23430458, v2.0):
  - For n ≥ 4 and 7 ≤ d ≤ 10, the minimum number of vertices is λ(n,d) = Λ(n,d) = λ*(n,n,d) = n + 8. As Q. Wang pointed out, the lower bound needs no census: the facet count in the proof of part (4) of the corollary rules out degree ≥ 7 on ten vertices directly.
  - λ(n,5) = λ(n,6) = n + 7 for n ≥ 3. This already follows from Wang's paper.
  - 11 ≤ λ(3,7) ≤ Λ(3,7) ≤ 12.

## Re-running
```
# 1. Download Firsching's list (not redistributed here) into data/:
#    https://github.com/mo271/polytope-data  ->  data/firsching_polytopalsimplicialspheres10_4.txt.xz
# 2. Optional, for the Lutz numbers: Lutz's 3_manifolds_10_all.txt.gz from
#    https://www3.math.tu-berlin.de/IfM/Nachrufe/Frank_Lutz/stellar/  ->  data/3_manifolds_10_all.txt.gz
./run_all.sh            # QUICK: about 5 minutes
FULL=1 ./run_all.sh     # the whole census: about 35 CPU-minutes on two cores
```
You need gcc and Python 3 with numpy, scipy, python-sat and pynauty. `logs/` holds the output of a QUICK run of exactly these scripts, made on 1 Dec 2026.

## Files
| Path | What it is |
|---|---|
| `code/census.c` | the census: every colouring that uses all five colours, one per orbit of the colour permutations; prints max \|deg\| (all / non-degenerate) and the set of attained \|deg\| for each sphere |
| `code/common.py` | orientation, degree on all five target facets, facet subdivision, degree moves |
| `code/spheres.py`, `small.py`, `prep.py` | flip enumeration of spheres (5–9 vertices), validation and input for the census |
| `code/post.py` | summary of the census (Table 1 of the note) |
| `code/brute.py` | brute force over all 5^10 colourings on selected spheres |
| `code/uniq.py` | (v2) all 5^10 colourings on K6 and the four degree-5 spheres: the top-degree colourings form one orbit of the colour permutations; log `logs/uniq.log` |
| `code/hulls.py` | match against Firsching's polytopal list (convex hulls of his realizations) |
| `code/q42nd.py`, `polysat.py` | non-polytopal spheres with non-degenerate maps; rank-5 chirotope SAT test |
| `code/family.py` | the family of Theorem 1 (degrees up to 18) |
| `code/verify.py` | every example: links, non-degeneracy, degree on all targets, geometric degree in exact arithmetic |
| `code/ext11.py`, `v12.py` | 11-vertex search and the 12-vertex degree-7 example (sphere #93 of `ext11.txt`) |
| `code/q3.py` | periodic colourings of cyclic polytopes (Ryabichev's Question 3) |
| `code/notecheck.py` | checks behind every number in the note (exact hulls of Firsching's realizations of K5, K6; shellability; family) |
| `code/lutzmap.py`, `mktables.py` | Lutz numbers; appendix tables of the note |
| `data/spheres10.json.gz` | the 247,882 ten-vertex 3-spheres (our labelling; indices "#…" in the note) |
| `data/c10a.txt.gz`, `c10b.txt.gz` | census output, one line per sphere: index, facets, max \|deg\| all, max non-degenerate, attained masks (hex), witness colourings |
| `data/polytopal_indices.json` | the 162,004 indices that are polytopal (by Firsching's list) |
| `data/examples.json` | all examples, with facets and colourings |
| `data/lutz_numbers.json` | Lutz numbers of the named spheres |
| `referee/` | the independent check: report (`REPORT.md`), the claims it reviewed, and its code and logs (`referee_colour10_2026-12-01.zip`); it includes exact biquadratic-final-polynomial certificates for sphere #101272 |

## Versions
- v1 (1 December 2026): first release.
- v2 (5 December 2026): after comments by Qihang Wang. Uniqueness of the maps on K5 and K6 stated precisely and checked (`code/uniq.py`, `logs/uniq.log`); the note now says that Corollary 3(3) follows without the census; acknowledgement added. No result changed.

## AI assistance
This work was done with Claude (Anthropic). The independent check was run in a separate session that wrote its own code. See the disclosure in the note.
