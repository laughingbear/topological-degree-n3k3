# B194: cold review of the Lean files of P687 (round 14) and of S9 / S14 (NEW-WAYS)

## 1. Summary
I set up Lean 4.37.1 myself (release zip from GitHub, no elan) and the Mathlib cache at the manifest commit (58f6e1ab, v4.37.1). Then I rebuilt from source, in clean copies: (a) the whole round-14 project (24 LeanShapes files including the six files of the second task, and the 9 TwoPolygons files); (b) the S9 project (16 new files) together with S14's 6 files and DegreeBounds. Every module compiled with 0 errors and 0 `sorry`. `#print axioms` gives only `propext, Classical.choice, Quot.sound` for every final theorem: `cstar_bounds`, `cstar_le_sixth`, `twelve_degree_le`, `maxDeg_le_sixth`, `cstar_eq_of_twoC`, `le_cstar`, `maxDeg_ge`, `shapeDegree_indep`, `theorem_1`, `corollary_2`, `corollary_3`, `bound_E6`, `bound_R6`, `rowFc`, `no_two_middles`, `missing_le_three` and the S14 test theorems. No source file contains `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `skipKernelTC` or `run_elab`. `leanchecker` replayed all 33 round-14 modules and all 23 new S9/S14 modules (exit 0). As a control, it rejects a planted false theorem that `#print axioms` reports as axiom-free.

I read every definition that the final statements use. **Bottom line:** the Lean statements say what P686, P687 and the NEW-WAYS pages claim. The conditions are general position of the corners in the strong sense (no 5 corners on one hyperplane), a per-tetrahedron regularity condition on the map (`General`), and the degree defined as a signed count. Lean's c* is the upper limit of (largest degree)/V² taken over general-position shapes only. Matching this to the c* of the project, and to the topological degree, rests on the two textbook facts that the pages quote (3c.1, 3c.2), which are not in Lean. Two small wording points: the addendum overstates "a Lean proof of Lemma 8" (only the case M = 0 is in Lean), and P686's "|N_v| = m_v − 3 + i_v" is stated in Lean only as ≤. Practical warning: in this container `lake build` of the S9 tree is killed by the memory limit (as S9 warned). I finished that build with `lean` directly.

## 2. Verdict table
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| T1a: round-14 project (incl. the 6 second-task files) builds from source | P687 status, D | REPRODUCED | recomputed (full build) | `lake build LeanShapes TwoPolygons`: exit 0, 34 jobs, 9 min 25 s, 0 errors, 0 sorry |
| T1b: only the three standard axioms; no sorry / native_decide | P687 §6, §D | REPRODUCED | recomputed | 31 + 8 own `#print axioms`; source grep clean; leanchecker 33/33 exit 0; negative control caught |
| T1c-1: `twelve_degree_le` = "every simplicial 4-polytope, V ≥ 6, general position, every general map: 12abs(d) ≤ 2V² − 7V" | P686 Thm 1, P687 §A | CORRECT (statement match), with the conditions of §3.1 | derived (read every definition; checked types and coercions in printed form) | Hypotheses exactly: `Config` (general position + half-space), `verts = X`, `6 ≤ card`, `General X C z`; conclusion in ℤ |
| T1c-2: `cstar_bounds` = "1/8 ≤ c* ≤ 1/6", c* an upper limit | P687 §A | CORRECT for Lean's c* | derived | `cstar` = Mathlib `limsup` of maxDeg n / n²; it is a genuine limsup because 0 ≤ ratio ≤ 1/2 (both side conditions are proved); c* runs over general-position shapes only |
| T1c-3: `cstar_eq_of_twoC` = "(2C) ⇒ c* = 1/8" | P687 §3b | CORRECT | derived | `TwoC` = P672's (2C) (some neighbourhoods ⇔ some balls by monotonicity of λ2); the limit also exists (liminf ≥ 1/8 by `maxDeg_ge`), but Lean does not state this |
| T1c-4: lower bound: maxDeg n ≥ binom(floor((n−1)/2), 2) on cyclic shapes | P687 §5.4 | REPRODUCED (exact) | recomputed with own program | own exact degree for n = 5..12 equals binom exactly (Lean only proves ≥), at 4 points z |
| T1c-5: hole count abs(N_v) = m_v − 3 + i_v | P686 step 3 | READ ONLY (Lean has only ≤) | read; derived the equality by Euler on paper | Lean's `hole_count` gives ≤, which is all that the sum needs |
| T1c-6: "Lean's proof gives 3 for missing edges, only 4 stated" | P686 §4, P687 B.8 | CORRECT WITH REPAIR (pointer) | read + derived | round 14 states 4 (`missing_le_four`); 3 is in Lean as S9's `missing_le_three` (V ≥ 7), and P686's sharper form 12abs(d) ≤ E + 3V(V−1)/2 − 5V is exactly S9's bound (1) |
| T2a: S9 + S14 files build from source, standard axioms | ledger R63, S9/S14 reports | REPRODUCED | recomputed | 45 modules by lake, then lake was OOM-killed; the last 11 with `lean`; 0 errors / 0 sorry; leanchecker 23/23 exit 0; axiom list equal to S9's line by line |
| T2b: `theorem_1` / `SixBoundsFor` = Theorem 1 (1)–(6) | NEW-WAYS Thm 1 | CORRECT (statement match) | derived | term by term equal, all in ℤ; Lean has V ≥ 5 (page V ≥ 7 plus 7.3) |
| T2c: `corollary_2`, `corollary_3` = (7)–(9), Cor. 3 without min(p,q) | NEW-WAYS Cor. 2, 3 | CORRECT | derived | equal; δ any real (page δ ≥ 0), so Lean is stronger |
| T2d: `bound_E6` = (12) for M = 0 | addendum Thm 3 | CORRECT; Lean stronger (V ≥ 5 instead of V ≥ 7) | derived | 192abs(d) ≤ 32V² − 112V − 10E4 − 5E6 with `missing X = 0` |
| T2e: `bound_R6` = (R6), (R46) | addendum | CORRECT | derived | (R6) literally; second part = 24·(R46); both follow from (12) (checked by hand) |
| T2f: `rowFc` = (Fc) with I = J = 0 | addendum 10.1 | CORRECT | derived (factor check) | ×96, F = E − V, negF = 24q gives 6·negF = 144q |
| T2g: "(12), (R6), (R46) are checked in Lean by a Lean proof of Lemma 8" | addendum status | CORRECT WITH REPAIR (wording) | read | Lean has Lemma 8 only for M = 0 (`no_two_middles`); (ii), i_vu ≠ 0, Lemmas 5, 6 (general), 9, (10), (11) are not in Lean |
| T2h: S14 test shapes A, B, D (numbers, facets, degree) | S14 report §4 | REPRODUCED | recomputed with own program | facets equal; (V,M,E3,E4,Odd,d) = (7,1,6,10,10,2), (7,0,7,7,14,3), (8,0,9,7,16,−3); E6(D) = 5; bounds with 2abs(d) fail as S14 says |
| T2i: S9 build instructions (`lake build` works) | S9 §6 | NOT REPRODUCED here | recomputed | lake itself was OOM-killed twice at about 14 GB (cgroup); S9 already warned; `lean` directly works |

## 3. Details

### 3.1 Task 1: what the Lean definitions say (round 14)
Here V5 = columns of 5 real numbers, V4 = columns of 4.
- `Config X`: X is a finite set of vectors in 5-space; every subset of at most 5 of them is linearly independent; some linear function is positive on all of them. For vectors (1, p) this means no 5 corners on a hyperplane, no 4 on a plane, no 3 on a line. This is **stronger than "simplicial"**. Positive multiples of (1, p) are allowed, which changes no facet, sign or degree.
- `IsFacet X t`: t ⊆ X with 4 elements, and a linear y that is 0 on t and > 0 on every other vector of X. This is a tetrahedron of the boundary, with all other corners strictly on one side. `surf` is the list of all these; `verts` is the set of vectors in some facet. `verts = X` says every vector is a corner.
- `orient`: the sign of det(a, b, c, d, w) with w = sum of X, a direction into the shape. Lean proves it is an orientation (`flip`: opposite on the two tetrahedra at a triangle).
- `Covers a b c d z`: z lies in the open cone. `cov` = sign det(a, b, c, d) if covered, else 0. `D`, `D5` are row determinants.
- `Q` = orientation sign × cov. `Qset` takes any order of the corners; `Qset_eq` proves the order does not matter. `degree` = sum over the facets. `shapeDegree` = this for `surf X`, `orient X`. This is the signed count of preimages of the ray of z.
- `General X C z`: for every facet {a, b, c, d}, `Reg`: det(Ca, Cb, Cc, Cd) ≠ 0, and the four determinants with z in one row are ≠ 0 (z is on no span of three images). The page asks for more ("any four images independent"), so Lean's hypothesis is weaker and the theorem stronger. z = 0 is excluded.
- `degSizes n` = {abs(d) : X with exactly n vectors, `Config`, `verts = X`, `General X C z`}. `maxDeg n` = sSup in ℕ, which is a true maximum: the set is bounded by n²/2 (proved) and nonempty for n ≥ 5 (cyclic shapes).
- `cstar` = `Filter.limsup (maxDeg n / n²) atTop` in ℝ. In Mathlib this is the infimum of the eventual upper bounds. It has no junk value here: the ratio lies in [0, 1/2] (`ratio_le`), and the proofs supply `IsCoboundedUnder` (via 0 ≤) and `isBoundedUnder`. So it is the usual upper limit (B185's repair (1)).
- `TwoC`: there are neighbourhoods O1 of e1 and O2 of e2 with λ2(O1, O2, n) = o(n²). λ2 is the largest family of faces of type {a, a', b} (a, a' in A ⊆ O1, b in B ⊆ O2) that share no pair, over configurations A ∪ B with at most n vectors. This is P672's definition. "Some neighbourhoods" ⇔ "some balls": every neighbourhood contains a ball, and λ2 grows with the sets (`lam2_mono_sets`).

**Final statements (printed with all coercions, build/print-r14.txt):**
- `twelve_degree_le`: Config X, 5 ≤ |X|, 6 ≤ |X|, verts = X, General X C z ⟹ 12·abs(shapeDegree) ≤ 2|X|² − 7|X| (in ℤ).
- `maxDeg_le_sixth`: n ≥ 6 ⟹ 12·maxDeg n ≤ 2n² − 7n.
- `cstar_le_sixth`: cstar ≤ 1/6. `le_cstar`: 1/8 ≤ cstar. `cstar_bounds`: both.
- `maxDeg_ge`: n ≥ 5 ⟹ binom((n−1)/2, 2) ≤ maxDeg n (natural-number division, which is the floor).
- `cstar_eq_of_twoC`: TwoC → cstar = 1/8.
- `shapeDegree_indep`: General at z and at z' ⟹ the same value.

**Where the Lean statement differs from the pages:**
1. *Extra condition:* general position of the corners in the strong sense above. The pages say "corners in general position", so this matches. But Lean's c* is defined over these shapes only. That it equals the c* over all simplicial 4-polytopes is fact 3c.2 (small movement of corners and of the map), which is quoted, not in Lean.
2. *Extra condition:* maps must be `General`. Maps that miss 0 but send some tetrahedron to dependent vectors are not in `maxDeg`. They are covered by the quoted perturbation fact (the page's "General position" paragraph).
3. *Definition of degree:* a signed count at a general z. That this equals the topological degree is quoted (3c.1). Lean proves it does not depend on z.
4. *Weaker intermediate:* `hole_count` gives abs(N_v) ≤ m_v + i_v − 3, not equality. The equality on P686 follows by Euler's relation for X and X − v (I derived it on paper), but it is not needed.
5. *Constant 4 vs 3:* round-14 Lean states `missing_le_four`; the "3 for V ≥ 7" is S9's `missing_le_three`. I checked by hand that P686 §4's sharper form, 12abs(d) ≤ E + 3V(V−1)/2 − 5V, is the same as 2V² − 7V − M (use E = V(V−1)/2 − M). That is S9's bound (1), so the sharper form is in Lean too (V ≥ 7, and V ≥ 5 through `theorem_1`).
6. *V = 5:* excluded from `twelve_degree_le`. It holds anyway: S9's `simplex_degree` gives abs(d) ≤ 1 ≤ 15/12.
7. *(2C) ⇒ c* = 1/8:* Lean says limsup = 1/8. That the limit exists follows from the liminf bound inside the proof of `le_cstar`, but it is not stated as a theorem.
8. Not in Lean, as the pages say: Bihan's passage from systems of equations to vertex maps, and (2C) itself.
9. The second-task files use the same definitions. Sixth.lean defines only helper objects (`PX`, `mapOf`, `Tot`, `refl4`), and I found no redefinition of `General`, `shapeDegree`, `cstar` or `limsup` in any file.

**What I derived again:** that the definitions express the intended notions (above); that the limsup is genuine; that "some neighbourhoods" ⇔ "some balls"; the Euler equality for abs(N_v); the identity in point 5. **Recomputed:** the full build, axioms, replay, negative control, and my own exact program (`mine/degcheck.py`, integer determinants, written from the definitions above): cyclic shapes n = 5..12 with Lean's map `altMap` and z = (1, n, n², n³) give degree exactly 1, 1, 3, 3, 6, 6, 10, 10 = binom(floor((n−1)/2), 2), the same at 3 random z. 200 random shapes, V = 6..10, about 72,000 hill-climbed maps: no violation of the six bounds or of (12), and no dependence on z. That search proves nothing; it only checks that the definitions behave. **Only read (proofs):** I did not read the Lean proofs line by line; the kernel checks them. The mathematical truth of Theorem 1 of P686 rests here on the rebuilt Lean proof plus facts 3c.1 and 3c.2.

### 3.2 Task 2: S9 and S14 against Theorem 1 and the addendum
- New definitions (printed): `EdgeOf Y e` (e has 2 elements and lies in a facet of Y), `shapeEdges`, `missing` (pairs of X in no facet = M), `edgeDeg X e` (number of facets of X that contain e), `E3`, `E4`, `E6` (edgeDeg = 3, 4, 6, counted over edges only), `oddEdges` (Mathlib `Odd`). They match the text.
- `SixBoundsFor`: (1) 12abs(d) ≤ 2V² − 7V − M; (2) 64abs(d) ≤ 9V² − 39V + 18M + 10E3; (3) … + 5Odd; (4) 32abs(d) ≤ 5V² − 19V − 4M + Odd; (5) 144abs(d) ≤ 24V² − 84V − 12M − 5E4; (6) 192abs(d) ≤ 32V² − 112V + 14M − 10E4. All casts go to ℤ before any subtraction. Equal to the page term by term.
- `theorem_1`: same hypotheses as `twelve_degree_le` but 5 ≤ V. `corollary_2` = (7), (8), (9). `corollary_3` = Corollary 3 without min(p,q), for every real δ.
- `bound_E6`: verts = X, `missing X = 0`, General ⟹ 192abs(d) ≤ 32V² − 112V − 10E4 − 5E6, for V ≥ 5. This is (12). The page has V ≥ 7, so Lean is stronger there; for V = 5 Lean uses `simplex_degree`.
- `bound_R6`: 48abs(d) ≤ 8V² − 28V − E6 and 288abs(d) ≤ 48V² − 168V − 10E4 − 5E6 (= 24·(R46)). I checked by hand that both follow from (12): divide by 4, resp. multiply by 3/2, and drop non-negative terms.
- `rowFc`: 1152d ≤ 384E − 480V − 96E4 − 48E6 + 6·negF, for V ≥ 6, M = 0, total general position. This is (Fc) with I = J = 0 and F = E − V, times 96, since negF counts ordered negative tetrahedra (24q).
- Lemma 8: Lean has `no_two_middles`. If every pair of corners is an edge, the fans of (v,u) and (u,v) cannot both have a "middle" tetrahedron (`HexAt`). `Ring.same` and `Ring.different` are the two cases, proved with supporting linear functions, as in S14's text proof. This is exactly "with all edges, every degree-6 edge satisfies (i)". **Repair of wording (mine):** the addendum's status line should say "by a Lean proof of the case M = 0 of Lemma 8". Lemma 8 with missing edges (alternative (ii)), Lemmas 5, 6 (general case), 9, Prop. 7, (10), (11), (Fd) and §11 are not in Lean, as the page itself says in its next sentence.
- S14's tests: I recomputed shapes A, B, D from their integer points with my own program, before reading S14's Python. The facet lists agree with theirs; the numbers are (7,1,6,10,10,2), (7,0,7,7,14,3), (8,0,9,7,16,−3), with E6 = 5 for D. All six bounds and (12) hold. With 2abs(d), bound (1) fails at B, the other five at D, and (12) fails at D. These are the shapes S14 uses for `no_1` … `no_6` and `no_E6`. The Lean versions (`exA`, `exB`, `exD`, `exD6`, `no_1`, `no_E6`) are proved by `decide +kernel` (kernel evaluation, not native code) and use only the standard axioms. So the hypotheses are satisfiable and the bounds are not vacuous.
- Build: the 33 old files in the S9 tarball are byte-identical to round 14, and the manifest is identical. The TwoPolygons copies are identical to `two-polygons/` (SHA256).

## 4. What I did NOT check
- I did not read the Lean proofs line by line; Lean's kernel and `leanchecker` check them. I trust Lean 4.37.1 and Mathlib (cache at commit 58f6e1ab, not rebuilt).
- I did not check the quoted facts 3c.1 (signed count = topological degree) and 3c.2 (perturbation to general position without changing facets or degree), Bihan's passage, or (2C).
- I did not re-derive the mathematical proofs of P686 Theorem 1, Theorem 1 of NEW-WAYS, or the addendum's proofs by hand. Earlier readers did that; I checked only that the machine-checked statements match them.
- I did not replay the 33 old modules a second time inside the S9 tree. They were rebuilt from source there, are byte-identical, and were replayed in the round-14 tree.
- I did not run the authors' Python (checks/degree_definition.py, S14's py/); my own program replaces it.

## 5. Files I wrote (all in /home/claude/rv/B194)
- `tools/lean-4.37.1-linux/`: the toolchain (from github.com/leanprover/lean4/releases/download/v4.37.1/lean-4.37.1-linux.zip).
- `build/r14/`: clean copy of lean-round14 with .lake (Mathlib). `build/r14/B194Print.lean`: my print file. `build/r14/B194neg/Bad.lean`: negative control.
- `build/s9/`: S9 tarball sources + S14's 6 files; `build/s9/B194PrintS9.lean`. `build/s9src/`: the unpacked tarball.
- Logs: `build/cache.log`, `build/build-r14.log`, `build/replay-r14.log`, `build/print-r14.txt`, `build/neg-control.log`, `build/build-s9.log` and `build/build-s9b.log` (the two OOM-killed lake runs), `build/build-s9-direct.log`, `build/log-*.txt`, `build/replay-s9.log`, `build/print-s9.txt`.
- `mine/degcheck.py` (exact library), `mine/test1.py` (cyclic shapes), `mine/test2.py` (random shapes, hill climb; run `python3 test2.py SEED V NSHAPES STEPS`), `mine/test3.py` (S14's shapes A, B, D and cyclic edge numbers), `mine/test2.log`, `mine/direct.sh` (compile modules with lean, no lake).

**To rerun:**
1. `export PATH=/home/claude/rv/B194/tools/lean-4.37.1-linux/bin:$PATH`
2. In `build/r14`: `lake exe cache get; lake build LeanShapes TwoPolygons; lake env lean B194Print.lean`; replay with `lake env leanchecker <Module>`.
3. In `build/s9`: `lake build ...` needs more memory than this container allows. Use `mine/direct.sh <modules in import order>`, then `lean B194PrintS9.lean` and `leanchecker LeanShapes.<M>` with LEAN_PATH set as in direct.sh.
