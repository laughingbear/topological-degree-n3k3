# Write-up review, batch 47: Addendum 39, `n4-max-degree-V17-V19/` (maximal degree on C(V,4) = D(V) at V = 17, 19)

Referee: fresh agent, 2026-12-17. Inputs read only (`/home/claude/review47/docs/`; `docs.SHA256SUMS` checked OK at the start and the end;
no .pyc written there). Work in `/home/claude/review47/work/` (`run/`, `scripts/`). Cloud container only, `nice -n 19`.

## Verdict table

| item | verdict | findings |
|---|---|---|
| W1 numbers and claims (README, front page) vs logs, batch-46 report, cited addenda, recomputation | **CONFIRMED WITH FIXES**. Every table entry (D(V), C(V,4), vars/clauses, times, proof sizes, drat-trim times), "known for V ≤ 15", "computed but not reviewed at 16, 17", 1,232 polygons, 63 MB, 15 + 5 min, tool commits match. witness.py: deg = D(V) for every V it runs | E4, E5, E6 (minor) |
| W2 the mathematics as written | **CONFIRMED WITH FIXES**. Reduction, cell range, five-sign membership, sign flip, soundness, mirror all correct (hand check + 60 new exact maps). Three misstatements in the remarks | E1, E2, E3 (moderate); E11, E12 (minor) |
| W3 release integrity | **CONFIRMED WITH FIXES**. prove.sh as documented: V = 5, 9, 11, 13, 15, 17 all `s UNSATISFIABLE` / `s VERIFIED`; all 13 CNFs (V = 5..15, 17, 19) rebuilt byte for byte (sha256 = cnf.SHA256SUMS); folder SHA256SUMS OK; no secrets | E7, E8, E9 (minor) |
| W4 wording, clarity, house style | **CONFIRMED WITH FIXES** | E10, E13 (minor) |

**No critical error.** Theorem 39.1 stands as stated. Publishable after the fixes below (E1–E3 must be applied; the rest are recommended).

## What I ran (all under nice 19)
- `witness.py` (default arguments): V = 5..23 all OK, 0.2 s.
- `prove.sh V cadical drat-trim` exactly as in §3, from an empty directory, for V = 5, 9, 11, 13, 15, 17: each printed the CNF sha256
  (equal to cnf.SHA256SUMS), `s UNSATISFIABLE`, `cadical exit 20`, `s VERIFIED`. Wall times 0.1, 0.2, 0.4, 1.4, 10.4, 128 s
  (log `work/run/prove_runs.log`). CaDiCaL binary reports 2.1.3, git f13d744; drat-trim git 2e3b2dc; python-sat 1.9.dev27.
- `enc.py` alone for V = 6, 7, 8, 10, 12, 14, 19: all sha256 match cnf.SHA256SUMS; V = 19 CNF is 62,861,454 bytes ("63 MB" correct).
- Own check `work/scripts/check_reduction.py` (2 s): 60 random exact integer maps V = 6..10; full facet-sum degree at a random generic u
  equals the one-vertex count at w = −C_0 over the cells 1 ≤ i, i+2 ≤ j ≤ V−2 (0 failures), and the real chirotope of (w, C_1, …) satisfies
  every Grassmann–Plücker clause of enc.py's gp = w formula (0 failures).
- `sha256sum -c SHA256SUMS` in the folder: all 27 OK. Grep for personal paths/secrets: only `/home/claude/review46/...` in referee/rigid.py
  line 67 and `/home/claude/review4x/...` in referee/REPORT.md (working paths, acknowledged in §5). No names, e-mails, keys.
Total compute about 3 minutes. No network, no email, no git.

## Findings

**E1 (moderate) — wrong addendum for the parity reduction (§4 remark 2, §7).** `n4-vertex-calculus` is the **twenty-eighth** addendum
(its own first line and the front page), not the twenty-first. The twenty-first addendum is `n4-prefix-law` (front page, 2026-12-07:
"|deg| ≤ D(V) … follows … from one inequality … needed only at even V"); batch 46's E2 cited it correctly. Moreover the step "odd V from the
even V below it" is exactly Lemma A's Corollary in n4-two-removal (fifth addendum): max on C(V,4) ≤ max on C(V−1,4) + b, and
C(m−1, 2) + (m−1) = C(m, 2). (Also the twenty-eighth addendum itself cites Lemma A for this, its Corollary 28.10(c).)
Replace remark 2 by:
> 2. **Even V is the hard case for the solver.** In the finder's runs G(16) and G(18) gave no answer within 1150 s (about 19 minutes;
>    not reviewed, logs not included). Odd V needs no separate content: by Lemma A of the fifth addendum
>    ([n4-two-removal/](../n4-two-removal/README.md), Corollary in §2) the maximum on C(V,4) is at most the maximum on C(V−1,4) plus
>    b = ⌊(V−3)/2⌋, and at V = 2m + 1 this turns the bound D(2m) at the even V below into D(2m) + (m − 1) = D(2m + 1). The
>    twenty-first addendum ([n4-prefix-law/](../n4-prefix-law/README.md)) reduces the general bound to an inequality needed only at even V.
>    So the even values are where the content is.

and in §7 replace "Lemma A: [n4-two-removal/](../n4-two-removal/README.md). Parity reduction: [n4-vertex-calculus/](../n4-vertex-calculus/README.md)." by
> Lemma A and the step from even to odd V: [n4-two-removal/](../n4-two-removal/README.md) (fifth addendum). Reduction to even V:
> [n4-prefix-law/](../n4-prefix-law/README.md) (twenty-first addendum).

(n4-prefix-law's README was not among my inputs; the link target is the front page's.)

**E2 (moderate) — the fold lemma is not "a consequence of these relations" (§4 remark 1).** Lemma 20.1's proof (twentieth addendum §2) uses
only that −C_v lies in both open cones; the reviewer there notes explicitly that "it uses no relation between the signs at all". In the
formula it is implied by the membership clauses alone: for adjacent cells G = T ∪ {p}, G′ = T ∪ {q} the minor with w in p's slot of G and
the minor with w in q's slot of G′ are the same 4-set with opposite orientation, so both memberships force s_G = −s_{G′}. (Consistent with
`logs/t_C2_cross.log`: without any GP clause the formula is already UNSAT at V = 6, 7.) Replace the sentence
"The fold lemma (Lemma 20.1) is a consequence of these relations and is not needed separately." by
> The fold lemma (Lemma 20.1) is not needed separately: it uses no relation between the signs (twentieth addendum, §2), and the membership
> clauses of the formula already imply it.

**E3 (moderate) — remark 3 misdescribes the rigidity computation.** `referee/rigid.py` (and batch 46 §C3, E5) enumerates chirotopes of the
closed V-gon C_0, …, C_{V−1} with **all** three-term relations and the one-vertex count ≥ D(V) at **every** vertex, not chirotopes of
(w, C_1, …) "satisfying the relations through w". Replace the first sentence of remark 3 by:
> 3. **Rigidity at odd V (checked, not used).** For V = 5, 7, 9, 11, 13, exactly one uniform chirotope on the labels 0, …, V − 1 satisfies
>    all three-term relations and has one-vertex count ≥ D(V) at every vertex: the alternating one, χ(a, b, c, d) = (−1)^{a+b+c+d}. For real
>    maps this says: deg = D(V) if and only if y_k = (−1)^k C_k is totally positive (deg = −D(V): totally negative). (Exhaustive SAT
>    enumeration; uniqueness by a DRAT-checked UNSAT after excluding it; `logs/rigid_*.log`.) At even V there are many (216 at V = 6).

**E4 (minor) — provenance of "no answer within 20 minutes".** Batch 46 did not attempt V = 16, 18 (its report: "not attempted"); the only
source is the finder's record (1150 s, logs not shipped). Fixed by the E1 text.

**E5 (minor) — witness range.** `witness.py` with no argument runs `range(5, 24)`, i.e. V = 5..23, not 5..24. In §1 replace
"(`witness.py`, exact integers, V = 5..24;" by "(`witness.py`, exact integers, V = 5..23 by default, `python3 witness.py N` for V ≤ N;".

**E6 (minor) — encoder tests, §2 bullets.** The 152 maps are not all random (log/script: random, perturbed moment curve ±1 and ±2, exact
moment curve), and the no-GP formula is SAT only from V = 8 (UNSAT at V = 6, 7, log `t_C2_cross.log`). Replace the first and third bullets by:
> - on 152 exact real maps (V = 5..12; random, perturbed and exact moment curves) the real chirotope satisfies every clause of the version
>   with all relations, and with χ fixed to that chirotope the formula is SAT at threshold J and J − 1 and UNSAT at J + 1, where J is the exact count;
> - without the Grassmann–Plücker relations it is SAT for V = 8..12, so the relations are essential (at V = 6, 7 the membership clauses
>   alone suffice); three solver/encoding combinations agree on UNSAT at D(V) + 1 for V = 6..12.

**E7 (minor) — re-running.** (a) prove.sh writes `V17_K29_w_seqcounter.cnf` in the current directory, while cnf.SHA256SUMS lists
`cnf/V17_…`, so `sha256sum -c` cannot be used; the user compares by eye. (b) Byte-identity depends on python-sat's sequential-counter output
(rebuilt here with 1.9.dev27). (c) Disk: the CNF stays in the current directory (31 MB at V = 17, 63 MB at V = 19) and the proof goes to
/tmp (185 MB at V = 19). Replace the sentence before the code block and the code block's comment by:
> The CNF files are not shipped (the largest is 63 MB); `prove.sh` rebuilds them (byte for byte with python-sat 1.9.dev27; compare the printed
> sha256 with the line for `cnf/V…` in `cnf.SHA256SUMS`) and re-runs solver and checker. It leaves the CNF in the current directory and
> writes the proof to /tmp (185 MB at V = 19):
>
>     ./prove.sh 17 PATH/TO/cadical PATH/TO/drat-trim       # needs python-sat; prints the sha256, s UNSATISFIABLE, then s VERIFIED (about 2 min)

**E8 (minor) — Files list (§5).** The referee scripts import the referee's `mylib`, which is not shipped, so they are not runnable as shipped;
the scripts behind `t_C2_poscontrol.log`, `t_C2_cross.log` and `rigid_drat.log` are not shipped; the write-up review will be added. The
batch-46 report reviews the unpublished record (its §-references and E3–E9 refer to that record). Replace the last two bullets by:
> - `referee/REPORT.md` (batch 46; it reviews the project record, and its section references are to that record), `referee/REPORT-writeup.md`
>   (batch 47, this write-up), `referee/rigid.py`, `referee/t_C2_validate.py` (they keep the referee's working paths and import the referee's
>   helper module, which is not included, so they are not runnable as shipped; the scripts behind `t_C2_poscontrol.log`, `t_C2_cross.log`
>   and `rigid_drat.log` are not included);
> - `SHA256SUMS`.

**E9 (minor) — status line, §6, checksums.** After this review, replace the status block by:
> > **Status:** cold-reviewed. The mathematics was reviewed in batch 46 (CONFIRMED, with an independent encoder and DRAT proofs checked by
> > drat-trim for every V listed; wording and attribution fixes applied), the write-up in batch 47 (CONFIRMED WITH FIXES, applied). The
> > referees' reports are in [referee/](referee/).

and the last sentence of §6 by:
> The write-up review (batch 47, `referee/REPORT-writeup.md`) re-checked every number of this README, re-ran `prove.sh` for V = 5, 9, 11, 13,
> 15, 17 (all VERIFIED), rebuilt all thirteen CNFs byte for byte, and re-checked the reduction on 60 further exact maps.

Then copy this report to `referee/REPORT-writeup.md` and regenerate `SHA256SUMS` (README and the new file change).

**E10 (minor) — novelty sentence.** README: "No novelty is claimed beyond the two values and the simplicity of the certificate."; front page:
"No novelty is claimed." Make them agree and drop "simplicity" (not a claim one can check). In both places use:
> No novelty is claimed beyond the two values at V = 17 and 19.

**E11 (minor) — hypothesis in the first paragraph.** Replace "For every vertex map on the boundary of the cyclic polytope C(V,4) the
topological degree satisfies" by "For every vertex map on the boundary of the cyclic polytope C(V,4) (all 4 × 4 minors nonzero, as throughout)
the topological degree satisfies".

**E12 (minor) — remark 4.** "the best general bound is (3/20)V² + V/20 + 17/5" — the theorem there is |deg| ≤ U38(V) ≤ that, and at V = 16, 18
something better now follows. Replace remark 4 by:
> 4. **Not claimed.** Nothing at V = 16, 18 or V ≥ 20 beyond what follows from monotonicity (inserting a vertex keeps the degree, seventh
>    addendum): the maximum is between 21 and 28 at V = 16 and between 28 and 36 at V = 18. Nothing beyond cyclic polytopes. The general
>    conjecture (|deg| ≤ D(V) for all V, i.e. the constant 1/8) is open; the best bound proved for every V is U38(V) ≤ (3/20)V² + V/20 + 17/5
>    ([n4-heptagon-rate/](../n4-heptagon-rate/README.md)).

(The monotonicity statement is batch 46's E1, from the insertion lemma used in the twentieth addendum, Proposition 20.5 step 4; if the author
prefers not to state it, keep only the last two sentences with "U38(V) ≤".)

**E13 (minor) — references.** §7 links [n4-linking/] ("Linking form"), which the text never uses; either drop it or add after the one-vertex
count in §2: "(Equivalently deg = ½·lk(Γ, −Γ), [n4-linking/](../n4-linking/README.md).)" Optional: the count at u = −C_v already appears in
the fifth addendum (n4-two-removal §1); the twentieth addendum is where it is stated with the regularity argument, so the current
attribution is acceptable.

## Checked and correct (no change needed)
- D(V) = T(b) = C(m, 2); values 1, 1, 3, 3, 6, 6, 10, 10, 15, 15, 21, 28, 36; C(V, 4) = 5 … 715, 1001, 1365, 2380, 3876.
- Table rows vs logs: V = 5–13 maxima 2,574 / 193,920, 2.39 s, 2,183,367 B, 1.22 s; V = 14: 3,880 / 314,780, 77.2 s, 35.65 MB, 48.8 s;
  V = 15: 5,369 / 488,664, 6.56 s, 4.59 MB, 2.51 s; V = 17: 10,002 / 1,063,804, 87.9 s, 27.86 MB, 35.2 s; V = 19: 17,147 / 2,083,176, 900.4 s,
  185.3 MB, 283.2 s. (V = 5: drat-trim exit code 1 with "s VERIFIED" on the empty-clause formula; prove.sh greps the line only — harmless.)
- "known for V ≤ 15": n4-sparse-and-V14 Theorem M14 and the line after it; "computed but not reviewed: 21 at V = 16, 28 at V = 17": its §7.
- Reduction: cells = facets {i, i+1, j, j+1} avoiding 0, exactly 1 ≤ i, i+2 ≤ j ≤ V−2; membership by Cramer (four minors with w in one slot,
  each with the sign of det(F_ij)); s_G = sign det(F_ij) is the repository's orientation; the sign flip C_0 → w multiplies all three terms of a
  relation by +1 (0 ∈ σ) or −1 (0 among the x's), so "not all of one sign" is preserved (the remark is correct, though also unnecessary since
  (w, C_1, …) is itself a real configuration in general position); encoder: P → (positive ∧ inside), (negative ∧ inside) → N, Σ P + Σ ¬N ≥
  K + #cells ⇔ Σ P − Σ N ≥ K; UNSAT ⇒ deg ≤ D(V); mirror flips every s, keeps memberships, so deg ≥ −D(V). Lower bound: y_k = (1, k, k², k³)
  Vandermonde, all minors positive.
- Lemma A remark (after E1): b at V = 2m + 1 is m − 1 and C(m−1, 2) + m − 1 = C(m, 2). Rigidity correctly labelled "not used".
- Front-page entry: numbers (28, 36, 15 min / 5 min, V ≤ 15 and 17, 19, 16 and 18 open) correct; apply E10 there.
- House style vs n4-heptagon-rate: title with date, status block, "Thirty-ninth addendum.", "No novelty is claimed", "Found with Claude",
  numbered sections with Files / Review / References: matches, after E9.
