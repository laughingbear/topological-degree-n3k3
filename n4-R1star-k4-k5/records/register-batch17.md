# Batch 17 cold review — outcome register (P412, P414, P415, literature; 2026-12-12, 17:16 PT, Opus 5.5)

This register wins over the P412, P414 and P415 records, the edge-rule literature check and the Duet deep read.
**One exception:** the referee's §10 advice on (E_H) is overtaken by P416. See §4.
- Report: `claude/results/topdeg-batch17-coldreview-REPORT-2026-12-12.md` (= `math-lab/REPORT-batch17-referee-2026-12-12.md`, SHA256 e7538f91…c4c4).
- Referee code and logs: `math-lab/referee-batch17-2026-12-12.zip` (3b8916ec…5584), unpacked in `math-lab/referee-batch17/`.
- Package reviewed: `batch17-review-2026-12-12-pkg.zip` (b8d20929…563e).

## 0. Headline
- **Nothing in the batch is refuted.** Two key items are now proved, not just checked.
- Eight errors (E1–E8), all of wording, scope or process. None changes a result.
- **But (E_H) is false.** P416 found Φ_H = 17 > 16 at k = 4 while this review was running. The referee's own code confirms it (§4).

## 1. PROVED (safe to build on)
- **The chain Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H** (report §1.1), so (E_H) ⟹ (E) ⟹ R1\*. Cells with ≤ 3 crossing pairs impose nothing. The chain stays true; only the top statement (E_H) is false.
- **Lemma (L-del), both parts** (§2):
  - Count: the dependence cone of 5 vectors in R³ is pointed and 2-dimensional, so a 5-set has 0 or 2 positive 4-subsets.
  - Signs: the Cramer position rule σ_S σ_S′ = (−1)^{pos_S(x)+pos_S′(x′)}.
  - Also checked exhaustively over all 384 uniform chirotopes on 5 labels.
- **The grid rule**, and the **three-shape classification of cells with ≥ 4 crossing pairs: (3,3), (4,2)/(2,4) and the run of six.** The run of six allows exactly 10 crossing sets of size ≥ 4. **The cyclic order of a cell's crossing pairs is forced by its crossing set**, so Φ_H = Φ_H(H, ι) (§1.3).
- **5-set rule ⟺ its 3-element form** (BSY Lemma 2.6(2), via Gordan and Carathéodory in R²). The tables equal the realisable patterns by construction (§5.1).
- **5-set rule ⟹ edge rule**, modulo Las Vergnas localization and Folkman–Lawrence (pseudocircle argument, §5.2). The Goodman–Pollack route also works.
- **(V1) is false** for edge-rule patterns (N = 9, 10) and for OM liftings (N = 10). Both witnesses are **exactly non-realisable** by heights (Gordan certificates).
- **(AV2) is false:** 103 > 99 at Theorem C k = 5.
- **(V2), (V1), (E) and (E_H) hold at N ≤ 6**, exhaustively over all 23,808 uniform chirotopes on 6 labels.
- **(V2) ⟹ (E)** by induction (§4.5).

## 2. Evidence only
- **(E), (E′) and (V2) for N ≥ 7**, (AV2w), all Φ_OM and Φ_edge values (MILP), and all searches.
- **(V2):** the referee's hunt made 238,102 evaluations at N = 8–10 with no violation. But D2 = n − 2 is reached on many paths that are not Theorem C, so there is **no slack** there. Any proof must choose l from η, not from the path.
- **Φ_OM reaches k = 5 with a pattern-selection formulation**, solved in seconds (P414's no-good rows found nothing in 300 s).
  - Theorem C k = 5 gives 25.
  - On ten P408 k = 5 paths with U > 25: **Φ_OM ≤ 20**.
  - The 5-set rule fully closes the edge gap on about half of them (#3, #6), as at k = 4.
- **Φ_H on stored paths:** exact everywhere it was claimed (9 game paths, Theorem C k = 3–8, all 600 samples). On the s4161 U = 18 path, Φ_H = 16 but Φ_edge = Φ_true = 12. That was the first sign that Φ_H can sit far above Φ_edge.

## 3. Errors (correction headers added to the records)
- **E1** (CLAIMS 4a; P414 record; literature check): "real heights give exactly the realisable liftings" is wrong. Heights on this configuration give BSY's **acyclic** signatures (Remark 1.2), a strict subset even of realisable liftings: 140 of 144–160 at N = 6, exact. Read "abstract (non-realisable) liftings" as "liftings not induced by heights on this configuration".
- **E2** (CLAIMS 1h; P412 §4.3): the sharpness claim holds only for P412's narrower grid definition (two separate runs of three). Under the grid rule exactly as CLAIMS 1f states it, Φ_G = 17, 12, 13, so only P408 k4 #67 exceeds k².
- **E3** (P412 §2.1, last bullet): the "D_l = 2 × (…) + end terms" sentence is wrong as written. A single crossing (t_j = ±1) occurs for interior arcs, in 11,916 of 36,320 sample cases. Nothing uses the sentence.
- **E4** (Duet deep read): the arXiv v3 title of BSY is "Extension-lifting bijections for oriented matroids".
- **E5** (P412 process): the Φ_G, exactH412 and realom412 runs were not labelled post-hoc before they ran.
- **E6** (P412 process): the PH1 and PH4 launches precede their notes' minute stamps.
- **E7** (P412 RESULT; record §2.1): (L-del) was called proved before its sign part was written from the determinant definition. It is proved now (§1).
- **E8** (P415): prediction (c) **failed as preregistered** (17, 12, 13). It was met only with P412's narrower definition.

## 4. P416 overrides the referee's (E_H) advice
- The referee calls (E_H) "a reasonable target". Their chirotope walk visited 1.55 M chirotopes at k = 3, 4 and found nothing above k².
- **P416 (k = 4 climb B1) found 473 distinct real paths with Φ_H = 17 > k² = 16, all with U = 17.**
- **Independent confirmation:** on 5 of them, spread over the 473, the referee's **own** code gives **Φ_H = 17**, with the Theorem C control at 16. The crossing sets agree with ours, and the referee's cell orders agree with ours up to rotation and reflection. Log: `p416/out/xref416.log`; prereg P416 NOTE 4.
  - Their code builds the cells (core17) and solves Φ_H exactly with integer branch and bound (phiH.c).
  - So the kill does not depend on edgecore.structure, which the referee noted is shared by P412, P415 and P416.
- **On the same 5 paths:** Φ_edge = Φ_OM = exact Φ_true = **13**, three below k² (prereg P416 NOTE 3).
- **Mechanism:** each path has only 4 H-cells, and η = ι already has ≤ 2 sign changes on all of them, so the H-only rule cuts nothing and Φ_H = U.
- **Why the walk missed it:** its states sat mostly at Φ_H − k² ≈ −8. No conflict in the mathematics.
- **Verdict: (E_H) is REFUTED at k = 4. (E), (E′) and R1\* are untouched.** The constraint lives in the positive 4-sets that are not crossing pairs, which the H-only rule discards.

## 5. What this changes
- **Target: (E)** (or (E′), the 5-set version), not (E_H).
- **(V2) stays the main inductive route to (E).** It is proved for N ≤ 6, with evidence at N = 8–10 and zero margin. The referee's cheap next checks:
  - (V2) at chirotope level (the same walk, scored by D2);
  - an exhaustive N = 7 check over all chirotopes, which needs a C extension enumerator (about 10⁶ chirotopes).
- **A k = 5 chirotope walk** is no longer needed for (E_H). If it is run, it should score Φ_edge (or D2).
- **Use the referee's selection formulation for Φ_OM** in any k ≥ 5 work.
- **For a proof of (E):** the forced-order result (§1.3) and the edge-rule cell structure are the combinatorial handles. The deletion lemma (L-del) is proved; (V1) and (AV2) are dead.
- **P416 goes to batch 18** (with the referee cross-check in NOTE 4).
