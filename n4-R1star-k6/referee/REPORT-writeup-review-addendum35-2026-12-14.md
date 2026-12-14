# Write-up review: Addendum 35 draft (2026-12-14)

(Saved by Opus from the subagent's hand-back text; the subagent could not write this file itself.)

Reviewer: Claude (Opus 5.5) subagent, fresh window, cold. Draft: `topdeg-addendum35-draft-2026-12-14.md` (130 lines). Authority: batch-25 register > referee report > logs. Scripts: review/review_witness_check.py, review/review_sign_identity_check.py.

## Verdict: READY AFTER THE LISTED FIXES (34 fixes)
Mathematics matches the register (Theorems 35.1–35.3 and the S-rule refutation banked); none of E1–E8 repeated; E7 applied. Fixes are scope and wording. Most important: (1) "every query has a drat-trim proof" is false at N = 7, 8; (2) Φ_OM clashes with Addendum 33 §4; (3) "(Q)" undefined and its consequence NOT CHECKED; (4) the 39 undecided S-rule chirotopes are omitted, and the heights are integer, not rational.

## 1. Against the register
- 35.1 matches ("Equivalently" right by Theorem 29.2(d)). 35.2 statement matches; the proof's "even form of (Q)" was NOT CHECKED [Rep §3.6]. 35.3 statement matches; the support claim is false at N = 7, 8. 35.4 matches but omits "the other 39 undecided". 35.5 matches. 35.6 is labelled unreviewed but one sentence reads as a claim. Row 35.3 uses P443's unreviewed E-B proofs without a label. §1 "lies between Φ_LP and real heights" is an uncited reading. "always did" (line 100): the source supports 60 of 60 at |G| ≈ 10⁴.

## 2. Proofs and citations
- Lemma 35.5 steps 1–3 correct (step 2 = the computation in Theorem 29.2(b)'s proof); ι·η = sign det4 on 974 crossing pairs, 0 mismatches [ran]. Wording: "realisable, hence uniform" is backwards (uniform because all minors are nonzero); genericity must cover all 4×4 minors; the non-generic-h sentence is superfluous; the real band maxima are undefined.
- Proofs of 35.1 and 35.2 correct except the "(Q)" step: in Addendum 28 §6 "(Q)" is R1*, and Q is the (E_LP) polytope.
- Proof of 35.3 correct; the left band has 2n − 5 pairs, which justifies the a range. Normalisation correct. "Exactly the uniform chirotopes" matches E7 but is unreferenced; only necessity is used.
- Theorem 29.2(d) right; "open-path form" should cite Theorems 29.1–29.2. Lemmas 28.7, 28.8 / Corollary 28.10(b) right. "Reviewed in batch 15" is wrong: Addendum 28 was reviewed in its batches 2–4.

## 3. Numbers
- Witnesses [ran: own exact script + referee verify_witness.py on stageR_own.jsonl records 0, 4, 190]: N = 10 0x5695aa97… A 8, Z 7, A+Z 15, U 17; N = 10 0x56a5aab5… 8, 8, 16, U 17; N = 11 0x9292ad68… 9, 8, 17, U 18; all minors nonzero; patterns = sign det4; heights integer. JSON sha256 29eb3d3e…2f4d. verify_witnesses.log holds only two witnesses (the first is checked in record 0).
- B(n) [ran]: Σ⌊(j−1)/2⌋ = Σ⌈(j−2)/2⌉ = ⌊(n−1)²/4⌋ for n = 3–15; B(12) = 30, B(13) = 36; τ = 40, 47 (match the cmaxsat headers).
- Logs match: E-A QB(14) 370.8 s; E-C 1,696.8 s, kissat 991.2 s; sha f268ba4b…, 36,306,237 bytes; 7,597,931 lines; E-C N = 13 QL 1,547.8 / 380.3 / 46.1 s (rest ≤ 2.1 s); proof lines 6,570,144 and 3,025,433; P443 4,007,965 and 6,282,056 lines; P443 912.3 / 1,857.6 s; "489" is the a = 14–21 run's wall-clock with 8 jobs; validation 192 / 11,904 / 96 / 15 / 200 / 120. 824,993,820 bytes appears only in the report. E-B 1,050.5 s is the referee's regeneration (P442: 916.7 s). Positive controls overstated: E-C all queries N = 7–11, QB only N = 12; E-A all queries N = 8–11, QB only N = 12–14. Proof-file claim false at N = 7, 8. "0.4–0.8 GB", "one core", "6 GB" unsupported. 242/281 matches.

## 4. Consistency
- Φ_OM clash with Addendum 33 §4 (5-set-rule maximum; global liftings give at most that). ℓ_e is the LP value in Addendum 34, so ℓ_OM,e and ℓ_true,e need their own names. B(n) equal to the published form. Addendum 34 §6/§6a not contradicted; §6a's N = 9 caveat is now superseded. Addendum 33 §6 already refutes an S-rule for edge-rule patterns; mention it.
- E1 in Addenda 32–34: none found. Their records (P390–P436, batches 14–23) predate P439 (inference from record numbers and module names). The bug only turns a real "yes" into "no"; the published negative real-height verdicts rest on exact Gordan certificates (Theorem 32.4; Addendum 33 §6 (E_H) and (V1)) or on lifting-level GP refutations with drat-trim (Addendum 34 §6a). Addendum 33 §6's sentence on R-end and the S-rule (specific realisations) has no stated certificate type; it predates P439 and is not contradicted by Proposition 35.4. An "Earlier addenda" disclosure paragraph is added instead of an erratum.

## 5. Novelty
Nothing claims R1* beyond k = 6, C_max beyond N = 13, or a new degree value. Remark 35.6 needs conditional wording; §8's "does not close with a local lemma" overstates P442; the novelty sentence is missing.

## 6. Disclosure
E-A and E-B share code with own_om, p439lib, om438; referee same model family as the author; P440/P441 were Opus's; the batch-15 citation is wrong; add the scope of the bug for Addenda 32–34.

## 7. Readability
Missing/unclear: ι, η, ℓ_true, C_max, τ, the bands, that QL's two liftings may differ, the a range, the mask convention, the S-rule's dependence on h, "Here N = 2k+2", internal references (P444, batch 23/24, math-lab).

## 8. Folder (n4-R1star-k6/)
README.md; verify35.py + log; data/S_rule_real_counterexamples.json, data/cnf-sha256.txt (7 hashes); records/register-batch25.md; referee/ (report + zip, sha256 09c22222…1919); code/p442/ incl. p439lib, own_om, om438 from p442-package-2026-12-14.zip; code/p443/ marked UNREVIEWED; fix the hard-coded path in refquery.py; warning header on p439real.py if it ships.

## 9. Fixes (exact text applied in addendum35-fixed-2026-12-14.md)
1 title; 2 status blockquote; 3 proof-file claim limited to 9 ≤ N ≤ 13 and N = 14; 4 intro with links + novelty sentence; 5 row/proof 35.3: N = 7, 8 no proof file, N ≤ 6 via Addendum 34 §6a; 6 Names paragraph for Φ_OM; 7 define ι, η, ℓ_true,e, bands, C_max; 8 Theorems 29.1–29.2, "lies between" chain moved after Lemma 35.5 as a reading; 9 N = n + 1 in general; 10 published B(n) form, B(12), B(13), τ; 11 Lemma 35.5 wording/citations; 12 QL liftings may differ, a range; 13 GP characterisation classical, only necessity used; 14 encoding provenance; 15 positive-control scope; 16 row 35.1 times + E-C no-proof note; 17 row 35.2 add E-A 101.2 s, E-B 212.8 s, 2,573,858 lines; 18 P443 proofs to Remark 35.6 as unreviewed; 19 drop "(Q)", no degree statement from 35.2; 20 Remark 35.6 conditional, 489 s wall-clock; 21 S-rule definition + relation to Addendum 33 §6; 22 integer heights, mask convention, U column; 23 the 39 undecided; 24 who checked the witnesses; 25 "not published" records, 60 of 60; 26 proof sizes and memory from logs; 27 imported modules in Files; 28 batch 15 → Addendum 28 batches 2–4; 29 who-did-what; 30 "Earlier addenda" paragraph; 31 "What is not claimed"; 32 "Files" section, draft notes to footer; 33 §8 faithful to P442, drop P444; 34 35.3 supersedes the Addendum 34 §6a N = 9 caveat.

## 10. Errors found in the sources
Register and referee D1 overstate proof-file coverage at N = 7, 8; verify_witnesses.log shows 2 of 3 witnesses; the add32-34 copies still carry DRAFT status lines (check the live repo).
