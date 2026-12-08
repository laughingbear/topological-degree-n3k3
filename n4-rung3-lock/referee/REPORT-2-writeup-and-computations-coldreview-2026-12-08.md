# Combined cold review, 2026-12-08: Addendum 22 write-up (Part A) and the P291–P296 computations (Part B)

Referee: Claude Fable 5.2, fresh session, 2026-12-08. Material: `combined-review-2026-12-08.zip` (README, prompt, `A-addendum22/`,
`B-computations/`). Everything computational below was redone with my own code (`referee-combined-2026-12-08.zip`): own encoder
`ref_enc.py` (chirotope variable per sorted 4-set, permutation sign by cycle count, own 3-term GP clause generator, own
one-directional sink literals, totalizer cardinality, ε = +1 checked by exact moment-curve determinants), and a SAT-free rebuild of the
rung-2 chain (`b4_chain.py`, numpy brute force). Package scripts were run only where the prompt asks for it (`verify`,
`p295_registers.py`, the window CEGAR) and for comparison. Self-tests of the encoder: `b0.log` (real determinant signs satisfy all
20,160 GP clauses at V = 9; 3,840 six-point chirotopes by brute force and by SAT enumeration; ε = +1 on all staircase cells at
V = 12, 17; sink encoding exact for "≥" on 400 random columns).

## Verdicts

| Item | Verdict |
|---|---|
| **Part A (write-up)** | **CONFIRMED WITH FIXES** — the theorem and lemma say what was confirmed; the surrounding text and the package need the fixes below |
| A1 statements vs record | CONFIRMED WITH FIXES (nothing stronger than confirmed; one false sentence about F3/"every system", undefined terms, 54,630 missing) |
| A2 unsupported claims | 9 flagged: 1 contradicts Addendum 21, 1 is now sourced by this review (rung 3 at V = 16, and new: V = 18), 5 to reword, 2 to remove |
| A3 F6 caveat | The draft MUST say it; wording proposed (and the note's own wording is slightly too strong in the other direction) |
| A4 terminology | CONFIRMED WITH FIXES (F3, gain, word, free left context, lock, anchor, interface are not in Addendum 21; j used twice) |
| A5 files | 9 listed items exist; `referee/`, `CLAIMS.md`, `SHA256SUMS` do not; **the scripts do not run as packaged** (two missing modules) |
| A6 rerun of `verify` | CONFIRMED: 64/64, output byte-identical to the packaged `p287g_VERIFY.json` (1,220 s) |
| **Part B (computations)** | **CONFIRMED WITH FIXES** — every number reproduced; no result refuted; fixes are to wording and scope |
| B1 uniform middle law | CONFIRMED on the asked range and beyond (27 all-GP (j, k) pairs, 0 deviations from the formula) |
| B2 "j 2 j" mechanism | CONFIRMED (table at rungs 3, 4; two 6-sets at rungs 3, 4, 5; each alone insufficient at rungs 3, 4) |
| B3 window law ⇔ registers | CONFIRMED and PROVED (for all integer words, all j ≥ 1; non-finite-generation proved for all j ≥ 2 and all m) |
| B4 rung-2 potential | CONFIRMED WITH FIXES (all counts; potential valid on all 1,843,200 entries; minimality proved and sharpened) |
| B5 rung-3 law check | CONFIRMED (tight for k ≤ 7, holds for k = 8..11; in fact tight for every k ≤ 16); CEGAR certificate sound; the 37-sign "no potential" is NOT reproduced |
| B6 records | 19 remarks, none fatal |

**Could not complete:** see the section "Items I could not complete" (the 37-sign CEGAR case; P293's negative results on cores and
propagation skeletons; the random greedy runs of P295; two optional extras).

---

# PART A — the Addendum 22 draft

## A1. Statements against the reviewed record

| Draft statement | Record | Finding |
|---|---|---|
| Theorem 22.1: in F6, t ≥ 0, B_k ∈ {13, 22}, words 2 3 B^t 3 and 2 3 B^t 2 3 forbidden, column ≥ 8, V ≥ j + len + 1 | §0 Theorem, first half | **Matches exactly.** Not stronger. Wording: "len" is never defined (number of letters); "j" is the rung index two lines earlier ("rows 1..2j, j = 3") and the column here |
| Lemma 22.2 (Φ = −χ∘π) and the mirror families B̃ ∈ {31, 22} | §3 | **Matches**, with three imprecisions: (a) "preserves every signed sink value" should say that the sink of cell (i, c) for Φ(χ) is the sink of cell (i, π(c+1)) for χ; (b) π must be said to fix every label outside the window; (c) "(resp. F3 …)": see below. "`cert/mirror`" does not exist — it is phase `mirror` of the script and `p287g_MIRROR.json` |
| F6: six shapes {0123, 0234, 0345, 0456, 0135, 0156} + {c, c+1} | §0, and `SHAPES` in `p287g_closure.py` | **Matches.** |
| "F6 is weaker than every system used so far (F3 of Addendum 21's rung-3 scoping, all GP relations)" | §0: "F6 ⊆ F3 ⊆ all-GP as clause sets" | **Wrong as written, twice.** F3 does not occur in Addendum 21 (0 occurrences in the README; its §5 only says rung 3 was not achieved). And "every system used so far" includes Addendum 21's R(V) (6-sets inside {0,…,4} ∪ {j, j+1}), which does not contain F6 (e.g. {0,4,5,6,c,c+1}). Say "F6 ⊆ all GP" and define F3 if it is mentioned at all |
| "a word … is forbidden if no chirotope realises it" then "In F6 … forbidden" | §0 | Inconsistent: with that definition "forbidden in F6" has no meaning. Forbiddenness must be defined relative to a relation system |
| 64 anchor vectors; closures 308–7,821; 109,434 in all | §2, `p287g_VERIFY.json` | **Match** (recounted from the JSON and from the pickles) |
| 54,630 | §2 | **Not in the draft.** The prompt lists it; the record has it (start states after "2 3", 126–3,030 per vector; recounted from `p287g_start.pkl`). Add it |
| "18-sign interface split by the 6 anchor signs" | §1 (17 + 1 + 6 = 24) | Matches |
| "each closed under the two block steps and admitting neither a 3 nor a 2 3 column" | §2 | Matches |
| "The certificate was recomputed by an independent encoder in the cold review" | outcome, report item 2 | Accurate if read as: start states and all four successor maps recomputed on the packaged closures, 64/64 (the closures themselves are the package's) |
| "so a word forbidden in F6 is forbidden for every chirotope and every real configuration" | §0, report item 4 | Matches |

**Lemma 22.2 and F3.** For F6 and for all GP the lemma is right (I re-derived the sink identity; and `a_checks.py` §3 applies Φ to
explicit F6 and all-GP models of six words: GP clauses kept, gains reversed, anchor signs negated, in all 12 cases; SAT(w) =
SAT(reverse w) on 25 words in both systems). For **F3 as defined in the record** ("every 6-set whose part outside {0..6} lies in ≤ 2
consecutive labels") Φ is *not* a symmetry of the system on all V labels: a 6-set with tail {c₀−1, c₀} is sent to one with tail
{c₀−1, c₀+n}, which is not in F3. It is a symmetry of F3 restricted to tails inside the window {c₀, …, c₀+n}. The record's and the
first report's "the same Φ is a symmetry of F3" needs that qualifier. Nothing in Theorem 22.1 or the mirror families depends on it
(they go F6 → all GP). In the corrected draft the lemma is stated for F6 and all GP only.

Own controls for the theorem (`a_checks.log` §1), F6, at the sharp ranges (first column 8, V = 8 + len + 1) and at first column 11:
233, 2323, 23133, 23223, 231323, 232223, 2313223, 2322133, 231313223 UNSAT; mirrors 332, 3232, 33132, 32232 UNSAT; 33, 23, 323,
2313, 2322, 231322 SAT. All as the record says.

## A2. "Why it matters" and "What is not claimed": claims not supported by the files

| # | Claim in the draft | What the files support | Action |
|---|---|---|---|
| 1 | "Addendum 21 … verified rung 3 at V = 12, 14, 16" | Addendum 21 §5: "The full prefix law (all rungs) is confirmed only at V = 10, 12, 14." V = 16 appears there only for rung 2's sharpness | **Correct** to 10, 12, 14. V = 16 for rung 3: see #6 |
| 2 | "has, like rung 2's, a 'lock'" | "lock" does not occur in Addendum 21 | **Reword** (the rung-2 lock is in unpublished records) |
| 3 | "For rung 2 the lock was proved by a finite invariant on 16 interface signs" | Addendum 21, Theorem 21.4: the whole rung is proved by a max-plus chain with a periodicity certificate; state = 15 signs of τ + β = 16 signs | **Reword**: "16" is sourced (15 + 1), "the lock was proved by a finite invariant" is not |
| 4 | "every invariant method tried on the full relation system failed (71 interface signs)" | Addendum 21 §5: "our first attempts at it (finite invariants, Spacer/CHC solving) have not succeeded so far". 71 = C(8,4) + 1 is the size of the analogous state (chirotope on {0..6, J} plus χ(0,6,7,J)) — arithmetic, consistent with "8-point anchor" | **Soften** "failed" → "have not succeeded"; give 71 as C(8,4) + 1; drop "full relation system" |
| 5 | "(i) … six 6-point shapes per column carry it (shape-level greedy with free left context)" | Only a pointer in the record to `topdeg-rung3-lockshapes-2026-12-07.md` (not in the package) | **Keep as history**, marked as not part of the proof |
| 6 | "rung 3 itself … remains verified only for V ≤ 16" | Addendum 21 gives 10, 12, 14. Nothing in the package gives 16 | **Now sourced by this review, and extended**: `a_rung3_direct.py`, all GP, rows 1–6 of the whole staircase: maximum = 4b − 6 at V = 10, 12, 14, 16, **18** (6, 10, 14, 18, 22; "≥ 4b − 6" SAT and "≥ 4b − 5" UNSAT each time; V = 16 in 65 s, V = 18 in 452 s). Cite it, or cite the internal record for V = 16 |
| 7 | "The six-shape relaxation gives the local gain law of rung 3 exactly" | True only if "local gain law" means the maxima of the anchor relaxation: F6 gives 3, 6, 8, 10, 12, 14, 16 for k = 1..7, the same as F_R (`a_checks.log` §2). Under all GP the maxima are 3, 6, 7, 10, 11, 14, 15 | **Replace** by the numbers; as written it is misleading after Part B |
| 8 | "but is one unit short of rung 3 (exploration, not reviewed: `topdeg-rung3-F6-gap-2026-12-08.md`)" | The file is not in the package; unreviewed | **Remove**, or keep only the verified fact (F6 allows 8 on three columns, all GP allows 7) |
| 9 | "the missing unit needs the anchor chirotope, and the method's cost there is the number of anchor sign vectors (> 60,000), which is why rung 3 is parked here" | No file | **Remove** from the public text (unreviewed, and project management) |

## A3. Must the draft say that the lock is a feature of the relaxation? Yes.

What I checked (own encoder): in F6 the word 3 2 3 is realised and three columns gain up to 8; under all GP, 3 2 3, 2 3 3, 3 3 2 are
UNSAT and the k-column maxima are L₃(k) = 3, 6, 7, 10, 11, 14, 15, 18, 19 for k = 1..9 (B1). Every word of Theorem 22.1 has a window
whose letter sum is L₃(length) + 1: the word 2 3 B^t 3 itself (4t + 8 against L₃(2t+3) = 4t + 7; no shorter window violates), and in
2 3 B^t 2 3 the tail 3 (2 2)^s 2 3, s = number of blocks "2 2" at the end of the block sequence (4s + 8 against L₃(2s+3) = 4s + 7;
the whole word has sum exactly L₃(2t+4)). So a word of the second family whose last block is "1 3" simply ends in 3 2 3
(`a_checks.log` §4 lists the shortest violating window for every word with t ≤ 6).

So the draft's "Why it matters" — "the rung-3 middle language has a lock: after 2 3, blocks of total gain 4 can follow but no column
of gain 3 can close the run" — describes the language of the relaxation. For chirotopes the short instances are excluded for a
cruder reason (three consecutive columns gain at most 7), which F6 cannot see. A reader of the draft would take the lock for a
structural fact about the true system and the theorem for a step towards rung 3. That has to be corrected in the text.

But the note at the end of the draft ("the lock theorem's content is a statement about the F6 relaxation") overstates in the other
direction. L₃(k) under all GP is a computation for k ≤ 9, not a theorem for all k. Theorem 22.1 holds for every chirotope at every
length, so for the words whose shortest violating window is longer than 9 (first family t ≥ 4; second family s ≥ 4) it gives
something not otherwise known: these particular words of sum L₃ + 1 are impossible at every odd length ≥ 11. It is a proved
fragment of the conjectural window law, not a consequence of it.

Proposed wording (it is the paragraph "What the theorem says about chirotopes, and what it does not" of the corrected draft):

> F6 is a relaxation: it admits sign assignments that no chirotope has, and the "lock" is a feature of the relaxation. In F6 three
> consecutive columns can gain 8 (the word 3 2 3 is realised) […]. Under all GP the maxima are smaller at odd k: 3, 6, 7, 10, 11, 14,
> 15, 18, 19 for k = 1, …, 9 (computed) […]; whether L₃(k) bounds k consecutive columns for every k is open. Every word of Theorem 22.1
> has a window whose letters sum to one more than L₃ of the window's length […]. Therefore: the words that have such a window of
> length at most 9 (first family: t ≤ 3; second family: s ≤ 3) are already excluded, for chirotopes, by the computed maxima, which F6
> does not see; for the other words the theorem is, for chirotopes, a proved special case of the conjectural bound L₃ at odd lengths
> ≥ 11. It does not prove L₃(k) for any k.

The tweet line ("rung-3 lock holds for every length") needs the same qualification.

## A4. Consistency with the Addendum 21 README

- **Rungs.** Addendum 21: rung j is the inequality e₁ + … + e_j ≤ m − j on the first j strips (rows 1..2j). The draft's "Rows 1–6 are
  the third rung" should be "rung 3 concerns rows 1–6". The formula "rows 1–6 ≤ 4b − 6 at even V" is the Addendum 21 formula at j = 3
  (b + (b−1) + (b−2) + (m − 3), m = b). Correct.
- **Gain, word, free left context, middle language, lock, anchor signs, interface signs, F3**: none of these occurs in Addendum 21
  (it has σ, A, B, strips, shares, excess, R(V), states (τ, β)). The draft defines gain and word, uses "free left context" and "middle
  language" without definition, and uses "anchor and interface signs" in Lemma 22.2 before saying what they are. All must be defined
  or avoided. F3 must not be attributed to Addendum 21.
- **Cells.** Addendum 21 writes (i, j) = {i, i+1, j, j+1}; the draft writes (i, c). Fine, but then j must not also be the column of
  the theorem and the rung index.
- **Relaxation.** "3-term GP relaxation at one vertex" is Addendum 21's phrase. Addendum 21's own relaxation is R(V); F6 is not a
  subsystem of it.
- **Status of rung 3.** See A2 #1 and #6.
- **Form.** Addendum 21 has an opening credit paragraph ("Found with Claude … cold reviews … Not peer-reviewed"), a files table with
  run commands, and "How this was done". The draft has none; added in the corrected draft.

## A5. The Files list

Exist in `cert/`: `p287g_closure.py`; helpers `p226_cyclic_colouring.py`, `p229_edge_king.py`, `p230_single_vertex.py`, `p241_243.py`,
`p245d_anchor_tail.py`; `p287g_VERIFY.json`; `p287g_MIRROR.json`; `p287g_closures.tgz`. Also there, not listed: `p287g_RESULTS.json`
(52 of 64 vectors, max 6 rounds — superseded), `p287g_close_all.log`, `p287g_start.log`.

Do not exist, to be created: `referee/` (the first report is in `A-addendum22/`, its code `ref_f6.py` and logs are in
`referee-lockclosure-2026-12-08.zip`, not in this package), `CLAIMS.md`, `SHA256SUMS`.

Defects:
1. **The certificate script does not run as packaged.** `p241_243.py` begins with `from p238b_e2p import is_e2p` and
   `from p240_cross_pairs import stype`; neither module is in `cert/`. `python3 p287g_closure.py verify` stops with
   `ModuleNotFoundError: No module named 'p238b_e2p'`. (Only `rel_clauses` is used, which needs neither.) I ran it with two stub
   modules. Fix before pushing: ship the two modules or cut the imports. `p245d_anchor_tail.py` has the same imports and is not used
   by the certificate at all.
2. `p229_edge_king.py` imports `networkx`; the draft says only "python-sat required".
3. `verify` skips every anchor vector already present in `p287g_VERIFY.json`. With the packaged JSON in place the command does
   nothing. The instructions must say to move it aside (same for `mirror` and `p287g_MIRROR.json`).
4. `p287g_closures.tgz` holds 182 members: the 64 + 64 closures, the two start files, and 52 stray `p287g_close_<timestamp>.json`.
5. "`python3 -I`": works (the scripts add their own folder to `sys.path`), provided python-sat is not a `--user` install, which
   `-I` hides.

## A6. Rerun of `verify`

Pickles scanned first (`a6_pickle_scan.py`: 130 pickles, no opcode that imports or calls). Then `python3 p287g_closure.py verify`
on the extracted closures, no `p287g_VERIFY.json` present, two stub modules for the missing imports: **64/64 `certificate: true`**,
closures 308–7,821, sum 109,434, T₃ = T₂₃ = 0 everywhere, 1,220 s; the JSON written is **byte-identical** to the packaged one
(`a6_verify_rerun.log`, `a6_VERIFY_rerun.json`). Start states in `p287g_start.pkl`: 54,630 over 64 vectors, 126–3,030. Mirror closure
at the complementary anchor vector = bitwise complement of the forward closure: 64/64. `mirror` was not rerun.

## Changes made in the corrected draft (`topdeg-addendum22-draft-2026-12-08-CORRECTED.md`)

1. Title: "two families of rung-3 lock words are impossible at every length" (was "the lock families of the third rung … hold").
2. Opening credit paragraph added, as in Addendum 21.
3. Setting rewritten: gain, word, realised, free left context, relation system, "forbidden in a system", all GP, F6 defined; marked
   as new terms; "rung 3 concerns rows 1–6".
4. Column of the theorem renamed c₀; n = number of letters replaces the undefined "len"; n given for both families.
5. "F6 is weaker than every system used so far (F3 of Addendum 21's rung-3 scoping …)" replaced by "F6 is contained in all GP"; F3
   defined in one parenthesis, as a system of our records, not of Addendum 21.
6. Theorem 22.1: same content; blocks called two-letter blocks "1 3" / "2 2"; the all-GP consequence stated in the theorem; "not
   covered: c₀ ≤ 7" added (it is in the record).
7. Certificate paragraph added with the reviewed numbers, including 54,630, 126–3,030 and "at most 8 rounds".
8. Lemma 22.2: π fixed outside the window; the sink statement made precise; F3 removed from the lemma; "cert/mirror" → phase `mirror`
   and `p287g_MIRROR.json`; ranges of the mirror families stated.
9. New paragraph "What the theorem says about chirotopes, and what it does not" (A3).
10. "Why it matters": rung-3 status corrected to V = 10, 12, 14 (+ 16, 18 from this review); "lock … finite invariant on 16 interface
    signs" → "transfer chain whose state consists of 16 signs (Theorem 21.4)"; "every invariant method … failed (71 interface signs)"
    → "C(8,4) + 1 = 71 signs … attempts have not succeeded (Addendum 21, §5)"; the greedy search marked as not part of the proof.
11. "What is not claimed": "local gain law … exactly", "one unit short", "> 60,000 anchor sign vectors", "parked" removed; replaced by
    four plain items (not rung 3; not L₃; not columns ≤ 7; F6 allows 8 on three columns where all GP allows 7).
12. Files: table of what exists; `p245d` dropped; run commands with `networkx`, the tgz extraction and the "move the JSON aside" step.
13. "How this was done" added.
14. "Before pushing": the four packaging items of A5 and the qualified tweet line; the "note added for this review" is absorbed.

---

# PART B — the P291–P296 computations

Common setting: rows 1..R (R = 2j), columns c = J, …, J+k−1 with J = R + 2, gain of a column = signed sinks of its R cells at view 0,
nothing assumed to the left.

## B1. Uniform middle law: CONFIRMED

All GP, own encoder (`b1_middle_law.py`, logs `b1.log`, `b1_extra.log`). Each value: "total ≥ value" SAT (model re-evaluated
directly), every larger total down from j·k UNSAT.

| rung j | asked range | my values | further values (out of the record's range) |
|---|---|---|---|
| 2 | k ≤ 5 | 2, 4, 5, 7, 8 | — |
| 3 | k ≤ 5 | 3, 6, 7, 10, 11 | k = 6..9: 14, 15, 18, 19 |
| 4 | k ≤ 3 | 4, 8, 9 | k = 4..7: 13, 14, 18, 19 |
| 5 | — | 5, 10, 11 (k ≤ 3) | k = 4, 5: 16, 17 |
| 6 | — | — | k = 3: 13 (the record's "expect 13") |

All 27 (j, k) values equal **L_j(k) = j⌊(k+2)/2⌋ + ⌊(k−1)/2⌋**. The formula is confirmed on the asked range and not refuted anywhere.
The record's values for rung 3 at k = 6 (14), rung 4 at k = 4, 5 (13, 14) and rung 5 (5, 10, 11) are reproduced too.

F_R values, rung 3: **k = 3: 8, k = 5: 12** (the bracketed values), and k = 1, 2, 4, 6: 3, 6, 10, 14; k = 7: 16. Also rung 4:
8, 10, 13, 15, 18, 20 (k = 2..7); rung 5: 5, 10, 12, 16, 18, 22 (k = 1..6); rung 6: 12, 14, 19, 21 (k = 2..5). All as in the record:
F_R = L_j at even k, L_j + 1 at odd k ≥ 3.

Two points the record does not address, both checked and harmless:

1. **Which V.** The record uses V = J + k + 2 (one spare point). A bound valid for every window must hold at V = J + k + 1, where the
   last column is the last one of the staircase; and it then holds at every later first column and every larger V, because a model
   there restricts to the labels {0, …, R+1} ∪ {c₀, …, c₀+k} and relabels order-preservingly to one at V = J + k + 1 (all GP is closed
   under restriction; the cells and ε do not change). I ran both: V = J + k + 2 for rung 2 (k ≤ 5), rung 3 (k ≤ 6), rung 4 (k ≤ 5),
   rung 5 (k ≤ 3), and V = J + k + 1 for rung 2 (k ≤ 5), rung 3 (k ≤ 9), rung 4 (k ≤ 3 and k = 6, 7), rung 5 (k = 3, 4, 5), rung 6 (k = 3). Same
   values wherever both were run. Attainment is only shown at the V computed.
2. **Three different clause sets are called F_R** in the scripts: `p291_rung4.py` (A₄ + {c, c+1}, A₅ + {c}, A₆; no set A₅ + {last
   column + 1}), `p293g/h/i` (A₄ + {c, c+1} only), `p293_jj2.py`/`p296_lawcheck.py` (every 6-subset of {0..R} ∪ {c, c+1}). I ran all
   three (`full`, `p291`, `views`): identical maxima in every case computed (rung 2: k ≤ 5; rung 3: k ≤ 6; rung 4: k ≤ 5 or 7;
   rungs 5, 6 for `full` and `p291`). The record should fix one definition.

Exactness of the one-directional sink encoding for "≥" (asked in the prompt's description): if p, n are set to the true indicators
the clauses hold and Σp + Σ¬n = gain + #cells; conversely in any model p ≤ [positive sink] and n ≥ [negative sink], so
Σp + Σ¬n − #cells ≤ gain. Hence "Σp + Σ¬n ≥ g + #cells" is satisfiable together with a sign assignment iff its gain is ≥ g. Tested in
`b0_selftest.py` §4, and every SAT model's gain is recomputed from the signs alone.

## B2. The "j 2 j" mechanism: CONFIRMED

Five-system table, words at columns J, J+1, J+2, V = J + 4 (`b2_j2j.py table`, `b2.log`):

| system | six-sets R = 6 / R = 8 | j j 2 | 2 j j | j 2 j | j j 1 |
|---|---|---|---|---|---|
| (i) F_R | 196 / 966 | UNSAT | UNSAT | **SAT** | SAT |
| (ii) anchor {0..R+1} | 462 / 1848 | UNSAT | UNSAT | UNSAT | SAT |
| (iii) F_R + sets through R+1 | 462 / 1848 | UNSAT | UNSAT | UNSAT | SAT |
| (iv) F_R + sets inside {0} ∪ {R+1..V−1} | 197 / 967 | UNSAT | UNSAT | **SAT** | SAT |
| (v) all GP | 924 / 3003 | UNSAT | UNSAT | UNSAT | SAT |

Identical at rung 3 (R = 6, V = 12) and rung 4 (R = 8, V = 14), and identical to the record's table.

Two 6-sets (`b2_j2j.py twosets`): with F_R in each of its three variants (B1, point 2), j 2 j is **SAT** with neither set, **SAT**
with only {0,1,2j,2j+1} ∪ {c,c+1}, **SAT** with only {0,2j−1,2j,2j+1} ∪ {c,c+1}, **UNSAT** with both (c = the three columns), at
rungs 3, 4 **and 5** (R = 10, V = 16). So the claim holds, and "either alone does not" holds at rung 5 too. This matters because
`p293g/h/i` test the single sets only on top of the A₄ + {c,c+1} sets; SAT there does not by itself give SAT in the full F_R. It does.

Fine print (`b2_xpairs.py`): among the sets {0, x, R, R+1} ∪ {c, c+1}, no single x forbids j 2 j; the pairs that do are (1,5) and
(4,5) at rung 3, only (1,7) at rung 4; on the six F6 shapes alone, only (1,5). As the pre-registration outcome says.

Remarks for the record: systems (ii) and (iii) are the *same* set of 6-sets (every set of (ii) outside F_R contains R+1), so the table
has four independent rows, and "prediction (iii) same as (ii)" was true by definition. System (iv) adds exactly **one** 6-set to F_R,
{0, R+1, …, R+5}; "window-only relations do nothing" rests on that one set.

## B3. Window law ⇔ two registers: PROVED

Let j ≥ 1, g₁ … g_n any integers, d_t = 2g_t − (j+1), and D(a, b) = d_a + … + d_b for a window [a, b] of length k = b − a + 1 and sum W,
so D = 2W − (j+1)k.

*Step 1.* 2L_j(k) − (j+1)k equals 2(j−1) for even k (L_j(2m) = (j+1)m + j − 1) and j − 1 for odd k (L_j(2m+1) = (j+1)m + j). So
"W ≤ L_j(k)" is "D ≤ j − 1" for odd windows and "D ≤ 2(j−1)" for even windows.

*Step 2.* Define O_t = max of D(a, t) over the odd-length windows ending at t, E_t = max over the even-length (non-empty) windows
ending at t, with max ∅ = −∞. **Initial values O₀ = E₀ = −∞.** An odd window ending at t is [t, t] or an even window ending at t − 1
extended by t; an even window ending at t is an odd window ending at t − 1 extended by t. Hence

  O_t = max(0, E_{t−1}) + d_t,  E_t = O_{t−1} + d_t,

which is the stated recursion O′ = max(0, E) + 2g − (j+1), E′ = O + 2g − (j+1). By induction on t the recursion started at (−∞, −∞)
computes exactly these maxima.

*Step 3.* By steps 1 and 2: every window obeys the law ⇔ O_t ≤ j − 1 and E_t ≤ 2(j−1) for every t. ∎

Remarks. The letters need not lie in [−j, j]; any integers (or reals) will do. The variant used in P295 (E clipped at 0, i.e. the
empty window counted: E₀ = 0, O′ = E + d, E′ = max(0, O + d)) is equivalent because only max(0, E) is ever used and 0 ≤ 2(j−1).
`p294b_automaton.py` uses −10⁹ for −∞, which is the same. Mechanical cross-check, `b3_registers.py` (a): 5,773,705 words
exhaustively, both forms, 0 mismatches.

**No finite window length generates the law — proved for every j ≥ 2 and every m.** Put a = j − 1 > 0; the letter j has d = a, the
letter 1 has d = −a. The word u_r = j j (1 j)^r j (r ≥ 1, length 2r + 3) has d-sequence a, a, (−a, a)^r, a. A proper window misses the
first or the last letter. If it contains neither the first two nor the last two positions together, it is alternating: D ∈ {−a, 0, a},
with ±a only for odd length. If it starts at position 1 its D is a, 2a, a, 2a, … for lengths 1, 2, 3, 4, …: a for odd, 2a for even
length; symmetrically if it ends at the last position. So every proper window is legal (tight). The whole word has odd length and
D = 3a > a: its sum is L_j(2r+3) + (j − 1). Hence u_r lies in W_m for every m ≤ 2r + 2 and violates the law: no m suffices.

*First failure.* For odd m, a window of length m + 1 is a window of length m plus one letter, D ≤ a + a = 2a: legal. So W_m = W_{m+1}
for odd m, the first possible failure is at length m + 2, where D ≤ a + 2a = 3a, i.e. excess ≤ j − 1, attained by u_{(m−1)/2} (by
j j j for m = 1). This is the record's "first at length m+2 (odd m; even m behaves like m−1), each time by exactly j−1", now for all
j ≥ 2 and all m, not only j ≤ 5, m ≤ 7. The explicit words of the record (j j 1 j j = 4j + 1 > 3j + 2; j j 1 j 1 j j = 5j + 2 >
4j + 3) are u₁, u₂. Cross-checks: `b3_registers.py` (b) u_r for j = 2..8, r = 1..10; (c) exhaustive DP, j = 2, 3, 4, m = 1..7: first
failure at k = 3, 3, 5, 5, 7, 7, 9 with excess j − 1.

Since every proper factor of u_r is legal, the u_r are minimal forbidden words of unbounded length: the law is not defined by any
finite set of forbidden factors either. The record's "consequence for the proof" stands.

## B4. Rung-2 potential: CONFIRMED WITH FIXES

**Chain.** Rebuilt without SAT and without package code (`b4_chain.py`, 15 s): 3,840 six-point chirotopes (120 per sign class on
{0..4}); for each τ, all τ′ with the same five signs and all 2¹⁰ sign vectors on the sets {a,b,J,K} tested against the 75 relations
through {J,K}: **3,486,720** seven-point chirotopes, **460,800** compatible pairs (every pair extends), **1,843,200** entries on 7,680
states, weights −2..2, in- and out-degree 240 everywhere. Then I ran the package's `p295_registers.py` (which rebuilds the chain by
SAT via `p247_chain.py`) and compared its `p247_chain.pkl` with mine (`b4_compare_chain.py`): same 3,840 states, same 1,843,200 keys,
**0 entries with a different weight**.

**Free-start maxima.** 2, 4, 5, 7, 8, 10, 11, 13 for k = 1..8, and = L₂(k) for every k ≤ 30 (`b4.log` §1).

**Registers** (computed twice: maxima over explicit paths of length ≤ 60, and least fixpoint; they agree):

| | A = (−3, 0) | B = (−1, 0) | C = (1, 0) | D = (1, 2) |
|---|---|---|---|---|
| forward | 688 | 4,516 | 2,284 | 192 |
| backward | 688 | 4,516 | 2,284 | 192 |

**Joint table** (rows forward, columns backward A, B, C, D): A: 0, 106, 506, 76; B: 106, 2736, 1558, 116; C: 506, 1558, 220, 0;
D: 76, 116, 0, 0. The combinations the law allows (odd total O_f + E_b, E_f + O_b ≤ 1; even total O_f + O_b, E_f + E_b ≤ 2) are all 13
except (C,D), (D,C), (D,D); all are realised except (A,A); none of the three forbidden ones occurs. The backward pair is not a
function of the forward pair. 21 forward and 21 backward profile classes (n = 0..12), each inside one register fibre. All as recorded.

**The seven-sign labelling is a valid potential on every transition.** Checked without relying on any fixpoint for validity
(`b4_registers.py` §5, `b4_labels.py`): the labelling is computed, then the definition is tested on all 1,843,200 entries:
O ≤ 1, 0 ≤ E ≤ 2, O(t) ≥ E(s) + 2w − 3 and E(t) ≥ O(s) + 2w − 3. **True.** All 128 sign patterns occur; label counts **61 C, 39 B,
25 D, 3 A**; minimum slack 0 (tight). Fix for the record: this is the *least* seven-sign potential. It is not the only one: the
greatest has 61 C, 42 D, 25 B, and the two differ on 33 patterns. (The fibre-wise maximum of the forward registers is *not* a
potential; the least potential lies strictly above it on some patterns.)

**A valid potential proves the rung-2 middle law for every window length, with free left context.** Let (O, E) be defined on states
with O ≤ 1, 0 ≤ E ≤ 2 and the two inequalities on every entry. Take any k consecutive columns c ≥ 6 of a model of R(V) (hence of any
all-GP model), with nothing assumed to the left. By the chain's exactness (Addendum 21, reviewed) the model gives states
s₀, s₁, …, s_k with s_{i−1} → s_i an entry whose weight w_i is at least the gain of the i-th column (the weight is the maximum over
the extensions and the free signs). Put D_i = Σ_{t ≤ i} (2w_t − 3). Claim: D_i ≤ E(s_i) for even i and D_i ≤ O(s_i) for odd i.
i = 0: D₀ = 0 ≤ E(s₀), because E ≥ 0 — this is where free left context enters: any state may start a window. Step: for odd i,
D_i = D_{i−1} + 2w_i − 3 ≤ E(s_{i−1}) + 2w_i − 3 ≤ O(s_i); for even i the same with O and E exchanged. So D_k ≤ 1 (k odd) or ≤ 2
(k even), i.e. total gain ≤ (3k+1)/2 = L₂(k) for odd k and ≤ 3k/2 + 1 = L₂(k) for even k. ∎ If the potential is a function of
seven signs of the state, the hypothesis is one inequality per pair of labels — but each still quantifies over all seven-point
chirotopes of the transition (35 signs), not over seven signs.

Fix for the record: the potential proves the *middle law* L₂(k). Rung 2 itself (Theorem 21.4, 3b − 3) also needs the start columns
3–5 (the chain's start vector); "Rung 2 is a two-register potential argument" in the title should read "the rung-2 middle law".

**Minimality.**
*The interval test is necessary.* The valid labellings (integer pairs on the 7,680 states with the bounds and inequalities) are
closed under pointwise max and pointwise min, so there is a least one P₋ and a greatest one P₊. P₋ is the forward register pair
(every valid labelling dominates it by the induction above; and it is valid). If p is a potential defined on S-patterns, then
p∘pattern is a valid labelling, so P₋ ≤ p∘pattern ≤ P₊ pointwise, and since it is constant on each S-fibre,
max over the fibre of P₋ ≤ min over the fibre of P₊, in both coordinates. That is the interval test. The script also rounds P₊ to
"O odd, E even"; this is legitimate: if (O, E) is valid then so is (largest odd ≤ O, largest even ≤ E), because every E(s) + 2w − 3
with E(s) even is odd (and likewise for the other inequality), and the rounded potential is still a function of the pattern. ∎ (I ran
the test with and without the rounding: P₊ is the same, counts (−1,0): 192, (1,0): 2,284, (1,2): 5,204.)
*Result* (`b4.log` §7): 0 sets pass for |S| ≤ 5; exactly **one** set passes at |S| = 6, the core {χ(012J), χ(023J), χ(034J),
χ(045J), χ(0234), χ(234J)}.
*The core has no potential:* its least labelling exceeds the bound, with an explicit refutation: 7 real transitions, consecutive ones
agreeing on the six signs (not as states), gains **2, 2, 1, 2, 1, 2, 2**; from E ≥ 0 they force O ≥ 3 > 1. (This is the P294 word
j j 1 j 1 j j at j = 2. It is a runaway chain, not literally a "positive cycle" as the record says.) The package's window CEGAR
returns the same chain, and each of its 7 windows is realisable in my encoder (`b5_cegar.log`).
So no set of ≤ 6 signs carries a potential and **seven is the minimum**. Sharper than the record:
- 10 seven-sets pass the interval test (the core plus any one further sign); **exactly one has a potential**, the record's (with
  χ(024J)). The seven-sign set is unique.
- Removing any one core sign from the full 16-sign state destroys every potential, and removing any other single sign does not. So
  **every** sign set with a potential contains the core — this proves what the record observed on 12 random greedy runs.
- Record item 5 ("no set of ≤ 7 signs determines the forward pair") is true and far from sharp: **no proper subset** of the 16 signs
  determines it.

**Structural fact.** The 4-subsets of {0,2,3,4,J} are 0234, 023J, 024J, 034J, 234J; with χ(012J) and χ(045J) these are the seven
signs. Confirmed (a set identity).

Reproducibility: `p295_registers.py` as shipped prints the free-start maxima, the joint table, "7-sign potential exists", "6-sign
core alone" and the interval test for |S| ≤ 6 (all reproduced when I ran it, `pkg_p295_registers_run.log`). It does not compute the
label counts, the profile classes, item 5, or the greedy runs, and their code is not in its comments, contrary to the record.

## B5. Rung-3 law in F_R + the two 6-sets: CONFIRMED; the CEGAR certificate is sound

Own encoder (`b5_rung3_law.py`, `b5.log`), R = 6, F_R = every 6-subset of {0..6} ∪ {c, c+1}, plus {0,1,6,7,c,c+1} and
{0,5,6,7,c,c+1} per column, columns 8..8+k−1, V = 9 + k:

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L₃(k) | 3 | 6 | 7 | 10 | 11 | 14 | 15 | 18 | 19 | 22 | 23 | 26 | 27 | 30 | 31 | 34 |
| gain ≥ L | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT | SAT |
| gain ≥ L+1 | — | — | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT |

(k = 1, 2: L = j·k is the trivial maximum.) So L₃(k) holds and is attained for k ≤ 7, holds for k = 8..11 — as claimed — and is in
fact **attained for every k ≤ 16** in this relaxation. Extras: the same with only the A₄ + {c,c+1} part of F_R (k ≤ 9); with only one
of the two sets the odd values go back to L + 1 (k = 3, 5, 7); the same two-set law at rung 4 (k ≤ 8, tight) and rung 5 (k ≤ 6, tight).

**Soundness of "NO POTENTIAL"** (`p296_lib.cegar`). Claim certified: there is no function of the S-pattern with O ≤ j−1,
0 ≤ E ≤ 2(j−1), O(t) ≥ E(s) + 2w − (j+1), E(t) ≥ O(s) + 2w − (j+1) on every window. Argument: every sampled edge
(pattern at J, pattern at K, w) comes from a SAT model of the one-window clauses, with w the gain recomputed from the signs, so it is
a constraint every S-potential must satisfy. The loop computes the least labelling satisfying the sampled constraints from the
start values (O, E) = (−100, 0). E ≥ 0 is part of the definition; O ≥ −100 loses nothing (O(t) ≥ 2w − (j+1) ≥ −5j − 1 at every
pattern that is the target of a window, and raising O to −100 elsewhere only adds constraints E(t) ≥ −100 + …, which are void).
The least labelling is a pointwise lower bound for every S-potential, so if it exceeds a bound, none exists. **Sound.** It is a
certificate of non-existence only for two-register potentials of this exact form on this window system. Two cautions: (a) the
returned `path` is reconstructed from predecessor pointers that can be overwritten; it is a diagnostic, the certificate is the
fixpoint. In the four runs I checked the returned chain is itself a complete certificate (below). (b) `p295_registers.py`'s
`quotient_potential` returns None also when 60 sweeps do not converge; for the core the bound is really exceeded (my own run).
"VALID" is sound too: the SAT query ranges over all pairs of label values including the default label of unseen patterns, and a
round with no violating window means the current labelling (default elsewhere) satisfies the definition on every window; it rests
on the solver's UNSAT answers.

Independent check of the certificates (`b5_cegar_check.py`: package CEGAR run as shipped; every window of the returned chain
re-realised with my encoder under the stated relation system with gain ≥ w; gluing checked; chain replayed from E ≥ 0):

| case | package result | chain (gains) | forced | verified |
|---|---|---|---|---|
| rung 2, seven signs | VALID, labels 61 C / 39 B / 25 D / 3 A | — | — | matches my chain computation |
| rung 2, six-sign core | NO POTENTIAL | 2, 2, 1, 2, 1, 2, 2 | O ≥ 3 > 1 | yes |
| rung 3, S9 | NO POTENTIAL (2 rounds) | 3, 2, 3 | O ≥ 4 > 2 | yes |
| rung 3, S9, F_R without the two sets | NO POTENTIAL | 3, 2, 3 | O ≥ 4 > 2 | yes ("as it must": 3 2 3 is realised in F_R) |
| rung 3, 33 signs | NO POTENTIAL (11 rounds, 29,489 patterns) | 3, 3, 2 | O ≥ 4 > 2 | yes |
| rung 3, 37 signs (set A) | **UNDECIDED** after 30 rounds, 112,237 sampled windows, 91,512 patterns (1,586 s) | — | — | the record's NO POTENTIAL is **not reproduced** |

**Strength of the record's statements.** S9: right. 33 signs: right (reproduced). 37 signs: the record says "certificate found once;
later runs … reached 48,000 patterns without re-finding it". A found certificate is conclusive if it exists as an object, but this
one was not saved and has not been reproduced; until it is, the honest status is "no potential reported once, not reproducible so
far", and it should be listed with the undecided cases rather than with the negative results. My run of the shipped library on the same 37 signs reached 91,512 patterns — well past the 11,445 windows of the reported hit and the 48,000 patterns of the record's later runs — without a certificate. 71 signs and the full state:
"undecided" is right. Worth adding: for the full state a potential exists if and only if L₃(k) holds for every k in this relaxation
(the least labelling on full states is the forward register pair, and gluing on the full state gives genuine multi-column models),
so "undecided for the full state" is the same as "the law is open beyond the k checked". And a set without a potential has no
subset with one. The title's "no small sign-potential found yet" is the right strength.

## B6. Reading of the three records

`topdeg-rung-pattern-2026-12-08.md`
1. Title and the bold formula state the law as a fact ("with all GP relations, k consecutive columns … gain at most L_j(k)"). The
   evidence is a finite table: rung 2 k ≤ 5, rung 3 k ≤ 6, rung 4 k ≤ 5, rung 5 k ≤ 3, each at one V. It is a conjecture with that
   support (now: rung 3 k ≤ 9, rung 4 k ≤ 7, rung 5 k ≤ 5, rung 6 k = 3). For rung 2 only, the upper bound for all k follows from
   the reviewed chain plus the potential (B4).
2. V = J + k + 2 is used without comment; see B1, point 1.
3. F_R is three different clause sets across the scripts; see B1, point 2.
4. P293 table: (ii) ≡ (iii) as systems; (iv) is F_R plus one 6-set. See B2.
5. "The F3 lock families … and long-range families … are all ABOVE the all-GP law and so are artifacts of the relaxation": too
   strong. "Above the law" is arithmetic, but the law itself is checked only for small k, so for the long lock words (A3) the
   theorem is not implied by anything computed under all GP; and the lock theorem remains true for chirotopes (A3). "Artifacts"
   should be "features of the relaxation at short lengths; proved special cases of the conjectured law at long ones".
6. Tight-word census: reproduced. With letters 0..3 there are exactly 33 words of length 4–5 at the law with every window legal
   (3 + 30). I tested all 33 (the record: 31): 31 allowed, 2 forbidden, 23033 and 33032. 323 UNSAT, 313, 232, 331133 SAT; 33x32 SAT.
   **Missed by the census:** with negative letters there is a 34th such word, (3, 3, −1, 3, 3), and it is **forbidden**
   (`b6.log`: 33x33, 33(−3)33, 33(−2)33 SAT; 33(−1)33, 33033 UNSAT; both V). So "3 3 x 3 3 ⇒ x ≤ −2" and "3 3 x 3 2 ⇒ x ≤ −1": a
   second full pair one column after a full pair costs more than the window law says. "Almost the whole language" needs this.
7. "there is no 222-style short proof" — the evidence is a bounded search (cores, propagation skeletons with ≤ 2–3 splits): "none
   found". Not rechecked by me.
8. P294: "for every j = 2..5 and m ≤ 7" and "200,000 random words, 0 mismatches" can be replaced by the theorem of B3 (all j ≥ 2,
   all m; exact equivalence). The restriction of letters to [−j, j] is not needed.
9. "With the start deficit (j−1) + j(j+1)/2, L_j gives rung j's law": the arithmetic is right (L_j(2b) − (j−1) − j(j+1)/2 =
   (j+1)b − j(j+1)/2 = rung j's bound), but it is a reading, not a verified decomposition; no start statement was tested.
10. Arithmetic checked: L_j(2m) = (j+1)m + j − 1, L_j(2m+1) = (j+1)m + j, slope (j+1)/2, excess j − 1 (even) and (j−1)/2 (odd),
    4j + 1 > 3j + 2, 5j + 2 > 4j + 3. All correct. The record's remaining F_R entries (rung 4: 18, 20; rung 5: 16, 18, 22; rung 6:
    12, 14, 19, 21) are reproduced.
11. Header time "~09:50–13:30 PT" contradicts the clock note in the pre-registration file (real time ~10:20).

`topdeg-rung2-potential-2026-12-08.md`
12. "values exactly A–D (… 61 C, 39 B, 25 D, 3 A)": say "the least such labelling"; the potential is not unique (B4).
13. Title: "Rung 2 is a two-register potential argument" → the rung-2 *middle law* is (B4). "A hand proof of rung 2 = one
    transition lemma per label, seven signs in play" understates the transitions (35 signs each).
14. "whose merged chain has a positive cycle" → a runaway chain (7 windows); no cycle is exhibited.
15. Item 5 and the greedy sentence can be replaced by the two exact statements of B4 (no proper subset determines the registers;
    every valid set contains the core; the seven-set is unique).
16. "code reproduced in the script's comments where short; see README": it is not there (B4, last paragraph).

`topdeg-rung3-potential-search-2026-12-08.md`
17. Result 1 is right and can be strengthened (tight to k = 16).
18. 37 signs: see B5.
19. Add the equivalence "full-state potential ⇔ law for all k" (B5).

Package (both parts): 11 scripts in `B-computations/code` import `p241_243.py`, which imports the two modules that are not shipped
(`p238b_e2p`, `p240_cross_pairs`): `p291_rung4.py`, `p292_pairlaw.py`, `p292c_words.py`, `p292d_cores.py`, `p293_jj2.py`,
`p293b/c/d/f/g/j`; with `p293e/h/i`, which depend on them, 14 scripts fail at import as packaged. `p294*`, `p295_registers.py`, `p296_lawcheck.py`,
`p296_lib.py` run. The README's "check run before zipping" covered only scripts of the second kind.

---

# Items I could not complete

- B5: the 37-sign set A (full chirotope on {0,2,…,6,J} + χ(012J) + χ(067J)). I could neither reproduce the record's NO POTENTIAL nor
  decide the case: the shipped CEGAR was UNDECIDED at my time limit (30 rounds, 91,512 patterns, 26 min).
- B2/B6: the negative results of P293 on minimal relation cores (~470 relations over ~110 six-sets) and propagation skeletons were
  not recomputed (not asked; `p293j_skel.py` does not run as packaged).
- B4: the 12 random-order greedy runs (sizes 7, 8, 9, 10) cannot be reproduced (no code, no seeds); replaced by the exact statements
  in B4. The "8-sign / 9-sign exhaustive searches" mentioned in the record were not redone as such; the interval test for |S| ≤ 7
  and the potential test on the 10 passing seven-sets were.
- Extra, not asked: rung 4 at k = 9 in F_R + two sets was stopped unfinished.
- A6: `mirror` was not rerun (only `verify` was asked); its JSON and pickles were checked for consistency with the forward data.
- Part A, claims about `topdeg-rung3-F6-gap-2026-12-08.md`, `topdeg-rung3-lockshapes-2026-12-07.md` and the "> 60,000 anchor sign
  vectors": the files are not in the package, so these could only be flagged.

# Most likely ways something here could still be wrong

- Part A: not in the certificate (two encoders, byte-identical rerun). Upstream, as before: whether rows 1–6 at view 0 with these
  conventions is the object the rung programme needs.
- Part B: every number is a SAT result from one solver family (CaDiCaL via python-sat) on encodings by two authors; UNSAT answers
  were not proof-checked. The formula L_j(k) is an observation on 27 (j, k) pairs.

# Suggested next path

1. Fix the package (missing modules, the JSON-skip instruction, stray files), apply the corrected draft, create `referee/`,
   `CLAIMS.md`, `SHA256SUMS`; then Addendum 22 can go out with the qualified headline.
2. In the records: mark L_j(k) as a conjecture with its ranges; fix the F_R definition; add the forbidden word 3 3 (−1) 3 3; state
   the rung-2 results in the exact form of B4.
3. Mathematics: the uniform statement worth attacking first is still "three consecutive columns gain ≤ 2j + 1" (all GP), now with
   two precise handles — the two last-row 6-sets (B2) and, at rung 2, a potential on a *unique* seven-sign set containing a forced
   six-sign core (B4). A cheap next computation: whether the rung-3 analogue of the core test (which signs are indispensable for any
   potential in F_R + two sets) can be run on bounded windows, since "every valid set contains the core" was decidable at rung 2
   by six quotient computations.
