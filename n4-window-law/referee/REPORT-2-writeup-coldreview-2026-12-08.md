# Cold review 2 (write-up): Addendum 23, n4-window-law (2026-12-08)

Referee: Claude (Fable 5), fresh session, 2026-12-08 evening. Scope: the TEXT — README.md, CLAIMS.md, appendix-222.md — against
REPORT-1 (`referee/REPORT-1-certificates-coldreview-2026-12-08.md`), the Addendum 21 and 22 READMEs and the combined cold review
(items B1, B3, B5), with the named derivations redone by hand and the commands of §6 rerun from a clean unpack of
`addendum23-review-2026-12-08.zip`. The mathematics itself was reviewed in REPORT-1; nothing below re-opens its verdicts, and
nothing below refutes anything.

## Verdict table

| Part | Verdict | One line |
|---|---|---|
| §1 Setting | **CONFIRMED** | Conventions identical to Addendum 21 §1; five-sign sink characterization re-derived by hand; G_j well defined; F6 ⊆ G₃ checked; the checkers' `allowed()` implements exactly G_j |
| §2 (Lemma 23.1) | **CONFIRMED** | (a)–(d) re-derived by hand, pattern list complete (d non-decreasing 0/1), (d)'s "only A and B are disjoint" correct |
| §3.1 | **CONFIRMED** | All six sign readings re-derived with explicit permutation signs; B A parity remark correct |
| §3.2 | **CONFIRMED WITH FIXES** | All nine lines of chain (a) re-derived by hand and forced as printed; validity ranges exact (= REPORT-1's tables); log reproduced byte-identically. Fix 2: "the sign is not forced (checked for 2j ≤ 8)" has no shipped artifact — now verified in this review (8 SAT queries, all SAT) |
| §3.3 | **CONFIRMED WITH FIXES** | REPORT-1's Fix 1 (distance 2, both orders) present and correct; five planar relations re-derived by hand; case split covers every pair in both orders. Fix 1: the stated SAT range "2j = 4, …, 10" exceeds the shipped log (6, 8, 10); 2j = 4 now verified in this review |
| §3.4 | **CONFIRMED** | All eight WALK lines re-derived by hand; outputs = next period's inputs; iteration count and the b = p−1 degeneracy exact; block specifications in `p304_blocks.py` match the text verbatim; both logs reproduced byte-identically |
| Lemma 23.4 | **CONFIRMED** | REPORT-1's Fix 2 present as a stated lemma; the argument is sound (active sink rows ⊆ labels ∪ (labels−1), order-preserving relabelling preserves everything); the checked positions match the logs' first occurrences; the 2j+1 point addressed |
| §4 (Theorem 23.5) | **CONFIRMED** | All numbers verified from the shipped files (28 / 553 / 1,812 / 1,840 / 1,408 / 1–16 / 9 nested / 20 / 80, all complete); word list re-derived by my own brute force; family logic (T6 ⊇, T3 redundant) checked word by word; exactness syllogism sound; citations right |
| §5 | **CONFIRMED** | The four exclusions are correct; together with CLAIMS.md's list (realisability included) I find nothing a reader could wrongly infer |
| §6 | **CONFIRMED WITH FIXES** | SHA256SUMS: 143/143, covers every file; both checkers and all five code runs reproduce their logs byte-identically (wall-clock stamps aside); every import resolves (Addendum 22's packaging defect is absent). Fix 3: the argument lists of `p303_stepchains.py` / `p303_skeleton.py` / `p303_verify.py` are not given, and bare runs print nothing |
| CLAIMS.md | **CONFIRMED** | Each row matches the README and REPORT-1's verdicts, "fixes applied" is accurate, the Not-claimed list is complete |
| appendix-222.md | **CONFIRMED** | Conventions identical to README §0/§1; column-shift remark correct (c ≥ 6 = 2j+2 at j = 2, labels 0–5 only); A2 re-derived by hand as a spot check; `p288_proof222.log` reproduced byte-identically |

**Overall: CONFIRMED WITH FIXES** — three write-up/packaging fixes, no mathematical error, no claim beyond the evidence once the
three pointers below are repaired (two of the three claims were true but unsupported by the shipped files; both are now verified).

---

## 1. REPORT-1's two fixes (prompt item 1)

**Fix 1 of REPORT-1 (distance-2 case).** Present in §3.3, first paragraph, both orders. Re-derived: in A B, step (a) at i is valid
for every even i ≤ 2j−2, and i′ = i+2 ≤ 2j gives i ≤ 2j−2, so the step always applies; [i+2, c₃] = + against [i′, c₃] = − is a
contradiction on the same sign. In B A, step (b) at i′ is valid for every odd i′ ≥ 3, and i′ = i+2 ≥ 3 always holds. So the
distance-2 case covers *all* its pairs, including (2j−2, 2j) in A B and (1, 3) in B A — exactly the two pairs REPORT-1 found
uncovered. With it, the case split of §3.3/§3.4 covers every pair in both orders:
A B (even i < i′): i′ = i+2 (one step); i+4 ≤ i′ ≤ 2j−2 (planar); i′ = 2j, i ≤ 2j−4 (blocks).
B A (odd i < i′): i′ = i+2 (one step); i ≥ 3, i′ ≥ i+4 (planar); i = 1, i′ ≥ 5 (mirrored blocks). Complete.

**Fix 2 of REPORT-1 (transfer lemma).** Present as Lemma 23.4, in the form REPORT-1 asked for: the block as a propagation problem,
inert sink signs discarded, the invariance under order-preserving relabelling, the order-type list with the position at which each
was checked, and the 2j+1 point (only BOTTOM's last-row set, in G_j at every j). The checked positions match the shipped logs'
first occurrences: WALK b = x first at 2j = 8 (pair (2,8), x = [4]), b < x first at 2j = 10 (pair (2,10), x = [4,6]); BOTTOM
b = p−1 at 2j = 6 (135 relations), b < p−1 at 2j = 8 (180 relations); TOP (285) and PLUS (45) at every 2j ≥ 6. The reviewer's
fingerprint computation is cited with its range (2j = 6…20) and file names, correctly.

Nothing REPORT-1 did not confirm is stated as proved, with two evidence-pointer exceptions (required fixes 1 and 2 below): both
claims are *true* — I verified each in this review — but the shipped files did not support them as cited.

## 2. Hand re-derivations (prompt item 3)

All signs below were computed from the conventions of §1 (χ alternating via the sorting permutation; positive sink (i, c):
χ(0,i,i+1,c) = +, χ(0,i,i+1,c+1) = −, χ(i,i+1,c,c+1) = +, χ(0,i+1,c,c+1) = −, χ(0,i,c,c+1) = +). The five-sign characterization
itself was re-derived from Addendum 21 §1's definition (inversion counts 0, 1, 2, 3 for the four 0-replacements) and agrees with
REPORT-1 §1 and appendix §0.

**Lemma 23.1.** (a) sink (r,c) forces χ(0,r+1,c,c+1) = −, sink (r+1,c) forces it = + ✓. (b) column c forces χ(0,r,r+1,c+1) = −,
column c+1 forces it = + ✓. (c) d_t = r_t − (2t−1): d_1 ≥ 0, d_{t+1} ≥ d_t from r_{t+1} ≥ r_t + 2, d_j ≤ 1 — a non-decreasing 0/1
sequence, j+1 patterns, rows 1, 3, …, 2g−1, 2g+2, …, 2j ✓ complete. (d) a pattern with g ≥ 1 contains row 1, so its disjoint
partner is A; disjoint from A (all even rows) forces all odd rows, i.e. B ✓.

**Lemma 23.3 ⇒ Theorem 23.2.** For consecutive positive sinks i < i′ of c₂ (non-adjacent by 23.1(a), so i < i+1 ≤ i′−1 < i′) the
negative sink lies strictly between them; distinct consecutive pairs give disjoint open intervals; #pos ≤ #neg + 1, g(c₂) ≤ 1 ✓.
The consequence for chirotopes and real maps follows from G_j ⊆ all GP ✓.

**The chain of step (a) as printed in §3.2** — every line re-derived with explicit inversion counts (order A B, i even, m = i+1,
assumption χ(0,i+2,c₂,c₃) = +1):
1. (i,c₁) is no negative sink (c₁ full, row i ∉ B); its other four negative-sink signs hold — χ(0,i,m,c₁) = − (sink (i,c₀)),
   χ(0,i,m,c₂) = + (sink (i,c₂)), χ(0,m,c₁,c₂) = + (sink (m,c₁)), χ(0,i,c₁,c₂) = − (sink (i−1,c₁), i−1 ≥ 1) — so
   χ(i,m,c₁,c₂) = +1 ✓.
2. σ={m,c₂} on (0,i,i+2,c₁): T1 = χ(0,i,m,c₂)·χ(m,i+2,c₁,c₂) = +, T2 = −(−χ(0,m,i+2,c₂))(−χ(i,m,c₁,c₂)) = + (sink (m,c₁),
   line 1); T3 = (−χ(0,m,c₁,c₂))(−χ(i,m,i+2,c₂)) must be −: χ(i,m,i+2,c₂) = −1 ✓.
3. σ={m,c₁} on (0,i,i+2,c₂): T1 = (−1)(−χ(m,i+2,c₁,c₂)) = +, T2 = −(−χ(0,m,i+2,c₁))(χ(i,m,c₁,c₂)) = +; T3 = −:
   χ(i,m,i+2,c₁) = +1 ✓.
4. σ={m,c₁} on (0,i,i+2,c₀): T2 = −(−1)(−χ(i,m,c₀,c₁)) = −, T3 = (−χ(0,m,c₀,c₁))(−χ(i,m,i+2,c₁)) = −; T1 = + forces
   χ(m,i+2,c₀,c₁) = −1 ✓.
5. σ={m,c₂} on (0,i,i+2,c₃): T2 = −(+1)(χ(i,m,c₂,c₃)) = −, T3 = (χ(0,m,c₂,c₃))(−χ(i,m,i+2,c₂)) = −; T1 = + forces
   χ(m,i+2,c₂,c₃) = −1 ✓.
6. (m,c₂) no negative sink (hypothesis); four of its five negative-sink signs hold — χ(0,m,i+2,c₂) = −, χ(m,i+2,c₂,c₃) = −
   (line 5), χ(0,i+2,c₂,c₃) = + (the assumption), χ(0,m,c₂,c₃) = − — so χ(0,m,i+2,c₃) = −1 ✓.
7. (m,c₀) no negative sink (c₀ full); four hold — χ(0,m,i+2,c₁) = +, χ(m,i+2,c₀,c₁) = − (line 4), χ(0,i+2,c₀,c₁) = +
   (sink (i+2,c₀), needs i ≤ 2j−2), χ(0,m,c₀,c₁) = − — so χ(0,m,i+2,c₀) = +1 ✓.
8. σ={0,m} on (i,i+2,c₂,c₃): T2 = −(−χ(0,i,m,c₂))(χ(0,m,i+2,c₃)) = −, T3 = (−χ(0,i,m,c₃))(χ(0,m,i+2,c₂)) = −; T1 =
   (−χ(0,i,m,i+2))(χ(0,m,c₂,c₃)) = + forces χ(0,i,m,i+2) = +1 ✓.
9. σ={0,m} on (i,i+2,c₀,c₁): T1 = (−χ(0,i,m,i+2))(χ(0,m,c₀,c₁)) = +, T2 = χ(0,i,m,c₀)·χ(0,m,i+2,c₁) = +,
   T3 = (−χ(0,i,m,c₁))(χ(0,m,i+2,c₀)) = + — all three equal: contradiction ✓.
The full-column sink facts used are rows i−1, i, i+1, i+2 only, so the stated validity ranges are exactly right: A B needs
i−1 ≥ 1 (always) and the (i+2, c₀) sink (i ≤ 2j−2); B A needs i ≥ 3 (sink (i−1, c₁ = A)) and i ≤ 2j−3 (sink (i+2, c₀ = B)).
This matches §3.2's ranges and REPORT-1's step tables; and since each line is forced symbolically in i and j, the printed chain is
itself a proof at every position and rung — the machine checks corroborate it. "Six relations" is correct: σ ∈ {{m,c₁}, {m,c₂},
{0,m}}, two 4-sets each, inside the three 6-sets {0, i, m, i+2} ∪ {c, c+1}, c = c₀, c₁, c₂, all in G_j.

**The five planar relations in §3.3** (σ = {0,c₂}, [x,y] = χ(0,c₂,x,y)) — sign tables recomputed from the sinks; all knowns as
printed ([a,c₁] = [b,c₁] = [q,c₁] = − from the sinks at a−1, a+1, q−1 of c₁; [p,c₁] = +; [a,a+1] = +, [a+1,b] = −, [p,q] = −;
[a,c₃] = −, [a+1,c₃] = +, [q,c₃] = −; steps (a), (b): [b,c₃] = +, [p,c₃] = −):
1. (a,a+1,b,c₃): +, −[a,b], + ⇒ [a,b] = + ✓.
2. [b,q] = +: (a,b,q,c₁): −, +[a,q], − ⇒ [a,q] = +; then (a,b,q,c₃): −, −, − ⊥ ✓.
3. [b,q] = −: (b,p,q,c₁): −[b,p], +, + ⇒ [b,p] = +; then (b,p,q,c₃): −, −, − ⊥ ✓.
The five 6-sets are {0,a,a+1,b,c₂,c₃}, {0,a,b,q,c₁,c₂}, {0,a,b,q,c₂,c₃}, {0,b,p,q,c₁,c₂}, {0,b,p,q,c₂,c₃} — four row labels ≤ 2j
plus one column pair each, all in G_j ✓. The argument is uniform in a < b < p < q ("the distance does not enter" ✓); steps (a)
at a and (b) at q are valid on the case's range (a ≤ 2j−4, 6 ≤ q ≤ 2j−2) ✓; B A needs a ≥ 3 for the sink at a−1 ≥ 2, as stated ✓.

**The eight-line WALK period in §3.4** — every line re-derived (inputs χ(x,m,c₁,c₂) = +1, χ(b,m,c₁,c₂) = +1, m = x+1; sinks used:
(x,c₀), (x+2,c₀), (m,c₁), (x+3,c₁), (b−1,c₁), all existing for even x with b ≤ x ≤ 2j−4):
1. σ={m,c₁} on (0,x,x+2,c₂): T1 = χ(0,x,m,c₁)·(−χ(m,x+2,c₁,c₂)) = +, T2 = −(−χ(0,m,x+2,c₁))(χ(x,m,c₁,c₂)) = + (input 1);
   T3 = χ(0,m,c₁,c₂)·(−χ(x,m,x+2,c₁)) = − ⇒ χ(x,m,x+2,c₁) = +1 ✓.
2. σ={m,c₁} on (0,x,x+2,c₀): T2 = −(+1)(−χ(x,m,c₀,c₁)) = −, T3 = (−χ(0,m,c₀,c₁))(−χ(x,m,x+2,c₁)) = −; T1 = + forces
   χ(m,x+2,c₀,c₁) = −1 ✓.
3. (m,c₀) no negative sink: χ(0,m,x+2,c₁) = +, line 2, χ(0,x+2,c₀,c₁) = + (sink (x+2,c₀)), χ(0,m,c₀,c₁) = − ⇒
   χ(0,m,x+2,c₀) = +1 ✓.
4. σ={0,x+2} on (m,x+3,c₀,c₁): T2 = −(−χ(0,m,x+2,c₀))(χ(0,x+2,x+3,c₁)) = −, T3 = (−χ(0,m,x+2,c₁))(χ(0,x+2,x+3,c₀)) = −;
   T1 = (−χ(0,m,x+2,x+3))(+1) = + ⇒ χ(0,m,x+2,x+3) = −1 ✓.
5. σ={0,x+2} on (m,x+3,c₁,c₂): T1 = (+1)·χ(0,x+2,c₁,c₂) = −, T3 = (−χ(0,m,x+2,c₂))(−1) = −; T2 = +χ(0,x+2,x+3,c₂) = + ⇒
   χ(0,x+2,x+3,c₂) = +1 ✓.
6. (x+2,c₁) no negative sink (x+2 even ∉ B, c₁ full): the other four negative-sink signs hold — χ(0,x+2,x+3,c₁) = − (sink
   (x+2,c₀)), χ(0,x+2,x+3,c₂) = + (line 5), χ(0,x+3,c₁,c₂) = + (sink (x+3,c₁)), χ(0,x+2,c₁,c₂) = − (sink (m,c₁)) ⇒
   χ(x+2,x+3,c₁,c₂) = +1 ✓ — output 1.
7. σ={c₁,c₂} on (0,b,m,x+2): T1 = χ(0,b,c₁,c₂)·χ(m,x+2,c₁,c₂) = − (sink (b−1,c₁)), T3 = χ(0,x+2,c₁,c₂)·χ(b,m,c₁,c₂) = −
   (input 2); T2 = −χ(0,m,c₁,c₂)·χ(b,x+2,c₁,c₂) = + ⇒ χ(b,x+2,c₁,c₂) = −1 ✓.
8. σ={c₁,c₂} on (0,b,x+2,x+3): T1 = (−1)(+1) = − (line 6), T3 = χ(0,x+3,c₁,c₂)·χ(b,x+2,c₁,c₂) = − (sink (x+3,c₁), line 7);
   T2 = +χ(b,x+3,c₁,c₂) = + ⇒ χ(b,x+3,c₁,c₂) = +1 ✓ — output 2.
The outputs are exactly the inputs at x′ = x + 2 ✓; the count (2j−4−b)/2 + 1 runs x over b, b+2, …, 2j−4 and ends at
χ(2j−2,2j−1,c₁,c₂) = χ(p−1,p,c₁,c₂) and χ(b,p,c₁,c₂) ✓; if b = p−1 the count is 0 and TOP's χ(b,b+1,c₁,c₂) = + is both ✓. The
period uses no column-2/3 fact and no assumption sign — "columns c₀, c₁ only" is accurate ✓.

**G_j and the sink conventions (prompt item 4).** G_j as defined in §1 = every 6-subset of {0,…,2j} ∪ {c,c+1} plus the two
last-row sets, per window column c. Every relation used anywhere in the text lies in it (chain, planar, WALK, BOTTOM's final
σ={0,q} on {p,q+1,c₂,c₃} inside {0,2j−1,2j,2j+1,c₂,c₃}, PLUS's two sets on {0,a,b,q}, appendix's {0,2,3,4,c,c+1} ⊂ G₂). The
checkers' `allowed()` implements exactly this definition (checked in source). The sink conventions match Addendum 21 §1 word for
word, and the written-out five signs are the correct sorted forms (inversions 0/1/2/3). F6's six shapes are 4-subsets of {0,…,6},
so F6 ⊆ G₃ as claimed. PLUS = "step 2 of §3.3" is consistent because TOP's output χ(0,a,b,c₂) = +1 is [a,b] = +, replacing §3.3's
relation 1, and step 2 uses step (a) only — so its label set {0,a,b,q} and the remark "uses only step (a)" are both exact.

**Lemma 23.4 soundness.** A sink sign's 4-set ({0,r,r+1,col}, {r,r+1,col,col′} or {0,r,col,col′}) occurs in a block relation or
clause only if its rows meet the labels, so active sink rows ⊆ labels ∪ (labels − 1) — the stated "labels and their neighbouring
rows". An order-preserving relabelling fixing 0 with columns above rows sends sorted 4-tuples to sorted 4-tuples, hence preserves
permutation signs, relations and sink conditions. The label-set 6-sets stay in G_j at every position (four row labels + a column
pair; the single 2j+1 set is BOTTOM's pinned last-row set). Checked-position list verified against `logs/blocks_*.log` (above). ∎
holds.

## 3. Hypotheses, ranges and numbers (prompt item 2)

| Item | Finding |
|---|---|
| c ≥ 2j+2, V ≥ c+4 (Thm 23.2); window c₀ ≥ R+2, V ≥ c₀+k+1 | Correct: cell (R,c) needs c ≥ R+2; label c+3 resp. c₀+k needs the V bound ✓ |
| Step (a): A B even i ≤ 2j−2; B A odd 3 ≤ i ≤ 2j−3 | Exact (hand derivation above; = REPORT-1's tables; `p303_verify` step tables reproduce) |
| Step (b): A B even 4 ≤ i′ ≤ 2j−2; B A odd i′ ≥ 3 | Exact (same sources) |
| Case split 3.3/3.4 covers every pair, both orders | Yes — §1 of this report |
| Order types in 23.4 and checked positions | Match the logs: WALK b=x at 2j ≥ 8, b<x at 2j ≥ 10, BOTTOM b=p−1 at 2j ≥ 6, b<p−1 at 2j ≥ 8, TOP/PLUS everywhere; same mirrored ✓ |
| 20 configurations (k = 3) | 16 (g, free, g′) + 4 adjacent = 20 ✓ (checker wrapper: "20 configurations", 0 non-excluded) |
| 80 configurations (k = 5) | 3 × 16 (T6) + 4 × 8 (T3) = 80 ✓; 80 files, 80 completeness markers (counted); 48 suffice per REPORT-1 ✓ |
| Word list k = 5 | My own brute force (letters −6…3, sum ≥ 12, 3-windows ≤ 7): exactly the 9 printed words; each has full positions ⊇ {1,4}, {1,5} or {2,5} with the remaining three columns ≥ 6 (checked word by word) ✓ |
| 28 / 553 | Checker: "28 certificates, 553 relation uses in total, all accepted" ✓; forms: 26 A + 2 W, the W's exactly at (1, free, 2) and (2, free, 1), pair (2,5) ✓ |
| 1,812 / 1,408 / 1–16 / 9 nested / 1,840 | Counted from the shipped files: 1,812 statements; 1,408 without lemmas; 395 flat lemma chains of length 1–16 plus 9 tree statements (top-level chains ≤ 13) = 404 "the rest"; 1,840 = 28 + 1,812 ✓ |

## 4. Rerun of §6 from a clean unpack (prompt item 6)

Environment: Linux, Python 3, `pip install python-sat` (the only non-stdlib dependency used by anything named in §6 — verified by
an import scan of all of `code/` and `check/`; the missing-module defect of the Addendum 22 package is absent here: every
`import pNNN` resolves inside `code/`).

- `sha256sum -c SHA256SUMS`: **143/143 OK**, and the file covers **every** file of the package (both directions checked).
- `python3 p306_check2.py ../cert/three-columns/p306_certs_all_R6.json`: 0.1 s, output **identical** to
  `logs/check_three_columns.log`; ends "two full columns => the third column of the window has gain <= 1: CERTIFIED".
- `python3 p307_check.py ../cert/five-columns`: 8 s, output identical to `logs/check_five_columns.log` except wall-clock stamps
  ("[0s]" vs "[1s]"); "files 80 of 80, statements 1812 … gain at most 11: CERTIFIED".
- `python3 p303_stepchains.py 8:AB:4:a 8:AB:4:b 8:BA:3:a 8:BA:5:b` → **identical** to `logs/stepchains_R8.log` (arguments
  reconstructed from the log; see Fix 3).
- `python3 p303_skeleton.py 8:AB:2:6 10:AB:2:8 10:AB:4:8 10:BA:3:7 10:BA:3:9 10:BA:5:9` → **identical** to
  `logs/planar_skeleton.log`.
- `python3 p304_blocks.py 6 8 10 12` and `… mirror 6 8 10 12` → **identical** to `logs/blocks_AB.log` / `logs/blocks_BA.log`;
  every block True at every position, both orders (20 end pairs).
- `python3 p303_verify.py 6 8 10` (27 s) → log identical to `logs/gap_lemma_sat.log` modulo wall-clock stamps; the three JSONs
  equal the shipped `logs/p303_verify_R{6,8,10}.json`. **The shipped log does not contain 2j = 4** (Fix 1); my own run
  `p303_verify.py 4`: both orders UNSAT ((2,4) and (1,3)), by propagation alone — the claim is true.
- `python3 p288_proof222.py` → **identical** to `code/p288_proof222.log` (91 lines; the appendix's steps are its clauses).
- "The sign is not forced (checked for 2j ≤ 8)" (§3.2): not checked by any shipped artifact (`p303_verify` V3 shows only "not
  derived by direct propagation", which is weaker). My own check: for each failing position (A B (b) at i′ = 2 and 2j; B A (a)
  at i = 1 and 2j−1), assume the opposite of the would-be conclusion and solve in G_j with the two full columns and the sink at
  the step's row — **SAT in all 8 cases at 2j = 6 and 8**. The claim is true (Fix 2 adds the pointer).
- Block specifications in `p304_blocks.py` (label sets, fact rows, inputs, goals, the mirror map x ↦ 2j+2−x on labels with
  χ ↦ −χ and A ↔ B, mirrored blocks tested against the unmirrored system) match §3.4's text item for item.
- Not re-run: the generators (`p306_gen.py`, `p307_all/lazy/deep.py`) — they produce the certificates, which two independent
  checkers accept; and REPORT-1's own tools (their logs ship in `referee/review1-code/`).

## 5. Citations and exactness wording (prompt item 5)

- **"Attained under all GP … so they are the exact maxima both in G₃ and under all GP"** (§4). Logic sound: upper bounds proved
  in G₃ ⊇-transfer to all GP; witnesses under all GP ⊆-transfer to G₃. Sources right: the maxima 3, 6, 7, 10, 11, 14, 15, 18, 19
  for k = 1…9 are in the Addendum 22 README ("computed at first column 8 and V = 9 + k") and were reproduced by the combined
  review (B1, own encoder, SAT both directions); attainment in G₃ also by REPORT-1's own SAT (§2–3: 7 and 11 SAT, plus k = 4, 6).
  Computed, not proved — the README says "computed" ✓. One precision point (optional suggestion c): all-GP attainment is at
  c₀ = 8, V = 9 + k; in G₃ a witness extends to every admissible (c₀, V) because the remaining signs are unconstrained.
- **Remark on k ≥ 7** (§4): "the conjectured values L₃(k) … are the maxima in G₃ for every k ≤ 16 (… item B5)" — exactly B5's
  table (gain ≥ L SAT, ≥ L+1 UNSAT, k = 3…16, in F_R + the two 6-sets = G₃) ✓. "The same review proved that such a window law is
  not finitely generated: no finite set of forbidden words defines it (its §B3)" — B3 proves it for every j ≥ 2 and every m
  (the words u_r) ✓; and the inference "certificates for single windows, like those above, can never prove it for all k" is the
  correct reading (finitely many window bounds, as word constraints, do not imply the law at longer k). Citations right, wording
  accurate.
- **Rung 3 of the prefix law "verified only at V = 10, 12, 14, 16, 18 (Addendum 22)"** (§5): matches the Addendum 22 README's
  Not-claimed list, whose own sources are Addendum 21 (10, 12, 14) and the combined review's direct computation (16, 18) ✓.
- **Sink conventions vs `n4-prefix-law` §1**: identical (checked above) ✓. **F6 ⊆ G₃** vs the Addendum 22 README's shapes ✓.
- **CLAIMS.md**: every row matches the README; the Reviewed column's pointers (REPORT-1 §1/§2–3/§4/§5) are the right sections;
  "fixes applied: distance-2 case, transfer lemma stated" is accurate; the Not-claimed line adds realisability, which §4 also
  states ("Whether real maps attain them is not claimed").
- **appendix-222.md** (prompt item 7): conventions identical to the README (same five signs, same relation form, same example
  χ(3,8,4,9) = −χ(3,4,8,9)); "full = gain ≥ 2" then proving gain = 2 is fine (REPORT-1's cosmetic point); the column-shift remark
  is correct — the proof uses labels 0–5 and four column vertices only, so the order-preserving relabelling of Lemma 23.4 moves it
  from columns 7, 8, 9 to every first column c ≥ 6 = 2j+2 (V ≥ c+4 implicit from the theorem it instantiates). Spot re-derivation
  of A2 by hand (inversion counts written out) agrees; the known-signs lists for all six sinks in both cases agree with the
  five-sign rule; `p288_proof222.log` reproduces byte-identically.

## 6. What is not claimed (§5; prompt item 8)

The four exclusions are correct as stated, and with CLAIMS.md's additions (realisability; k ≥ 7; c₀ < 2j+2; "x j j"/"j x j"
beyond j = 3; j ≥ 4 words without two full columns) I find nothing a reader could wrongly infer. Two things a very careful reader
might want said, neither a gap: attainment of the k ≤ 6 values under all GP is at the computed (c₀, V) (suggestion c), and
"exact" never means attained by real maps — already stated in §4 and CLAIMS.md.

---

## Required fixes

1. **§3.3, last paragraph — the SAT range overstates the shipped log.** `logs/gap_lemma_sat.log` and the three JSONs cover
   2j = 6, 8, 10 only; "2j = 4" has no shipped artifact. (I ran `p303_verify.py 4`: both orders UNSAT, by propagation alone — the
   claim is true but unsupported.) Replace
   > These cases cover every pair. (The statement of Lemma 23.3 was also checked by SAT for every pair, both orders, 2j = 4, …, 10:
   > `code/p303_verify.py`, `logs/gap_lemma_sat.log`; the reviewer checked 2j ≤ 12.)

   by
   > These cases cover every pair. (The statement of Lemma 23.3 was also checked by SAT for every pair, both orders, 2j = 6, 8, 10:
   > `code/p303_verify.py`, `logs/gap_lemma_sat.log`; the first reviewer checked 2j ≤ 12, and the write-up review also 2j = 4.)

   Equally acceptable: re-run `python3 p303_verify.py 4 6 8 10`, ship the regenerated log and `p303_verify_R4.json`, and keep
   "2j = 4, …, 10".

2. **§3.2, last sentence — "not forced" has no shipped evidence.** `p303_verify` shows only that propagation does not derive the
   sign; "not forced" (the opposite sign is satisfiable) was checked nowhere in the package. It is true — verified in this review
   by 8 SAT queries (both failing positions, both orders, 2j = 6 and 8). Replace
   > Where a step fails (order A B: (b) at i′ = 2 and at i′ = 2j; order B A: (a) at i = 1 and at i = 2j−1) the sign is not forced
   > (checked for 2j ≤ 8), so the cases below avoid it.

   by
   > Where a step fails (order A B: (b) at i′ = 2 and at i′ = 2j; order B A: (a) at i = 1 and at i = 2j−1) the sign is not forced:
   > the opposite sign is satisfiable in G_j (checked by SAT at 2j = 6, 8 in the write-up review, `referee/REPORT-2-…`), so the
   > cases below avoid it.

3. **§6, the `code/` bullet — the commands that produced `logs/` are not given**, and `p303_stepchains.py` / `p303_skeleton.py` /
   `p303_verify.py` print nothing without arguments ("logs/ — outputs of the commands above" then has no commands to point to; I
   had to reconstruct the argument lists from the logs). Replace
   > `code/` — generators and the Theorem 23.2 checks (python-sat needed, `pip install python-sat`): `p303_stepchains.py`
   > (steps (a), (b)), `p303_skeleton.py` (planar skeleton), `p304_blocks.py` (blocks, `mirror` for order B A), `p303_verify.py`
   > (gap lemma by SAT), `p306_gen.py` (k = 3 certificates), `p307_all.py` / `p307_lazy.py` / `p307_deep.py` (k = 5 certificates,
   > resumable), helpers; run from `code/`. `appendix-222.md`'s proof is the unit-propagation log `code/p288_proof222.log` of
   > `code/p288_proof222.py`.

   by
   > `code/` — generators and the Theorem 23.2 checks (python-sat needed, `pip install python-sat`); run from `code/`. The logs in
   > `logs/` are the outputs of: `python3 p303_stepchains.py 8:AB:4:a 8:AB:4:b 8:BA:3:a 8:BA:5:b` (steps (a), (b));
   > `python3 p303_skeleton.py 8:AB:2:6 10:AB:2:8 10:AB:4:8 10:BA:3:7 10:BA:3:9 10:BA:5:9` (planar skeleton);
   > `python3 p304_blocks.py 6 8 10 12` and `python3 p304_blocks.py mirror 6 8 10 12` (blocks, both orders);
   > `python3 p303_verify.py 6 8 10` (gap lemma by SAT; also writes the three JSONs). `p306_gen.py` (k = 3 certificates) and
   > `p307_all.py` / `p307_lazy.py` / `p307_deep.py` (k = 5 certificates, resumable) are the generators; the other files are
   > helpers. `appendix-222.md`'s proof is the unit-propagation log `code/p288_proof222.log` of `python3 p288_proof222.py`.

## Optional wording suggestions (no obligation)

a. §4, "of which 1,408 need no lemma and the rest 1–16": the nine tree statements have up to 54 lemma *nodes* in total; "1–16"
   is right for the length of the top-level chain. Suggest "…and the rest a chain of 1–16 lemmas (nine of them with nested
   sub-lemmas)".
b. Lemma 23.4: after "same order type", half a sentence making explicit that at every position of an order type the labels'
   neighbouring rows lie inside {1, …, 2j} with the same parities (a ≥ 2, b+1 ≤ 2j−1, x+3 ≤ 2j−1), so the relabelling matches
   the active sink facts one for one. True and implicit now; cheap to say.
c. §4, exactness sentence: add "(attained at c₀ = 8, V = 9 + k; in G₃ a witness extends to every admissible c₀ and V, the
   remaining signs being unconstrained)".
d. §2: the pattern index g doubles as the gain function g(c) (a full column has gain j but pattern number g ∈ {0, …, j}); a
   different letter for the pattern number would spare the reader a double-take. The certificate file names would keep their
   digits either way.

## Proved vs computed

**Proved** (for every chirotope and real map, no finite check hiding, after fixes — which touch pointers, not proofs):
Lemma 23.1 (hand); Lemma 23.3 and Theorem 23.2 at every rung j ≥ 2 (hand for distance 2 and the planar case; machine-checked
blocks at one position per order type, carried by Lemma 23.4, whose statement and proof are in the text); the appendix's 222 at
rung 2 (hand). **Proved at rung 3 by finite, twice-checked proof objects:** L₃(3) ≤ 7, L₃(5) ≤ 11, hence the six bounds
3, 6, 7, 10, 11, 14 of Theorem 23.5.
**Computed only, and labelled so in the text:** attainment/exactness of the six values (SAT witnesses: all GP at k ≤ 9 per
Addendum 22 + combined review B1; G₃ at k ≤ 16 per B5); the "not forced" facts at the failing step positions; the gap-lemma SAT
cross-checks (2j ≤ 12); rung 3 of the prefix law at V ≤ 18; everything about k ≥ 7 (conjectural L₃). Realisability by real maps:
claimed nowhere.

**Files of this review:** my checks were run on a clean unpack (Python 3.13, python-sat 1.9.dev26); the two referee-written
checks not in the package are quoted in full in §4 above (the 8 "not forced" SAT queries; `p303_verify.py 4`), both built from
the package's own modules plus assumptions stated there.
