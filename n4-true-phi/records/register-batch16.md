# Batch 16 cold review — outcome register (P406–P411, P413; 2026-12-12, 15:35 PT, Opus 5.5) — REVIEWED CONTEXT

This register wins over the P406–P411 and P413 records. The full referee report is `context/batch16-referee-REPORT.md`.

## 0. Headline
- **Nothing refuted.** The two items that matter most hold up.
- There are 13 errors (E1–E13): wording, counts, orientation and process. None changes a result.

## 1. PROVED (safe to build on)
- **The edge rule is a valid relaxation: Φ_true ≤ Φ_edge for every generic planar path.**
  - The referee gives a short direct planar proof (report §1): the nonnegative dependences of a 6-set form a pointed 3-cone, its extreme rays are the positive 4-subsets, adjacency is "share 3 labels", and a plane splits the cyclic rays into at most two arcs.
  - An independent geometric check (facet-normal angles from the Gale dual) agrees on 7,737 of 7,737 cycles.
  - So every Φ_edge upper bound is an upper bound on Φ_true.
- **Exact Φ_true on all 600 P407/P408 paths** was reproduced by an independent exact solver: 0 disagreements, and all paths generic. (T), J2 and J3 hold on all of them. On U > k², the minimum slack is 3, 5, 9 at k = 4, 5, 6.
- **Theorem C, k = 3–7:** x_v = U = Φ_true = k² at all 65 vertices.
- **Tight vertices:** V = 11 vertex 3, and **V = 9 vertex 4** (new; see E1), both with U = Φ_true = k².
- **K6 = 21.**
- **New exact values:**
  - **k = 7 game-2 path: Φ_true = 29 exactly.**
  - **k = 8 game-2 path: Φ_true ≤ 40**, exact (depth 13 excluded by 9,766 exact certificates), so Φ_true ∈ [36, 40].
  - On the same k = 8 path, **Φ_edge = 44** (own MILP solved to optimality; the incumbent was rechecked exactly). P410's dual bound was tight.
- **Φ_edge values** on 14 paths were reproduced by a different MILP formulation with the referee's own cycles. They are still floating point.
- **All P409 counterexamples** ((P1min), (AC), (P2end), (P2both)) are false as universal statements, decided exactly. L1's bookkeeping is right.
- **L2 and L3 are false** (P407 k4 #111; L3 also on P408 k4 #86 and k5 #93).
- **P411:** the convention check and the main conclusion hold (no linear identity among the window sums), in that linear form only.

## 2. Evidence only
- (E), (J) and R1\*; all search statistics; the Φ_edge values themselves (MILP); P411 beyond the linear form.
- The referee's own hunts:
  - **(J) at k = 4:** 126,141 moves scored by exact Φ_true; best slack 3.
  - **(E) at k = 5:** best Φ_edge = 25 = k², never with U > k².
- **Verdict on targets:** (E) is the better proof target, being purely a **chirotope** statement. (J) is a well-supported conjecture with a thin margin at k = 4 (J2 margin 1).
- **Advice:** before a proof attempt, run a chirotope-level kill test of (E) at k = 4, 5 (pseudoline mutations, realisable or not), to learn whether a proof must use realisability.

## 3. Errors E1–E13 (corrections were added to the records)
- E1 V = 9 map stored mirrored, vertex 4 tight; E2 P408 cites absent 11:16 prereg entries; E3 P408 penalty note unverifiable; E4 P409 (AC) test sets not run; E5 search409 not preregistered; E6 (P2end) fails on three search paths; E7 598 random paths; E8 P409 predictions unreported; E9 P410 "certifies" means MILP bounds; E10 P411 "vanishing" sums are artefacts; E11 adjacent positive 4-subsets share 3 labels; E12 "codimension-2 face" should be "face with 2k − 4 vertices"; E13 P409's failures are not on sparse paths.

## 4. What this changes
- (E) stands as the main target, now with a proof that it is a relaxation. Fable's P412 found the coarser (E_H) (crossing pairs only); P415 reproduced it; P416 (a kill test of (E_H)) is running and is not in this batch.
- Not yet reviewed: P412, P414, P415 (this batch), and P416.
