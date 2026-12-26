# REPORT B521: P832, one curve (2026-12-26, 06:50 to 07:05 UTC)
**Result: I could not break it. Every step was derived again by hand. Three small repairs, none touches a theorem for n >= 2. A better constant comes free.**

## (a) Verdicts
| statement | verdict |
|---|---|
| Lemma M+ (P829): G one graph, f up, g down, one convex arc per hub | CORRECT |
| Lemma 1 (A), (B) | CORRECT |
| Lemma 2; Lemma 2' and the reversal | CORRECT |
| Lemma 3 (10 runs) | CORRECT, not sharp: the same lemmas give 8 |
| General-position moves [R] | CORRECT AFTER REPAIR 1 (one case missing in the list) |
| Theorem 4, constant 27 | CORRECT (2*sqrt(180) = 26.84) |
| Theorem 5 | CORRECT AFTER REPAIR 2 (n = 1) |
| M3 with only B flat | CORRECT for strict faces; REPAIR 3 for edges that carry further points |
| "Order n^(3/2) is reached" (P825, helper 7, Theorem 1) | CORRECT |
| "Together with R84 every case of M3 with ONE planar set is settled" | NOT CHECKED (R84 not in my files) |

Riskiest points:
- Lemma 1 (A): p' may equal p; only f = p at a and a' and g = q at b are used, so it does not matter which other pieces are active.
- "At most 5 hubs": arcs of different hubs are disjoint and ordered, so r hubs with "a before b" give (ab)^r as a subsequence, hence 2r runs. Right.
- Walls: p - p* changes sign at most twice along a convex arc. Cells with a common edge form a simple planar graph: at most 3|P| pairs. Right.
- Theorem 5: siblings are separated also at step 1; each p and q is in exactly 2 configurations per step; Cauchy is used with the three separate sizes. Right.

## (b) Repairs
**1.** Old: "General position: all gradients different, no line {p=p'} equals or is parallel to a line {q=q'}, no crossing of two such lines on G, no corner of the f- or g-map on G."
New: "General position: all gradients different, no line {p=p'} equals or is parallel to a line {q=q'}, no crossing of two such lines on G, no corner of the f- or g-map on G, and G does not run along a wall."
Old: "Corners and crossings leave G when all h_x are shifted by one small number."
New: "Corners, crossings and wall pieces leave G when all h_x are shifted by one small number (max F_x is piecewise linear, so only finitely many shifts are bad)."

**2.** Old: "(PP): every family with |P|,|Q|,|X| <= n has at most C n^(3/2) log n members."
New: "(PP): for n >= 2 every family with |P|,|Q|,|X| <= n has at most C n^(3/2) log n members." (For n = 1 the bound is 0, but one member exists.)

**3.** P825 3.4 calls a member "a strict face"; the ledger says "edge". An edge can carry further points p1+p1' or b'.
Old (P832): "By P825 section 3.4 it goes over into (PP) with t_x = 1 + eps w1 > 0; one of two signs keeps at least half of the family."
New: "Leave out the points of B that are no corners of conv((P+P') u B) (they have no members) and stretch B a little about a relative inner point of this hull: B stays in one plane and every member becomes a strict face. Then by P825 section 3.4 it goes over into (PP) with t_x = 1 + eps w1 > 0; one of two signs keeps at least half of the family." (Proved by hand, not tested.)

**Optional gain.** Lemma 2 needs only its two b's on the right side of the crossing height, not the a's; Lemma 2' only its two a's. Checking all splits of a word then leaves at most **8** runs, so r <= 4 and the constant 27 becomes 2*sqrt(144) = **24**. Not needed for any theorem.

## (c) Coverage
- Derived again: everything marked CORRECT above, Lemma S, the sector separation, the P825 3.4 reduction and its picture 3.3, helper 7's Theorem 1.
- Only read: P829 Theorem K-aff, P830 sections 1, 2 and B349's repairs beyond the halving.
- Not reached: P822, R84, R104, the earlier readers' test table.

## (d) Tests (own programs)
| test | arithmetic | cases | failures | control |
|---|---|---|---|---|
| trace of G: one arc, monotone, walls at most twice per arc, 3P, Lemmas 1 to 3, at most 5 hubs | exact | 9,598 random configurations, 74,494 wall pairs, 4,535 points for Lemma 1 (A) | 0; random data are shallow (at most 4 runs) | b west of the wall: (A) fails 223 of 223 |
| built configurations with 6 runs | exact | 18 found; full check on 7 of them | 0; most hubs with "a before b": 3 | - |
| linear programs for long words, both orders of the two walls | floating | about 100,000 | 6 runs only as ababab (V east above) or bababa (W east above). Every 7-run word contains both, so 7 runs were never found; 22,782 runs tried them directly, with W east above | 5 runs are found exactly where the lemmas allow them |
| halving: 4*2^i configurations, each p, q twice, signs separable, rest | exact | 6,219 | 0 | - |
| M3 to (PP), eps = 10^-6 | exact | 2,341 configurations, 32,033 members | 0 lost | eps = 1/30: all members kept in only 185 of 1,056 |
| special position (small whole numbers), then a small move | exact | 405 configurations, 1,697 members | 0 lost | big move: members lost in 106 of 300 |

Strength: the linear programs are the strongest attack, and they support the page's GUESS that the true maximum is 6. That is not a proof. The final count itself is not tested by size.

## (e) Sentences that claim more than is proved
- The "ONE planar set is settled" sentence rests on R84; say "(R84, not read here)".
- Nothing else in the header or the plain-words part is too strong.
- Out of date elsewhere: the status lines of P829 and P830 still say "(PP) ... stay OPEN"; by P832 only its logarithm is open.

Programs: trace.py, lp.py, lp2.py, six.py, six2.py, long6.py, words.py, halv.py, m3.py, m3ctl.py, degen.py in /home/claude/bigreview/B521.
