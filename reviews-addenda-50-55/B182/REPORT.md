# REPORT, reader B182: review of two items of B180 (Remark A+, the "leaning groups" example), 2026-12-24

## 1. Passed or failed
**PASSED for both items, each after a small repair.**
| claim | verdict | how checked |
|---|---|---|
| Remark A+ (Theorem A for R = C n top region, C convex, one crossing sign in C) | **correct after repair** (3.1): one sentence ("a dip cannot end where the arch stops") is false in the reading of the text; fixed in one line | derived again by hand |
| Leaning family: one crossing sign in the whole chart, all k2 > 0, R <= 5.1, Theta about 1000 n^2 | **correct**, EXACT | own exact program, n = 9, 16, 25, 36, 64, 100, 144 |
| Counts 27, 60, 110, 180, 425 (n = 9, 16, 25, 36, 64) | **correct** as lower bounds; my own families are at least as large: 31, 66, 123, 194, 431 (EXACT); with only "own group" triples the optimum is exactly 27 and 60 | own program; CP-SAT optimum for n = 9, 16 |
| Hand proof of at least n^(3/2)/8 - O(n) members | **correct after repair** (3.2): the shift of the ARCH caused by the tilt is not estimated, and "8 labels give different rows" needs the strip argument written out; both are fine | derived again + exact margins |
| Refutation of "members <= C n (log R + log Theta)" (G1 of 2b, as displayed) | **sound** (asymptotic, from the hand proof; not from the table). It refutes the displayed form only; G1 with further terms (e.g. of order n^(3/2)) is not touched | derived again |

## 2. Statements and status
- (A+) Let C be a convex polygon with sigma sides in the chart, such that every crossing of a P-wall and a P'-wall inside C has the same sign of w_Y - w_W. Put R = C n (open top region), and W n R = the points of W lying in R. Then Theorem A of 2b holds for R. PROVED (derivation below, UNREVIEWED as my own), after the repair.
- (E) Leaning family, f = 3, 4, 5, 6, 8, 10, 12 (n = f^2): all k2 > 0; every two points of P are anti-ordered (larger x2 iff smaller x1), so every P-wall has slope > 0 while every P'-wall is horizontal: one crossing sign in the whole chart. R = 3.91, 4.33, 4.56, 4.68, 4.82, 4.88, 4.92; Theta/n^2 = 1000.75, 1000.63, 1000.54, 1000.46, 1000.37, 1000.30, 1000.25. EXACT.
- (F) Exact families (all pairs different, every member certified by a rational witness direction): n = 9: 31 (optimal); 16: 66 (optimal); 25: 123 (CP-SAT, bound 152); 36: 194; 64: 431; 100: 837; 144: 1415 (greedy). EXACT.
- (G) The family of the hand proof (side s > t_b, labels 0, 8, 16, ..., one row each) is a family for all sizes run and has n*ceil(f/8) >= n^(3/2)/8 members (n = 144: 288). Every (hub, label) pair of the own group has a member on the side s > t_b (0 missing at all sizes). EXACT. Step 4 instead of 8 fails at n = 144, step 3 from n = 16.
- (H) For all n: the leaning family has at least n*ceil(f/8) >= n^(3/2)/8 members in one sign-coherent region with R < 5 and Theta < 1001 n^2. PROVED (B180's proof with my repairs, UNREVIEWED).

## 3. Proofs (what I derived again and what I only read)

### 3.1 Remark A+ (all steps DERIVED AGAIN)
1. *Arch of one column.* On column j, H = b_j.y is affine and {h_K <= b_j.y} is convex, so the arch u (upper end) is the graph of a concave function on an interval. Right.
2. *Arch in the closure of the top region.* If at s the set {h: h_K(s,h) <= H(s)} is an interval [l, u] with l < u, then h_K > H just above u (so the cell above has k2 > 0), and h_K <= H just below u (so the cell below cannot have k2 < 0). Hence such arch points lie in the open top region; only points where the interval is a single point (the arch stops) can lie on its border. So arch n R = arch n C minus finitely many end points, at most sigma + 1 pieces (half-planes "above a line" cut an interval, "below a line" remove one). Right.
3. *One segment.* Along W n C the P-label above W is fixed; at a crossing with Y the P'-label above W changes and kappa2 changes by -t_Y or +t_Y according to the sign of w_Y - w_W (this is a fact about the two fans, valid everywhere in the chart). One sign on W n C gives kappa2(above W) monotone, and kappa2(below W) = kappa2(above W) - t_W monotone too. So {kappa2(above) > 0} and {kappa2(below) > 0} are both one segment of W n C. Right; this is why the sign is needed also outside the top region.
4. **Gap.** The text uses "the part of W n C with kappa2 > 0" (cell above W). On the end piece E of that part where the cell BELOW W has k2 <= 0, W is on the border of the top region and h_K(s, .) has its minimum on W. There the arch can stop ON W (where H - g changes sign on E), so a dip {W < u} can end at a stop point of the arch. Such a dip is not "complete" in 2b's sense and contains no end of W n R. The sentence of L0 "inside the top region a dip cannot end where the arch stops" is used and fails in this reading. (On E the arch never crosses W transversally, so only the one dip that contains the point where E begins can have a crossing end and a stop end.)
   **Repair (either).** (a) Read W n R as the points of W in the open set R (both cells top); by step 3 it is one segment, the dip containing the start of E becomes incomplete, and the proof runs word for word. (b) Keep the text and count dips that end at a stop point as complete: L1 and L2 are identities between g = h_K(., W(.)) and H, with kappa taken in the cell above W; at a stop point Q = (H - g)' > 0, so the decay holds for them. Either way Theorem A holds as stated.
5. *Dip identity on the segment.* There kappa2(above) > 0, so h_K(s, .) increases strictly above W and W < u iff g < H. L1, L2 then follow as in 2b (I re-derived L1: bends of g at crossings t_Y |w_Y - w_W|, sum = valley jumps + |Q(a)| + |Q(b)|; L2: one sign gives |kappa2(b) - kappa2(a)| = Sum t_Y). The chain kappa2(b_i) <= r_i kappa2(a_i), kappa2(a_(i+1)) <= kappa2(b_i) and the shallow count are unchanged. Right.

### 3.2 Hand proof of the n^(3/2)/8 growth (DERIVED AGAIN, with s = 3i + t, g = k = f, n = f^2)
- *Walls inside a group* (derived): p_l - p_(l+1) = eta (-1, 1 + eps, 3i + zeta_(l+1)), so the wall is exactly t - (1 + eps) h = zeta_(l+1): eta drops out, slope 1/(1 + eps). Right.
- *Walls between groups* (derived): p2(i, l) - p2(i', l') = 3 eps (i' - i) + O(eta f) > 0 for i < i', x1 smaller for the higher point: slope about 1/eps > 0. In fact EVERY pair of P is anti-ordered (checked exactly), so there is no wall of the other sign anywhere. Right.
- *Arch* (derived, untilted and without eta): h_K = H reads (h - t) q = (d^2 - delta^2)/2 with q = (t + h)/2 + 1/4, delta = t - t_b, d = h - r_j. Right. Small slip: d^2/(2q) <= 1/(2n^2) for q >= 1/4 (the text says 1/(4n^2)); harmless.
- **Missing estimate (repair).** The tilt makes h_P(s, h) = (untilted h_P)(s - eps h, h), but H is not tilted; so not only the walls move: the arch moves by the term (3i - 1/4) eps h / q, at most about 12 g eps = 0.012 n^(-3/2) in t - h. This can exceed one label strip (2l + 1)/(10 n^2) for huge n, so it must be handled, and it is harmless: (i) along the half arch s in (t_b, t_b + 1/(2k)) the quantity t - (1 + eps) h is continuous, below zeta_1 near delta = 0 (all extra terms are <= 0 there), and above zeta_(f-1) at the column end (margin (f - 1)/(5 n^2) against 0.012 n^(-3/2), true for f >= 2), so the arch meets EVERY label of its group on that side: no loss at all, not only "a bounded number"; (ii) the shift changes by at most about 0.03 n^(-2) across a half column, far below the 8-label spacing (>= 6.3/n^2 in t - h), so it does not affect the row argument.
- *Rows at one hub* (derived): with q almost constant along one half arch, consecutive label strips are at least sqrt(q/5)/n >= 0.2236/n apart in delta; labels l and l + 8 are separated by 7 full strips, minus the row term (<= about 0.11/n), so their h differ by more than 1.3/n > 1/n (row width): different rows. EXACT margin: smallest gap 1.72/n (n = 81), 1.84/n (n = 144). Step 4 is not enough (fails at n = 144), so "every 8th" is a real choice, not slack.
- *Same p at two hubs* (derived): h differs by 1/k plus a term of the same sign, minus O(1/n^(3/2)): different rows (EXACT: exactly 1/k apart).
- Hence n * ceil(f/8) >= n^(3/2)/8 members, all pairs different. The rest of B180's text (heights, R, Theta) is right.

### 3.3 Is the refutation sound? (DERIVED AGAIN)
In the whole chart (a convex region, all of it top region since all k2 > 0) there is one crossing sign, R < 5 for all n (k2 lies in (1/4 + 1/(2n) - O(eps g), 5/4 - 1/(2n) + O(eps))), Theta < 1001 n^2, so n (log R + log Theta) = O(n log n), while members >= n^(3/2)/8. For every fixed C this fails for large n. Sound. Limits: at the sizes computed, members are still below n (log2 R + log2 Theta) (B180 says so); only the displayed form of G1 is refuted; the example is a real convex configuration with exact rational coordinates and exactly certified edges.

## 4. Data and how to run again
- `code/leaning_exact.py` (own program, python-flint fractions; written from the words of claim/eb_skew.py, B180's code not seen).
  `python3 -I code/leaning_exact.py f 1/1000 1/100 all [max]` (f = 3 ... 12; "max" adds a CP-SAT maximum, 120 s limit; `OWN=1` in the environment keeps only triples whose p is in the hub's own group; third argument 0 gives eta = 1e-12). Times: f <= 8 under 4 s, f = 10: 14 s, f = 12: 43 s.
- It checks: all k2 > 0, R (all pairs and cells above P-walls), anti-order of all pairs of P, every P-wall (exact segment) has slope > 0, Theta over walls crossing a P'-wall; all member triples by exact intervals on the line (p + p' - b).y = 0 inside column x row x P-cell; each witness re-checked by direct unique maxima and equality; families checked for all three kinds of pairs.
- Logs: `code/run_f3.log` ... `code/run_f12.log`, `code/run_n16_n25.log` (with CP-SAT), `code/run_n36.log`. Total computing about 7 minutes.

## 5. What does not work / not checked
- Not checked: Theorem A itself beyond the steps A+ uses (I re-derived L1, L2 and the decay chain only as far as A+ needs them); the G1 step "6.1" of B180; E1 to E4 of 2b.
- The example has P-jumps of size about eta inside groups and 3 eps between groups against 1/n for P': it says nothing about fans with bounded jump ratio (B180's own warning stands).

## 6. Next step suggested
Record Remark A+ with the repair (a) as reviewed once, and the leaning family as EXACT (two codes now: B180's and mine) with the proof of n^(3/2)/8 marked reviewed once after the two repairs of 3.2. Any new bound for sign-coherent regions should be tested first on this family; the open question is the one B180 names (both fans with steep dips and bounded jump ratio).
