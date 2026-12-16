# n = 4: heptagon blocks — the topological degree on a cyclic 4-polytope is at most (23/140)V² + O(V) (2026-12-16)

> **Status:** cold-reviewed. The mathematics was reviewed in batch 31 (CONFIRMED WITH FIXES), the write-up in batch 32. Batch 32
> found that the encoding-R certificate for k = 14 was invalid (§7); it has been replaced by a correct, verified one. The referees'
> reports, scripts and logs are in [referee/](referee/).

Thirty-seventh addendum. It replaces the pentagons of Addendum 27 ([n4-pentagon-blocks/](../n4-pentagon-blocks/README.md)) by
**heptagons**. The bound on a heptagon's windows comes from a finite, computer-checked table and a splitting lemma. The result
improves the constant of Theorem 27.1 from 1/6 to **23/140 ≈ 0.1643**. It is still far from the conjectured 1/8. No novelty is claimed.
Found with Claude.

## 1. Statement

**Theorem 37.1.** Take any vertex map on the boundary complex of the cyclic polytope C(V,4), V ≥ 7, with 0 outside the convex hull of
the image of every facet; in particular, any map in general position. Then

    |deg| ≤ U7(V) := Σ_{t=0}^{B−1} [ G(V − 5t − 8) + 6 ] + λ((V − 4) mod 5),     B = ⌊(V − 4)/5⌋,  λ = (0, 1, 2, 4, 6),

where G is the subadditive closure of the window table of Proposition 37.4 (`u7.py`). Moreover:

- G(k) ≤ (23/14)k + 12/7 for every k ≥ 1, hence **|deg| ≤ (23/140)V² + O(V)**;
- **U7(V) < ⌊(V − 4)(V + 1)/6⌋ for every V ≥ 46**, so Theorem 37.1 improves Theorem 27.1 from V = 46 on.

The range V = 46..20,000 is checked directly by `u7.py`; the closed form of §3 covers every V ≥ 120.

| V | U7(V) | Theorem 27.1: ⌊(V−4)(V+1)/6⌋ | conjectured maximum D(V) at odd V | U7(V)/V² |
|---|---|---|---|---|
| 46 | 327 | 329 | — | 0.1545 |
| 61 | 585 | 589 | 435 | 0.1572 |
| 101 | 1634 | 1649 | 1225 | 0.1602 |
| 201 | 6553 | 6632 | 4950 | 0.1622 |
| 1001 | 164199 | 166499 | 124750 | 0.1639 |
| 20000 | 65705999 | 66656666 | — | 0.1643 |

For V ≤ 45, Theorem 27.1 remains the better bound. Theorem 37.1, like 27.1, is about cyclic polytopes only.

## 2. Windows of a heptagon

Notation as in Addenda 25–27. C₀, …, C_{V−1} ∈ ℝ⁴ is a vertex map in general position (every four of the vectors independent), and deg = Σ ε(i, j) over the staircase cells
(i, j), 1 ≤ i, i + 2 ≤ j ≤ V − 2 (Addendum 27, §2). Here ε(i, j) is the sign of the sink in row i (the fan triangle
(C₀, C_i, C_{i+1})) and column j; it is non-zero exactly when the circuit of the five vectors C₀, C_i, C_{i+1}, C_j, C_{j+1} has all
coefficients of one sign.

**Column points are +C_j.** The column j of the staircase is computed from the vectors **+C_j, +C_{j+1}**. The arc −C_j → −C_{j+1} of
Addendum 25 is only the geometric picture of a non-zero cell (it pierces the triangle). Read literally with the vectors −C_j, the sink
signs are *not* the staircase signs. The batch-31 referee recomputed deg on 300 random maps (V = 9..20): it agrees with the
staircase sum using +C_j in 300 of 300 maps, and the −C_j reading disagrees in 191 of 300. (Addendum 27, §3 has the same wording slip;
see §6.)

**Heptagon window.** Take seven points h₀, …, h₆ in general position (the heptagon) and column points c₀, …, c_k, in this order. The
gain of column q is Σ_{r=1..5} (sink sign of (h_r, h_{r+1}, c_{q−1}, c_q)), with sinks defined exactly as in Addendum 26 relative to h₀.
The **window value** L(k) is the largest total gain of k consecutive columns over all sign maps χ on the 4-subsets that satisfy the
3-term Grassmann–Plücker relations of every 6-subset of each 9-set {h₀, …, h₆, c_{q−1}, c_q} (the **span-1 relaxation**; it is the
heptagon analogue of the chain relaxation of Theorem 26.2).

- Every real configuration in general position satisfies these relations, so L(k) bounds the real windows.
- Imposing every GP relation of the whole window instead (the all-GP relaxation) gives a value L₇(k) ≤ L(k).

## 3. Proof

**Lemma 37.2 (block cut).** Group the rows in fives. For t = 0, …, B − 1, rows 5t+1, …, 5t+5 are the five fan triangles of the
heptagon H_t = (C₀, C_{5t+1}, …, C_{5t+6}). The cells of block t are:

- **Full columns** j = 5t+7, …, V−2, a window of k_t = V − 5t − 8 ≥ 1 columns. Its column points are the ordered vectors
  C_{5t+7}, …, C_{V−1}. So the total of these cells is the window gain of the ordered sub-configuration (C₀, C_{5t+1}, …, C_{5t+6},
  C_{5t+7}, …, C_{V−1}), which is in general position. It is therefore at most L(k_t) ≤ G(k_t).
- **Partial columns** j = 5t + 2 + m, m = 1, …, 4, each holding the m consecutive rows 5t+1, …, 5t+m. Two adjacent rows are never sinks
  of the same sign in one column (Lemma 23.1(a)). So m consecutive cells contribute at most ⌈m/2⌉, which totals 1 + 1 + 2 + 2 = 6.
- **Leftover:** the r = (V − 4) mod 5 rows after the last block. Their cells lie in columns holding 1, …, r consecutive rows, which
  contribute at most λ(r) = Σ_{m ≤ r} ⌈m/2⌉ = 0, 1, 2, 4, 6.

Every staircase cell lies in exactly one of these parts (5k_t + 10 cells per block and r(r+1)/2 leftover cells sum to
(V − 4)(V − 3)/2; checked in `u7.py`). The referee also checked the partition, the window identification and the ⌈m/2⌉ bound on 300
random maps (525 blocks). Hence Σ ε ≤ U7(V). Negating χ (for real maps: a reflection) swaps the sink signs, so also −Σ ε ≤ U7(V).

**Lemma 37.3 (splitting).** L(a + b) ≤ L(a) + L(b). The gain of column q depends only on χ restricted to the 9-set {h₀, …, h₆,
c_{q−1}, c_q}. Restrict a window of a + b columns to its first a columns (points c₀, …, c_a) and to its last b columns (points
c_a, …, c_{a+b}), and relabel each part in order. Every sign is kept, and the parts satisfy exactly the span-1 relations of a window of
a, resp. b, columns. ∎ Hence L(k) ≤ G(k), the subadditive closure of any table of proved values.

**Proposition 37.4 (window table; computer-checked).** In the span-1 relaxation,

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L(k) | 3 | 5 | 6 | 8 | 9 | 11 | 12 | 14 | 16 | 17 | 19 | 20 | 23 |

Each upper bound is an UNSAT answer for "total ≥ L(k) + 1" with a checked DRAT proof:

- **encoding L** (`windows/encL/`: `p479L.py`, written for this work): all 13 values, each drat-trim verified (`small_certs.log`,
  `L_k14_D1_T24.drattrim.log`). `windows/verify.sh encL` regenerates them; k = 14 takes about 6 min.
- **encoding R** (`windows/encR/myenc.py`, written by the batch-31 referee from Addendum 26's definitions, sharing no code with
  encoding L): all 13 values, each drat-trim verified.
  - k = 1, …, 12: see `windows/verify_encR.log`.
  - **k = 14:** the CNF is the one batch 32 regenerated with the corrected encoder (sha256 d1f361eb…). CaDiCaL proved it UNSAT in
    1,425 s, and drat-trim reported **s VERIFIED** in 1,261 s on the 1.06 GB proof (`R_k14_T24.solve.log`, `R_k14_T24.drattrim.log`).
    The proof is too large to ship; `windows/verify.sh encR` regenerates it.
  - The k = 14 certificate first shipped with encoding R was vacuous (§7): it came from an earlier draft of the encoder with a sign
    error in the sink(−) clause. It has been replaced.
  - So the decisive entry L(14) ≤ 23 has two independent verified proofs. Batch 32 also re-ran the encoding-L one: the CNF is
    rebuilt byte for byte, UNSAT, s VERIFIED.

Each value is attained in the relaxation; re-checked models are in `windows/models/`:
- k ≤ 8 and k = 14 are span-1 models;
- k = 9 and 11 are all-GP models, which satisfy the span-1 relations a fortiori;
- for k = 10 and 12 the models were re-checked (`windows/encR/ladder2.log`) but are not included. The decisive entry is
L(14) = 23. Only 23/14 < 5/3 matters for the constant: k = 11, 12, 13 and 15 do not beat 5/3, because L(11) = 19, L(12) = 20,
L(13) ≥ 22 and L(15) ≥ 25.

**The constant.** Let s = 23/14. From the table, G(k) − sk ≤ 12/7 for k ≤ 14 (maximum at k = 2), and G(k + 14) ≤ G(k) + 23. So
G(k) ≤ sk + 12/7 for every k. Then

    U7(V) ≤ Σ_{t<B} [ s(V − 5t − 8) + 12/7 + 6 ] + 6 = h(B),     h(B) = B(s(V − 8) + 54/7) − (5s/2)B(B − 1) + 6.

The function h is increasing on [0, (V − 4)/5], so U7(V) ≤ Q(V) := h((V − 4)/5), whose leading term is (s/10)V² = (23/140)V². Also,
Q(V) − [(V − 4)(V + 1)/6 − 2/3] = −V²/420 + 33V/140 + 121/21, which is negative for every V ≥ 120. Since ⌊(V−4)(V+1)/6⌋ ≥
(V−4)(V+1)/6 − 2/3, this gives U7(V) < ⌊(V − 4)(V + 1)/6⌋ for V ≥ 120. The range 46 ≤ V < 120 is covered by direct evaluation
(`u7.py`).

The bound extends from general position to every map with 0 outside each facet hull, as in Addendum 27. ∎

## 4. The heptagon window law fails

**Proposition 37.5.** In the all-GP relaxation, L₇(9) = 16 and L₇(11) = 19.

- **Lower bounds:** explicit sign maps, re-checked against all 185,640 and 406,980 GP relations respectively (0 violations), with gain
  words 3,1,2,1,2,1,2,1,3 and 3,1,2,1,2,1,2,1,2,1,3 (`windows/models/allgp_k9_T16.model`, `allgp_k11_T19.model`;
  `referee/logs/allgp_k9_T16.check`, `allgp_k11.log`).
- **Upper bounds:** the span-1 certificates of Proposition 37.4.

So the conjectured window law 3⌈k/2⌉ + 2[k even] of the P323 record (k ≤ 6 checked; quoted in Addendum 27, Remark 1 only as the
heptagon's slope 3/2) **fails at k = 9 and k = 11**: at both, the window gains one unit more than the law. In the span-1 relaxation the same happens
at k = 13 and 15 (L(13) ≥ 22, L(15) ≥ 25); the all-GP values there are not known. The data still fit the slope 3/2.
**Whether these sign maps can be realised by real vectors is unknown.**

## 5. Remarks

1. **Why w = 14.** Splitting turns a single window value L(w) into the slope L(w)/w, and the constant is then (slope)/10. This beats
   1/6 only if L(w) < 5w/3. The values above give 23/14 at w = 14 as the first such window, and the extra unit at odd k is why
   w = 11 does not work. An all-k law of slope 3/2 would give 3/20; it is not proved.
2. **What is used.** The block cut, Lemma 23.1(a), the splitting lemma, the mirror, and 13 finite window certificates. Nothing about
   real attainment is claimed. The proof does not use Theorem 26.2.
3. **Not claimed.** Nothing about non-cyclic polytopes and nothing about the exact maximum. The constant 23/140 is what the w = 14
   window gives, not a conjecture about the truth (conjecturally 1/8).

## 6. Correction to Addendum 27

Addendum 27, §3 describes the full columns of block t as "the polygonal path −C_{3t+5} → … → −C_{V−1} of k_t arcs against the
pentagon P_t". Read literally with column points −C_j, the sink signs of that path are not the staircase signs. The correct object is
the ordered sub-configuration with column points **+C_j** (§2 above). Theorem 27.1 and its proof are unaffected, because Theorem 26.2(c)
holds for every real configuration, in particular the +C_j one. The same reading applies to the last sentence of Addendum 27,
§2 ("column j is the arc −j → −(j+1)"). A pointer to this section has been added to Addendum 27's README (§2 and §3).

## 7. Review

`referee/REPORT.md` is the batch-31 cold review (2026-12-16). Verdict: CONFIRMED WITH FIXES, all of them wording:

- the +C_j wording (§2, §6);
- the theorem stated with the full table only (the record had mixed three tables);
- a caveat on L₇(11) removed now that its model is checked.

The referee did the following:
- rebuilt the window bounds in its own encoding (encoding R), with verified proofs for k = 1..12. **Erratum (batch 32):** the
  report's k = 14 proof in encoding R (C1(d)) is invalid. Its CNF was made by a draft of the encoder with the sink(−) clause
  sign-flipped, and that CNF is unsatisfiable already for "total ≥ 1". It has since been replaced by a correct encoding-R proof (§3,
  Proposition 37.4). L(14) ≥ 23 rests on the re-checked model `my_k14_T23.model`;
- spot-checked k = 9..12 both ways;
- recomputed U7 independently (`referee/scripts/u7_ref.py`, log `u7_ref.log`);
- checked the block cut and the +C_j identification on 300 random maps (`degcheck.py`, `degcheck.log`);
- tested the encoding against real configurations (`realcheck_my.py`).

The same review also covered two records that are not part of this addendum (P477 and P478). The write-up review (batch 32,
`referee/REPORT-writeup.md`) checked every number of this README, re-ran the decisive encoding-L k = 14 certificate, and found the
invalid encoding-R k = 14 certificate described above.

## 8. Files
- `README.md` (this file); `u7.py` (G, U7, the comparison with Theorem 27.1 and the closed form; pure arithmetic, about 15 s);
- `windows/encL/`: encoder `p479L.py`, decoder `decodeL.py`, the 13 CNFs (gzipped), solver and drat-trim logs;
- `windows/encR/`: encoder `myenc.py`, checker `decode_check.py`, the 13 CNFs (gzipped; k = 14 is the corrected one) with variable
  maps, the k = 14 solver and drat-trim logs, and the referee's `ladder2.log`;
- `windows/verify.sh` (regenerates and checks every proof; tested with CaDiCaL 2.1.3 f13d744 and drat-trim 2e3b2dc) and its log
  `verify_encR.log`;
- `windows/models/`: the SAT models at the values (span-1; all-GP for k = 9 and 11). Decoding needs the variable maps, which are
  regenerated deterministically: `python3 p479L.py K 1 --T T --cnf x.cnf --map m.json` (encoding L; needs python-sat), and
  `python3 myenc.py k T x.cnf [span]` (writes x.cnf.map.json; span = k for the all-GP models);
- `referee/REPORT.md` (batch 31, with an erratum note at the top), `referee/REPORT-writeup.md` (batch 32), `referee/scripts/`,
  `referee/logs/`; `SHA256SUMS`.

## 9. References inside this repository
Staircase, Theorem 27.1: [n4-pentagon-blocks/](../n4-pentagon-blocks/README.md) (Addendum 27). Lemma 23.1:
[n4-window-law/](../n4-window-law/README.md) (Addendum 23). Lemma 25.1: [n4-linking-bounds/](../n4-linking-bounds/README.md)
(Addendum 25). Sinks and the chain relaxation: [n4-pentagon-chain/](../n4-pentagon-chain/README.md) (Addendum 26). D(V):
[n4-same-sign/](../n4-same-sign/README.md).
