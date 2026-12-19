# Batch 71 cold referee: Fable round 10 (P584), Lemma Q and kappa <= 23/168 (2026-12-19)

I worked only in /home/claude/review71; scripts and logs are in work/. Nothing was pushed, posted or emailed.

- All geometry is exact integer arithmetic: batch-67/69/70 primitives (core.py, selfq.py, r69.py, r70.py, copied unchanged) plus new code.
  - qlib.py builds Fable's Lemma Q chain exactly: integer normals, y_j, z_j, the arcs γ_j and g_j, and fan triangulations of Q_j and Y_0.
  - t71.py and t4_q.py run the tests; climb71.py and qclimb.py are the hill climbs.
- The LP is HiGHS, but every optimum is certified in exact Fractions: a rational dual combination is checked to equal e_x, and a rational primal point is checked feasible.
- Compute was about 45 core-minutes. Only my own pids were started or stopped.

## 1. Lemma Q: CONFIRMED (PROVED)

I checked every step of the proof.
- **Step 2, direction choice.** Each open half of C_j from v_j holds exactly one of ±y_j and one of ±z_j, so exactly one of the two arcs cone(v_j, ±y_j) contains a z-point. γ_j avoids ±z_j. Since γ_j ∩ γ_{j+1} ⊂ C_j ∩ C_{j+1} = {±z_j}, the two are disjoint. The same rule at j−1 gives γ_{j−1} ∩ γ_j = ∅.
- **Non-consecutive γ's, and γ_j meeting other S_k or Q_k.** These are irrelevant. The identity ∂(ΣQ_j + Y_0) = H is purely homological, and each Q_j·K is bounded separately inside its own S_j. Overlaps between different Q_k do no harm.
- **Simplicity of ∂Q_j ⊂ S_j.** It holds:
  - h_j and γ_j lie on great circles meeting only at ±v_j, and γ_j has length < π;
  - γ_j meets S_0 only at y′_j;
  - g_j avoids h_j ∩ S_0, which lies on G_j.
- **Per-sphere bound.** |Q_j·K| ≤ c_j/2 needs only that K has equally many + and − crossings with S_j, not alternation.
- **Y_0 bound.** A short or half great circle in S_0 meets each G_j at most once, so |w(y) − w(y′)| ≤ n. Any ±-pairing of the c_0 crossings then gives |Y_0·K| ≤ (n/2)c_0.
- **Refinement.** CONFIRMED.

**Corollary Q′: CONFIRMED.**
- K′ ≈ −H has β_j transversal crossings with S_j, since β is antipodally symmetric.
- The three edges −h_{j−1}, −h_j and −h_{j+1} add at most 1 each. With S_0 ≈ S_m, c_0 ≤ β_m + 3.
- Result: |x(H)| ≤ ½Σβ_j + (n/2)·min β + 3n ≤ Σβ_j + 3n.

**Lemma R and its parity obstruction: CONFIRMED.**
- Flipping one half-circle swaps which ±z it contains at both of its ends, so the consistency condition around the cycle is a single parity bit.
- The one figure-eight boundary has a multiplicity range of 2, which gives the +½·max c_j term.
- Lemma R is not used in the theorem.

## 2. Section 2 claim and Theorem H: CONFIRMED

- **β_j ≤ μ_j.** This is batch 70's budget lemma. With S_j = P_j, which contains s_j for j odd, exactly 3 edges of Γ_ev touch P_j.
- **Theorem H.** σ ≤ ½Σμ + (V/4)(min_odd μ + min_even μ) + 3V ≤ Σμ + 3V.
- **Combining with S1.** |m∥| ≤ ½Σμ + V/2 is the round-9 bound confirmed in batch 70; its excess is ≤ 0 again here. Adding it gives |x₂| ≤ 1.5Σμ + 3.5V ≤ 3b + 3.5V, with b = ½ΣB_j, because μ_j ≤ B_j. The bound holds for |x₂|, so orientation is irrelevant.

## 3. Odd V: CONFIRMED, and the assumption is not an assumption

- Γ⁽²⁾ meets P_j at most 2μ_j times (batch 70). Five edges touch P_j: s_j, s_{j±2}, and s_{j±1} at p_j.
- Q′ gives |x(Γ⁽²⁾)| ≤ Σμ + V·min μ + 5V ≤ 2Σμ + 5V.
- Fable's "assumed" bound |½Σm_j| ≤ ½Σμ + V/2 is exactly batch 70's |m_j| ≤ μ_j + 1. It comes from two arcs of Γ⁽²⁾ off P_j, and it is attained on screw(7;2,1).
- Hence |x₂| ≤ 1.5Σμ + 3V ≤ 3b + 3V.
- The +5V is genuinely needed. On the odd records β ≡ μ ≡ 0 while |x(Γ⁽²⁾)| = V − 3. So the Y-term-free, constant-free form fails, by O(V) only.

## 4. LP: CONFIRMED, exact optimum 23/84 for x/V², so κ ≤ 23/168, for all V

The result needs only published or confirmed inequalities that hold for every V:
- Addendum 44's (I), (II), (III) and a + b ≤ V²/2;
- batch 69's |x₂ − 2x| ≤ a, with a the perturbed count;
- |x₂| ≤ 3b.

Neither the Q side (V even only), nor the octants, nor full (I) is needed. Each of them leaves the optimum unchanged. Fable's s-variable form also gives exactly 23/84 in every variant (lp71.log, lp71_nofull.log).

**Exact certificate (lp71_dual.log).** It is in fact 4 × (Theorem 44.5) + 5 × (2x ≤ a + x₂):
- 8x ≤ N₀ + 3.5a + b + 35V
- 2x ≤ a + x₂ ≤ a + 3b + 3.5V
- Sum: 42x ≤ 4N₀ + 19(a + b) + 157.5V ≤ 11.5V² + 151.5V.

So **lk(Γ,−Γ) ≤ (23/84)V² + (101/28)V, i.e. deg ≤ (23/168)V² + O(V)**. Theorem 41.1 then gives D_max(V) ≤ (23/168)V² for every V, as in Corollary 44.6.

The a in 2x ≤ a + x₂ is the same perturbed a as in Theorem 44.5, so batch 70's fix is consistent here.

The optimum is attained at (x, y, z, w, a, b, x₂) = (23/84, 1/28, 1/14, 1/21, 10/21, 1/42, 1/14). The hypothetical C = 2 and C = 1 give 7/52 and 1/8 (confirmed).

## 5. Exact tests

| Test | What was checked | Result |
|---|---|---|
| T1, T2, T3, T6, T7(i,ii) | 3094 polygon instances (13 seeds × 238): random V = 6..20, records 7..23, even and other screws, doubled records, and 34 stored climb optima from batches 69 and 70 | **0 failures**, S1 and S3 exact |
| T1 | max β_j − μ_j; sign-change count = direct count | 0 (attained); odd: max β − 2μ = 0 |
| T2 | max excess over Q′ | −9; without the 3V/2 constant: 0 |
| T3 | max \|σ\| − (Σμ + 3V) | −18 |
| T3 | max \|x₂\| − (1.5Σμ + 3.5V) | −21 |
| T3, odd V | \|x(Γ⁽²⁾)\| − bound | −31 |
| T3, odd V | \|x₂\| − (1.5Σμ + 3V) | −19 |
| T6 | excess | −3.5 |
| T4 + T5 | Lemma Q on 17,334 instances: H = Γ_ev with K = −Γ_od; Q′ setting (K = perturbed −H, S_j = P_j, S_0 = perturbed P_m); random pairs; linked torus-knot pairs. Spheres random, or adversarially minimised over each pencil and over S_0 | **0 failures** of the bound, the exact chain identity lk = ΣQ_j·K + Y_0·K, the simplicity of every ∂Q_j, \|Q_j·K\| ≤ c_j/2, and \|Y_0·K\| ≤ (n/2)c_0. The bound is attained (ratio 1) at small cases |
| Q climb | qclimb.py | best excess −3; full checks clean |
| T7(i) | \|x(H)\| − ½Σβ | max +1.5 (screw18_3_1); doubled records V = 42: x(ev) = 90 against ½Σβ = 179 |
| T7(i) | climb on this quantity, V = 32 | best −41 |
| T7(ii) | max | 0 |
| T7(ii) | climb on s·x₂ − ½Σμ, V = 24 | best −35 |
| T7(iii) | anneal \|σ\| − ½Σμ at V = 40 | best −165 from doubled records, −16 from screws |
| Static | doubled records n = 9..21 | σ/(½Σμ) ≈ 0.49 |

No GUESS was falsified.

## Bottom line

Lemma Q, Q′, Theorem H and the odd-V case are correct, and I found no gap. Together with Addendum 44 (I), (II), (III) and batch 69's 2x ≤ a + x₂, they give **lk(Γ,−Γ) ≤ (23/84)V² + 3.61V for every V-gon. So κ ≤ 23/168 ≈ 0.13690 < 9/64 is established for every V**, via Theorem 41.1.

C = 2 (7/52) and C = 1 (1/8) remain open. The Y-term-removal GUESS is consistent with the data, but only up to O(V).
