> Excerpt from the batch-51 cold review: the parts about Theorem 6 (the circulation reformulation, Theorem 41.1 here). The rest of
> that review concerns other, unpublished work and is omitted.

# Cold review, batch 51 (Opus): P505, Fable rounds 1–3, main-session checks P512–P519

Reviewer code: `/home/claude/batch51/rev/` (all own code; exact integers/Fractions for every sign, (ω, x), degree and membership;
floats only for Monte Carlo volumes). Running notes: `/home/claude/batch51/NOTES.md`. Inputs were read only; nothing in
`/home/claude/p510/` was modified. All jobs ran under `nice -n 19` and `timeout`, at most 2 at a time. The longest single job
took about 20 s. No network, email or git.

## Verdict (Theorem 6)

| item | verdict |
|---|---|
| **Theorem 6** (circulation reformulation) | **CONFIRMED** (both directions; E6: one proof step must be stated explicitly) |

## Finding

- **E6 (minor, Fable Theorem 6; the statement itself is correct).**
  - *Well-definedness.* The proof must state that deg(z) is independent of u. This does not follow from the polygon case directly.
    It follows from the walk construction: for rational z with connected support, deg(Γ_M) = M²·Q_u(z) exactly, for every generic
    u, once ε is below a threshold that depends on u. deg(Γ_M) is constant on the whole GP interval (0, ε₀), so Q_u(z) does not
    depend on u. The quadratic form Q_u − Q_{u′} then vanishes on the dense rational circulations, hence everywhere.
  - *Disconnected support.* This needs connector edges traversed back and forth, which costs O(M).
  - *Answer to the question asked.* The "≥" direction gives deg = M²·deg(z) + O(M) (exactly M²·deg(z) when the support is
    connected), with V = M‖z‖₁ + O(1). That is stronger than the o(M²) that is needed.
  - *Choice of ε.* ε must be small relative to the configuration. In 1 of 24 walk tests at ε ≈ 10⁻⁶ relative, deg was 13 against
    4Q = 12. A re-run with larger scale factors (that is, smaller ε) gave deg = 4Q.
  - *Free consequence.* The chain D(V)/V² ≤ sup_z ≤ limsup gives sup_V D(V)/V² = limsup D(V)/V². No single V can beat the
    asymptotic constant.

## Numerical checks

- **Theorem 6:**
  - Q_u(z) was u-independent in 70/70 random integer circulations (5–10 points, 5–6 values of u each).
  - The perturbed Eulerian walk of 2z gave deg = 4Q(z) in 23/24 cases with Q ≠ 0 (values up to ±44). For the remaining case see
    E6 (the deviation came from ε being too large).

## Consequence noted by the referee

8. **Theorem 6:** the asymptotic constant equals sup deg(z)/‖z‖₁² over real circulations on points in GP. Consequences: the
   published 3/20 gives deg(z) ≤ (3/20)‖z‖₁²; 1/8 is equivalent to deg(z) ≤ ‖z‖₁²/8; and sup_V D(V)/V² = limsup.
