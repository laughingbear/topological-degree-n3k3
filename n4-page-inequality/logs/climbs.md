# Adversarial climbs (2026-12-20)

**Interim snapshot (2026-12-20 13:07 PT).** The three exact climbs run until ≈ 14:40 PT and the Ω_page climb until ≈ 14:41 PT; the
values below are best-so-far. Any later record is added below.

Hill climbs over the vertices of H (integer coordinates), run on a 4-core cloud machine. Each step perturbs one or two vertices
(Gaussian, σ = 2·10⁵) and keeps the change if the objective does not get worse; a line is logged whenever the best value improves.
Raw logs, with the polygon at every record, are in [climbs/](climbs/) (one JSON object per line).

## Exact climbs on the page gaps

Driver `referee/scripts80/hclimbX.py`, which imports the batch-80 library `pencil.exact_G`. The objective is G = min over all page
systems of (right-hand side) − x, computed exactly by the 4-state cyclic dynamic programme of §7 (`code/lib/pencil.py`). G < 0 is a
violation. Earlier climbs that used a heuristic G (it overstated G by 1–3) are superseded and not reported.

| log | variant | n | start | best G so far (2.5 h run) | at |
|---|---|---|---|---|---|
| `climbs/xALL18.jsonl` | all sign changes, ΣP + τ⁻ + τ⁺ + m | 18 | best polygon of the earlier heuristic all-sign climb (exact G = 0, x = 4) | **−1** (x = 4) | iteration 71 |
| `climbs/xP24.jsonl` | (P₂), ΣP + τ⁻ + m | 24 | random | **−2** (x = 4) | iteration 391 |
| `climbs/xP30.jsonl` | (P₂) | 30 | random | 0 (x = 4) | iteration 3546 |

- The xALL18 record (iteration 71) is a second counterexample to the all-sign-changes form, at x = 4; its polygon is in the log.
- The n = 24 record is stored as [../data/P2_violation_by2_n24.json](../data/P2_violation_by2_n24.json) and re-checked by
  `code/check_page.py`: G(P₂) = −2, G(all sign changes) = −1, G(no transit term) = −4. The same minimum −2 is attained by a fully
  coherent page system (m = 0), [../data/P2_coherent_violation_n24.json](../data/P2_coherent_violation_n24.json) (batch 82). So the
  (P₂) violation is not bounded by 1; whether it grows with n is open.

## Ω_page climb

Driver `referee/scripts79/omclimb.py`, via the batch-79 `omega_rev`.

| log | n | start | best Ω_page | x | ΣP | τ⁻ |
|---|---|---|---|---|---|---|
| `climbs/omc18.jsonl` | 18 | best_W_18 (batch 76) | 12 (11–12, tie-dependent; batch 80) | 16 | 0 | 18 |

Ω_page is the window cost Ω of Theorem 47.4 in the page limit q_k → −h_k, on a minimising page system. This run started before
batch 80, which re-checked its record; Ω_page/n = 0.61–0.67.
