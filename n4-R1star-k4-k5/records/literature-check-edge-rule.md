# Literature check: is the edge rule known? (2026-12-12, 13:10–13:25 PT, Opus 5.5)

**Addendum 13:35 (Opus, after reading Duet's deep read, records/5):**
- The 5-set rule is confirmed from the source: BSY Lemma 2.6(2), which Duet read in full.
- Duet's evidence that the 5-set rule implies the edge rule makes Φ_OM the tighter relaxation, so P414 needs only the 5-set MILP, with the edge rule kept as a check.
- **Checked here** (informal kernel cell, redone under P414's prereg): the Theorem C path's configuration is the alternating oriented matroid up to reorientation. At k = 3–6, every triple sign × (−1)^{a+b+c} is +1, with min |det| ≥ 0.01. So its liftings are the higher Bruhat order B(N,3).
- **Caveat on that lead:** at Theorem C, U = k², so Σ ι η ≤ U = k² holds trivially there. B(N,3) helps with rigidity and the equality case (T), not with the bound itself. The bound is only at stake for non-alternating configurations with U > k², which is where Liu's disconnectedness warning applies.
- **Caveat on Duet's "Φ_true" column:** it comes from a MILP over heights. P399 showed that the box-plus-margin height MILP undercounts. So the "OM sits 2 above the true maximum" cases (sphere3: 5 vs 7; pert0.3_1: 12 vs 14) need lib15's exact Φ_true before they count. (P414 later found Duet's height MILP exact on all 26 of its regenerated configurations, but could not regenerate the table's configurations.)
- Duet's scripts were later saved in `p414/duet/` and rerun under P414.

**Status: UNREVIEWED.** This is a targeted search, not a full review. §2 is my own derivation from the cited theory, not taken from a paper.

## 1. What the literature has
- **Our η is a lifting signature.** For a vector configuration with oriented matroid M, a generic single-element lifting M̃ (with M = M̃/g) picks one sign for each circuit of M: the sign with g on the positive side. This is the "circuit signature induced by a lifting" of Backman, Santos & Yuen, *Discrete & Computational Geometry* 2026, https://doi.org/10.1007/s00454-026-00834-w (not read in full here; Duet read it in full).
  - Realisable liftings are exactly our heights: η_S = sign(α_S·h) over all circuits S (4-sets), with the crossing pairs a subset.
  - So Φ_true = max over realisable liftings, and the edge rule (D4) is a local necessary condition on liftings, restricted to the positive circuits.
- **The exact combinatorial characterisation is classical, in dual form.**
  - The dual of a lifting of M is a single-element extension of M*.
  - Las Vergnas (1978; also Björner, Las Vergnas, Sturmfels, White & Ziegler, *Oriented Matroids*, ch. 7, https://doi.org/10.1017/CBO9780511586507, not read) characterises the sign functions on cocircuits that define an extension ("localizations").
  - The condition is purely local: σ is a localization iff it is one on every rank-2 minor. In the form of Laura Anderson's 2021 Matroid Union post, it is enough to check rank-2 minors on 3 elements.
  - On a rank-2 oriented matroid the cocircuits sit on a circle, and an allowed σ changes sign exactly twice around it.
- **Not found:** any bound on Σ ι η over liftings, or over facet sign vectors with the edge rule. This was a short search; "not found" means only that.

## 2. What this suggests (my derivation; to be checked)
- With M of rank 3 on N elements in general position, M* has rank N − 3.
  - A rank-2 contraction of M* contracts N − 5 elements, so its dual is the **restriction of M to a 5-set T**.
  - Its cocircuits are the circuits of M inside T: the five 4-subsets of T.
- In realisable terms:
  - for 5 generic vectors in R³ the dependency space is 2-dimensional;
  - the five circuit dependencies α_{T∖c} lie in it;
  - η on them is the sign pattern of 5 vectors against one direction in a plane.

  So exactly **10 of the 32 patterns** occur. In the circular order of the ± dependency vectors, there are exactly two sign changes around the 10-cycle.
- **5-set rule:** η on all C(N,4) circuits, realisable on every 5-set. By Las Vergnas, this is exactly the set of uniform oriented-matroid liftings of M, realisable or not.
  - **Φ_OM** = max over such η of Σ_crossing ι η.
  - Then Φ_true ≤ Φ_OM. Both rules are necessary for realisable η, so the MILP with both rule sets is also a valid upper bound.
- **Suggested test:** Φ_OM on the gap paths (done as P414 at k = 4).

## Sources
- Backman, Santos & Yuen 2026 (not read in full here), liftings and circuit signatures.
- Björner, Las Vergnas, Sturmfels, White & Ziegler 1999 (not read), *Oriented Matroids*, ch. 7.
- Laura Anderson, "Oriented matroid localizations", The Matroid Union blog, 11 May 2021, https://matroidunion.org/?p=3961 (read).
- M. Las Vergnas, "Extensions ponctuelles d'une géométrie combinatoire orientée", CNRS Colloq. Internat. 260 (1978) 265–270 (not seen).
