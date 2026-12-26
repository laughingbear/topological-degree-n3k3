# B547: report on three pieces of the drafts (2026-12-25)

Reader: Claude (B547). I wrote none of these texts. No human has checked them. No draft was changed.

## Verdicts
1. **Addendum 54, sections 1.2, 1.3, Lemmas 5.1 to 5.3, Remark 5.4: READY AFTER ONE SMALL REPAIR.** No error in the mathematics. At most 8 runs is right, and 24 follows.
2. **Addendum 51, section 12.1: NOT READY AS IT STANDS.** The displayed inequality is right. But the sentence "no bound below 1/6 for shapes with even a few missing edges" is wrong: such a bound follows in a few lines from Theorem 51.1. "All prices are halved" is wrong too.
3. **Addendum 55 part 1, Proposition 5.3 and the sentence "It depends on K only": READY.** Both are correct; three small additions.

## Findings

### 2.1 (SERIOUS (wrong statement about what is known))
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
- **Open.** Whether the losses from these terms stay below the gain. We have no proof of that, and so no bound below 1/6 for shapes with even a few missing edges.

NEW:
- **Few missing pairs (a short consequence of Theorem 51.1(b); found by reader B547, no second reader).** Let t corners be enough to meet every missing pair, V − t ≥ 7. Take these t corners away one after the other. An edge between two corners that stay remains an edge, so the shape Q that is left has all edges present. By (T1) and Lemma 1 of Addendum 50, taking away a corner v changes the degree by at most the number of hole tetrahedra at v, which is at most V − 4 + i_v (i_v = number of extra edges at v). Every extra edge was a missing pair before and is none afterwards, so all i_v together are at most M ≤ tV. Hence |d| ≤ (1/6 − 3.11·10⁻⁵)(V − t)² + t(V − 4) + M ≤ (1/6 − 3.11·10⁻⁵)V² + 2tV. This is below V²/6 by a fixed share of V² when t is less than about 1.5·10⁻⁵·V, in particular for any fixed number of missing pairs and V large.
- **Many missing pairs.** If M ≥ cV², then |d| ≤ (1/6 − c/12)V² by 12|d| ≤ 2V² − 7V − M (Addendum 50, section 3).
- **Open.** Everything between: shapes with fewer than order V² missing pairs that cannot be met by a very small share of the corners. There we do not know whether the losses from the terms above stay below the gain, and we have no constant below 1/6. So there is none for all shapes.

Reason: The old sentence is false: Theorem 51.1 and the taking away of corners give a constant below 1/6 when the missing pairs are few. Derivation: the text itself. Check of the last step: (V−t)² = V² − 2tV + t², t² ≤ tV, M ≤ tV, so the terms with t add up to at most (−1/3 + 1/6 + 1 + 1 + small)tV < 2tV. The one-corner step |d(P) − d(Q_v)| ≤ |N_v| held in all 8,238 shapes tested. This consequence is mine and nobody has read it; if you do not want to add it, use at least: '- **Open.** Whether the losses from these terms stay below the gain. We have no proof of that, and so no constant below 1/6 for all shapes.'

### 2.2 (follows from 2.1)
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
- Nothing for shapes in which some pair of corners is not joined by an edge, not even for one missing pair. The best bound for all shapes stays 1/6.

NEW:
- No constant below 1/6 for all shapes. Theorems 51.1 to 51.4 are stated and proved only when all edges are present; section 12.1 says what follows when very few pairs are missing. The best bound for all shapes stays 1/6.

Reason: 'Not even for one missing pair' is not true once 2.1 is seen. If the consequence is not added, drop only the words ', not even for one missing pair'.

### 2.3 (follows from 2.1)
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
If even one pair of corners is not joined by an edge, nothing here applies.

NEW:
If some pair of corners is not joined by an edge, the theorems here do not apply as they stand (section 12.1).

Reason: Same reason.

### 2.4 (follows from 2.1)
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
It says nothing about shapes in which some pairs of corners are not joined. With missing edges the question of a constant below 1/6 is **open** (section 12.1).

NEW:
It does not cover shapes in which some pairs of corners are not joined. For all shapes the question of a constant below 1/6 is **open** (section 12.1).

Reason: Same reason.

### 2.5 (REAL, wrong half-sentence)
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
So every missing pair pays at least 1/4, but all prices of broken rules are halved.

NEW:
So every missing pair pays at least 1/4, but the prices of the even pairs (Σ π) are halved. The prices of negative tetrahedra, (5/2)q, and of def stay as they are.

Reason: Compare Lemma 3: there (5/2)q + Σ def + (3/2)Σπ; here (5/2)q + Σ def + (3/4)Σπ. Only the third term is halved. In units: 21, 3.5, 1 become 10.5, 1.75, 0.5; 175 and 70·def are unchanged.

### 2.6 (SMALL, step not written out)
File: /home/claude/addenda/drafts/b-all-edges/README.md (old text occurs 1 time)

OLD:
Taking corners away in random order gives 2D ≥ V − 3 − M + Σ π(L), summed over the even pairs.

NEW:
Let V ≥ 7. Taking corners away in random order gives 2D ≥ V − 3 − M + Σ π(L), summed over the even pairs. (By Theorem 8 of Addendum 50 a step from s to s − 1 corners adds 1 + (even − I)/s to 2D. With m_s the average number of missing edges at s corners, the average of I/s is ((s − 2)/s)·m_s − m_(s−1). Summed over s = 6, …, V this is at most m_V − m_5 = M. The five corners at the start give 2 + [even].)

Reason: The inequality is called proved, but the reader sees no reason why the sum of all I/s is at most M. V ≥ 7 is needed for 3M − I ≥ 0.

### 1.1 (SMALL, says too much about Lean)
File: /home/claude/addenda/drafts/e-model-and-plane/README.md (old text occurs 1 time)

OLD:
We keep 27 in the statements, because that is the form that Lean has checked and that three readers have read.

NEW:
We keep 27 in the statements, because three readers have read them in that form, and Lean has checked Theorem 54.10 in that form.

Reason: Section 11 and the tag of 54.7 say that Lean covers 54.10 only; the old sentence speaks of 54.7 and 54.10.

### 3.1 (SMALL, one step not said)
File: /home/claude/addenda/drafts/f-smaller-theorems/PART1.md (old text occurs 1 time)

OLD:
All holes together have V(V − 5) inner triangles. ∎

NEW:
All holes together have V(V − 5) inner triangles. Different edges of degree 3 have different link triangles, because xyz is inner in the holes of both ends and in no third hole. So exactly E3 triangles are counted twice. ∎

Reason: The count needs that the map from edges of degree 3 to link triangles is one to one.

### 3.2 (SMALL, reason missing)
File: /home/claude/addenda/drafts/f-smaller-theorems/PART1.md (old text occurs 1 time)

OLD:
all tetrahedra of N_v at u have only these border sides at u; so uxyz is in N_v,

NEW:
by (c) with k = 3 the fan of (v,u) is one triangle with these three border sides; so uxyz is in N_v,

Reason: The old words do not exclude more tetrahedra at u; (c) does (k − 2 = 1, no extra edges).

### 3.3 (SMALL, reason missing for the second step)
File: /home/claude/addenda/drafts/f-smaller-theorems/PART1.md (old text occurs 1 time)

OLD:
Cut it off and repeat. B(K) = Σβ(v).

NEW:
Cut it off and repeat: what is left is again a ball glued in the form of a tree, without inner corners and edges, and in such a ball a corner with r border neighbours lies in exactly r − 2 tetrahedra. B(K) = Σβ(v).

Reason: (c) is stated for the hole of a shape, not for what is left after a cut.

## What I derived again
**Piece 1.** Lemmas 5.1, 5.2, the mirror and Lemma 5.3, each step. Remark 5.4: Lemma 5.2 uses "east" only for the two b's, so both forbidden patterns hold as stated; cases (i) and (ii) both close; no letter lies at the crossing height by general position. Program: all words over {a,b} of length up to 13 with every cut. Longest without a forbidden pattern: 8 runs if the word starts with a (abababab, cut after the 4th letter), 7 if it starts with b. So 9 runs always contain a pattern, and 8 is the best this argument gives for words (not shown to occur for real walls). Count: r arcs give (ab)^r, 2r runs, so r ≤ 4; Σk² ≤ 4·4·9|P||Q| = 144|P||Q|; 2·12 = 24. With 5 arcs: 2·√180 = 26.83, so 27. In sections 1.2 and 1.3 I found nothing wrong.

**Piece 2.** Formula (9) of Addendum 50 is quoted correctly. From Theorem 8: 2D = V − 3 − M + Σ_(s=6..V) 2m_s/s + Σπ ≥ V − 3 − M + Σπ. With (3/2)D ≥ (3/4)(V − 3 − M + Σπ) and the other half ≥ 0: 7 + 3/4 = 31/4, −9/4, M − 3M/4 = M/4, (3/4)Σπ. All as displayed. The number of hole pairs V(V − 4) − 2M + I is right.

**Piece 3.** Proposition 5.3 line by line (at most two critical corners; signs of the μ; the three tetrahedra around vu; converse; count) and the cutting of the hole tree.

**Program for pieces 2 and 3** (whole numbers and fractions): 8,238 random shapes with maps, 6 to 10 corners, some near cyclic; 5,166 of them with V ≥ 7 and missing pairs (up to 13), 1,908 with V ≥ 7 and all edges. Tested: (9), 2D ≥ V − 3 − M + Σπ, the displayed inequality and I ≤ 3M (both for V ≥ 7), the number of hole pairs, |d(P) − d(Q_v)| ≤ |N_v|, and for all edges present Proposition 5.3 with its count and the rebuilding of every hole from its link. No failure. Small shapes only, so this tests the formulas, not the size of the gain.

## Not checked
The shapes with M = V/3 and about V²/3 stars (V = 9, 12, 15) in 12.1: I did not build them; the page P883 is not on this disk. That one extra edge can lie in V − 3 hole tetrahedra agrees with the counts (k = V − 3 in (c)). I did not compare with the project pages. The reader numbers and tags I took as given.
