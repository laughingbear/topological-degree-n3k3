import JThm.Curves
import JThm.Count3

/-!
# Theorem J, Lemma 4: the count over pieces of the curve, and families sorted by `b`
-/
open Finset
namespace Shapes.JThm
open Shapes.Curve
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- a family in the chart, each member with one of its points -/
structure Fam (K : Conf P Q X) (M : Finset (P × Q × X)) (v : P × Q × X → ℝ × ℝ) : Prop where
  up : Up K
  at' : ∀ m ∈ M, At K m (v m)
  dis : Disj M

/-- the pieces of `κ` are separate stretches -/
def Sep {β ι : Type} (M : Finset β) (τ : β → ℝ) (κ : β → ι) : Prop := ∀ m1 ∈ M, ∀ m2 ∈ M, ∀ m3 ∈ M, τ m1 < τ m2 → τ m2 < τ m3 → κ m1 = κ m3 → κ m2 = κ m1

lemma Sep.apart {β ι : Type} {M : Finset β} {τ : β → ℝ} {κ : β → ι} (S : Sep M τ κ) (inj : ∀ m ∈ M, ∀ m' ∈ M, τ m = τ m' → m = m') {a a' b b' : β}
    (ha : a ∈ M) (ha' : a' ∈ M) (hb : b ∈ M) (hb' : b' ∈ M) (e : κ a = κ a') (f : κ b = κ b') (n : κ a ≠ κ b) :
    max (τ a) (τ a') < min (τ b) (τ b') ∨ max (τ b) (τ b') < min (τ a) (τ a') := by
  have ne : ∀ {x y}, x ∈ M → y ∈ M → κ x ≠ κ y → τ x ≠ τ y := fun hx hy h h' => h (by rw [inj _ hx _ hy h'])
  have n1 := ne ha hb n
  have n2 := ne ha' hb (by rwa [← e])
  have n3 := ne ha hb' (by rwa [← f])
  have n4 := ne ha' hb' (by rwa [← e, ← f])
  rcases lt_or_gt_of_ne n1 with h | h
  · left
    have h2 : τ a' < τ b := by
      by_contra hh; exact n (S a ha b hb a' ha' h (lt_of_le_of_ne (not_lt.mp hh) n2.symm) e).symm
    have h3 : τ a < τ b' := by
      by_contra hh; exact n ((S b' hb' a ha b hb (lt_of_le_of_ne (not_lt.mp hh) n3.symm) h f.symm).trans f.symm)
    have h4 : τ a' < τ b' := by
      by_contra hh; exact n (e.trans ((S b' hb' a' ha' b hb (lt_of_le_of_ne (not_lt.mp hh) n4.symm) h2 f.symm).trans f.symm))
    exact max_lt (lt_min h h3) (lt_min h2 h4)
  · right
    have h2 : τ b < τ a' := by
      by_contra hh; exact n ((S a' ha' b hb a ha (lt_of_le_of_ne (not_lt.mp hh) n2) h e.symm).trans e.symm).symm
    have h3 : τ b' < τ a := by
      by_contra hh; exact n (S b hb a ha b' hb' h (lt_of_le_of_ne (not_lt.mp hh) n3) f)
    have h4 : τ b' < τ a' := by
      by_contra hh; exact n (e.trans (S b hb a' ha' b' hb' h2 (lt_of_le_of_ne (not_lt.mp hh) n4) f))
    exact max_lt (lt_min h h2) (lt_min h3 h4)

variable {K : Conf P Q X} {M : Finset (P × Q × X)} {v : P × Q × X → ℝ × ℝ}

omit [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
lemma Fam.inj [Nonempty Q] (F : Fam K M v) : ∀ m ∈ M, ∀ m' ∈ M, (v m).2 = (v m').2 → m = m' := fun m hm m' hm' h => (F.at' m hm).same F.up (F.at' m' hm') h

omit [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
/-- two curves change their order in at most two pieces -/
lemma Fam.three [Nonempty Q] (F : Fam K M v) {ι : Type} {κ : P × Q × X → ι} (S : Sep M (fun m => (v m).2) κ) (i i' : P) (x x' : X) {a a' b b' c c' : P × Q × X}
    (ha : a ∈ M) (ha' : a' ∈ M) (hb : b ∈ M) (hb' : b' ∈ M) (hc : c ∈ M) (hc' : c' ∈ M) (ea : κ a = κ a') (eb : κ b = κ b') (ec : κ c = κ c')
    (ab : κ a ≠ κ b) (ac : κ a ≠ κ c) (bc : κ b ≠ κ c)
    (d1 : B K i x (v a).2 < B K i' x' (v a).2) (d1' : B K i' x' (v a').2 < B K i x (v a').2) (d2 : B K i x (v b).2 < B K i' x' (v b).2) (d2' : B K i' x' (v b').2 < B K i x (v b').2)
    (d3 : B K i x (v c).2 < B K i' x' (v c).2) (d3' : B K i' x' (v c').2 < B K i x (v c').2) : False := by
  have m1 : ∀ p q : ℝ, min p q ≤ p ∧ p ≤ max p q := fun p q => ⟨min_le_left _ _, le_max_left _ _⟩
  have m2 : ∀ p q : ℝ, min p q ≤ q ∧ q ≤ max p q := fun p q => ⟨min_le_right _ _, le_max_right _ _⟩
  have mm : ∀ p q : ℝ, min p q ≤ max p q := fun p q => (m1 p q).1.trans (m1 p q).2
  have q1 := S.apart F.inj ha ha' hb hb' ea eb ab
  have q2 := S.apart F.inj ha ha' hc hc' ea ec ac
  have q3 := S.apart F.inj hb hb' hc hc' eb ec bc
  have go := fun {l1 h1 l2 h2 l3 h3 u1 u1' u2 u2' u3 u3' : ℝ} (o1 : h1 < l2) (o2 : h2 < l3) => @two_pieces P Q X _ _ K F.up i i' x x' l1 h1 l2 h2 l3 h3 o1 o2 u1 u1' u2 u2' u3 u3'
  rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3
  · exact go q1 q3 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d1 d1' d2 d2' d3 d3'
  · exact go q2 q3 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d1 d1' d3 d3' d2 d2'
  · exact absurd (((q1.trans_le (mm _ _)).trans q3).trans_le (mm _ _)) (by have := q2.trans_le (mm _ _); exact not_lt.mpr this.le)
  · exact go q2 q1 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d3 d3' d1 d1' d2 d2'
  · exact go q1 q2 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d2 d2' d1 d1' d3 d3'
  · exact absurd (((q1.trans_le (mm _ _)).trans q2).trans_le (mm _ _)) (by have := q3.trans_le (mm _ _); exact not_lt.mpr this.le)
  · exact go q3 q2 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d2 d2' d3 d3' d1 d1'
  · exact go q3 q1 (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) (m1 _ _) (m2 _ _) d3 d3' d2 d2' d1 d1'

omit [Fintype Q] in
/-- counting events by their names -/
lemma by_names {ι ε W : Type} [Fintype W] [DecidableEq ι] (S : Finset (Q × ι)) (ev : Q × ι → Finset ε) (nam : ε → W) (b : ℕ)
    (inj : ∀ s ∈ S, Set.InjOn nam (ev s)) (hb : ∀ c, (S.filter fun s => s.2 = c).card ≤ b)
    (two : ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ s3 ∈ S, ∀ e1 ∈ ev s1, ∀ e2 ∈ ev s2, ∀ e3 ∈ ev s3, nam e1 = nam e2 → nam e1 = nam e3 → s1.2 ≠ s2.2 → s1.2 ≠ s3.2 → s2.2 ≠ s3.2 → False) :
    ∑ s ∈ S, (ev s).card ≤ 2 * b * Fintype.card W := by
  classical
  have h1 : ∀ s ∈ S, (ev s).card ≤ ∑ w : W, if ∃ e ∈ ev s, nam e = w then 1 else 0 := fun s hs => by
    rw [← card_filter, ← card_image_of_injOn (inj s hs)]
    refine card_le_card fun w hw => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _, e, he, rfl⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h2 : ∀ w ∈ (univ : Finset W), (∑ s ∈ S, if ∃ e ∈ ev s, nam e = w then 1 else 0) ≤ 2 * b := fun w _ => by
    rw [← card_filter]
    set T := S.filter fun s => ∃ e ∈ ev s, nam e = w with hT
    have c2 : (T.image fun s => s.2).card ≤ 2 := by
      by_contra hh; push Not at hh
      obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp hh
      obtain ⟨s1, t1, rfl⟩ := mem_image.mp hx
      obtain ⟨s2, t2, rfl⟩ := mem_image.mp hy
      obtain ⟨s3, t3, rfl⟩ := mem_image.mp hz
      obtain ⟨r1, e1, f1, g1⟩ := mem_filter.mp t1
      obtain ⟨r2, e2, f2, g2⟩ := mem_filter.mp t2
      obtain ⟨r3, e3, f3, g3⟩ := mem_filter.mp t3
      exact two s1 r1 s2 r2 s3 r3 e1 f1 e2 f2 e3 f3 (g1.trans g2.symm) (g1.trans g3.symm) xy xz yz
    have := card_le_mul_card_image (f := fun s : Q × ι => s.2) T b fun c _ => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hb c)
    calc T.card ≤ b * _ := this
      _ ≤ b * 2 := Nat.mul_le_mul_left _ c2
      _ = 2 * b := mul_comm _ _
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **Lemma 4**: at most `N` slots (a vector `b` together with a piece), at most `b` vectors in a piece -/
theorem lemma4 [Nonempty Q] (F : Fam K M v) {ι : Type} [DecidableEq ι] {κ : P × Q × X → ι} (S : Sep M (fun m => (v m).2) κ) (n N b : ℕ)
    (hP : Fintype.card P ≤ n) (hX : Fintype.card X ≤ n) (hN : (M.image fun m => (m.2.1, κ m)).card ≤ N)
    (hb : ∀ c, ((M.filter fun m => κ m = c).image fun m => m.2.1).card ≤ b) :
    ∃ T3 T4 : ℝ, 0 ≤ T3 ∧ 0 ≤ T4 ∧ (M.card : ℝ) ≤ 60 * N + T3 + T4 ∧ T3 ^ 3 ≤ 160 * N ^ 2 * b * n ^ 3 ∧ T4 ^ 4 ≤ 120 * N ^ 3 * b * n ^ 4 := by
  classical
  let bel : P × Q × X → P × Q × X → P × Q × X → Prop := fun i k l => (v l).1 ≤ B K i.1 k.2.2 (v l).2
  let Sl := M.image fun m => (m.2.1, κ m)
  let Z : Q × ι → Finset (P × Q × X) := fun s => M.filter fun m => (m.2.1, κ m) = s
  have zm : ∀ {s m}, m ∈ Z s → m ∈ M ∧ m.2.1 = s.1 ∧ κ m = s.2 := fun {s m} h => by
    obtain ⟨h1, h2⟩ := mem_filter.mp h; exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  -- in one slot a member is known by its label or by its hub
  have byP : ∀ {s m m'}, m ∈ Z s → m' ∈ Z s → m.1 = m'.1 → m = m' := fun {s m m'} h h' e => by
    by_contra hn; exact (F.dis m (zm h).1 m' (zm h').1 hn).1 ⟨e, (zm h).2.1.trans (zm h').2.1.symm⟩
  have byX : ∀ {s m m'}, m ∈ Z s → m' ∈ Z s → m.2.2 = m'.2.2 → m = m' := fun {s m m'} h h' e => by
    by_contra hn; exact (F.dis m (zm h).1 m' (zm h').1 hn).2.2 ⟨(zm h).2.1.trans (zm h').2.1.symm, e⟩
  -- Fact 1 in terms of the curves
  have lab : ∀ {m}, m ∈ M → ∀ y, (v m).1 ≤ B K m.1 y (v m).2 := fun {m} h y =>
    not_lt.mp fun hh => absurd ((pos_iff F.up _ _ _).mpr hh) (not_lt.mpr ((F.at' m h).le y))
  have hub : ∀ {m}, m ∈ M → ∀ i, i ≠ m.1 → B K i m.2.2 (v m).2 < (v m).1 := fun {m} h i hi => (pos_iff F.up _ _ _).mp ((F.at' m h).above hi)
  have hb' : ∀ c, (Sl.filter fun s => s.2 = c).card ≤ b := fun c => by
    refine le_trans (card_le_card_of_injOn (fun s => s.1) (fun s hs => ?_) ?_) (hb c)
    · obtain ⟨h1, h2⟩ := mem_filter.mp hs
      obtain ⟨m, hm, rfl⟩ := mem_image.mp h1
      exact mem_coe.mpr (mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, h2⟩, rfl⟩)
    · intro s hs s' hs' h
      exact Prod.ext h ((mem_filter.mp hs).2.trans (mem_filter.mp hs').2.symm)
  -- events (1)
  have c1 : ∑ s ∈ Sl, (ev1 (Z s) bel).card ≤ 2 * b * n ^ 3 := by
    refine (by_names Sl (fun s => ev1 (Z s) bel) (fun e => (e.1.1, e.2.1.1, e.2.2.2.2)) b ?_ hb' ?_).trans ?_
    · rintro s _ ⟨i, i', k⟩ he ⟨j, j', l⟩ hf h
      simp only [ev1, coe_filter, mem_product, Set.mem_setOf_eq, Prod.mk.injEq] at he hf h ⊢
      exact ⟨byP he.1.1 hf.1.1 h.1, byP he.1.2.1 hf.1.2.1 h.2.1, byX he.1.2.2 hf.1.2.2 h.2.2⟩
    · rintro s1 _ s2 _ s3 _ ⟨i, i', k⟩ h1 ⟨j, j', l⟩ h2 ⟨g, g', o⟩ h3 e2 e3 n12 n13 n23
      simp only [ev1, mem_filter, mem_product, Prod.mk.injEq] at h1 h2 h3 e2 e3
      obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h1
      obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := h2
      obtain ⟨⟨d1, d2, d3⟩, d4, d5⟩ := h3
      have za := zm a1; have za' := zm a2; have zb := zm b1; have zb' := zm b2; have zd := zm d1; have zd' := zm d2
      simp only [bel] at a4 a5 b4 b5 d4 d5
      rw [← e2.1, ← e2.2.2] at b4; rw [← e2.2.1, ← e2.2.2] at b5
      rw [← e3.1, ← e3.2.2] at d4; rw [← e3.2.1, ← e3.2.2] at d5
      have lb := lab zb.1 k.2.2; have lb' := lab zb'.1 k.2.2; have ld := lab zd.1 k.2.2; have ld' := lab zd'.1 k.2.2
      rw [← e2.1] at lb; rw [← e2.2.1] at lb'; rw [← e3.1] at ld; rw [← e3.2.1] at ld'
      exact F.three S i.1 i'.1 k.2.2 k.2.2 za'.1 za.1 zb'.1 zb.1 zd'.1 zd.1 (za'.2.2.trans za.2.2.symm) (zb'.2.2.trans zb.2.2.symm) (zd'.2.2.trans zd.2.2.symm)
        (by rw [za'.2.2, zb'.2.2]; exact n12) (by rw [za'.2.2, zd'.2.2]; exact n13) (by rw [zb'.2.2, zd'.2.2]; exact n23)
        ((not_le.mp a4).trans_le (lab za'.1 _)) ((not_le.mp a5).trans_le (lab za.1 _)) ((not_le.mp b4).trans_le lb') ((not_le.mp b5).trans_le lb)
        ((not_le.mp d4).trans_le ld') ((not_le.mp d5).trans_le ld)
    · rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul_left _ ?_
      calc _ ≤ n * (n * n) := Nat.mul_le_mul hP (Nat.mul_le_mul hP hX)
        _ = n ^ 3 := by ring
  -- events (2)
  have c2 : ∑ s ∈ Sl, (ev2 (Z s) bel).card ≤ 2 * b * n ^ 3 := by
    refine (by_names Sl (fun s => ev2 (Z s) bel) (fun e => (e.1.1, e.2.1.2.2, e.2.2.2.2)) b ?_ hb' ?_).trans ?_
    · rintro s _ ⟨i, i', k⟩ he ⟨j, j', l⟩ hf h
      simp only [ev2, coe_filter, mem_product, Set.mem_setOf_eq, Prod.mk.injEq] at he hf h ⊢
      exact ⟨byP he.1.1 hf.1.1 h.1, byX he.1.2.1 hf.1.2.1 h.2.1, byX he.1.2.2 hf.1.2.2 h.2.2⟩
    · rintro s1 _ s2 _ s3 _ ⟨i, k, k'⟩ h1 ⟨j, l, l'⟩ h2 ⟨g, o, o'⟩ h3 e2 e3 n12 n13 n23
      simp only [ev2, mem_filter, mem_product, Prod.mk.injEq] at h1 h2 h3 e2 e3
      obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := h1
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, b6, b7⟩ := h2
      obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, d7⟩ := h3
      have za := zm a2; have za' := zm a3; have zb := zm b2; have zb' := zm b3; have zd := zm d2; have zd' := zm d3
      simp only [bel] at a4 a5 b4 b5 d4 d5
      rw [← e2.1, ← e2.2.1] at b4; rw [← e2.1, ← e2.2.2] at b5
      rw [← e3.1, ← e3.2.1] at d4; rw [← e3.1, ← e3.2.2] at d5
      have ha := hub za.1 i.1 (fun h => a6 (byP a1 a2 h)); have ha' := hub za'.1 i.1 (fun h => a7 (byP a1 a3 h))
      have hb := hub zb.1 j.1 (fun h => b6 (byP b1 b2 h)); have hb' := hub zb'.1 j.1 (fun h => b7 (byP b1 b3 h))
      have hd := hub zd.1 g.1 (fun h => d6 (byP d1 d2 h)); have hd' := hub zd'.1 g.1 (fun h => d7 (byP d1 d3 h))
      rw [← e2.1, ← e2.2.1] at hb; rw [← e2.1, ← e2.2.2] at hb'
      rw [← e3.1, ← e3.2.1] at hd; rw [← e3.1, ← e3.2.2] at hd'
      exact F.three S i.1 i.1 k.2.2 k'.2.2 za.1 za'.1 zb.1 zb'.1 zd.1 zd'.1 (za.2.2.trans za'.2.2.symm) (zb.2.2.trans zb'.2.2.symm) (zd.2.2.trans zd'.2.2.symm)
        (by rw [za.2.2, zb.2.2]; exact n12) (by rw [za.2.2, zd.2.2]; exact n13) (by rw [zb.2.2, zd.2.2]; exact n23)
        (ha.trans_le a5) (ha'.trans_le a4) (hb.trans_le b5) (hb'.trans_le b4) (hd.trans_le d5) (hd'.trans_le d4)
    · rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul_left _ ?_
      calc _ ≤ n * (n * n) := Nat.mul_le_mul hP (Nat.mul_le_mul hX hX)
        _ = n ^ 3 := by ring
  -- events (3)
  have c3 : ∑ s ∈ Sl, (ev3 (Z s) bel).card ≤ 2 * b * n ^ 4 := by
    refine (by_names Sl (fun s => ev3 (Z s) bel) (fun e => (e.1.1, e.2.1.2.2, e.2.2.1.1, e.2.2.2.2.2)) b ?_ hb' ?_).trans ?_
    · rintro s _ ⟨i, i', k, k'⟩ he ⟨j, j', l, l'⟩ hf h
      simp only [ev3, coe_filter, mem_product, Set.mem_setOf_eq, Prod.mk.injEq] at he hf h ⊢
      exact ⟨byP he.1.1 hf.1.1 h.1, byX he.1.2.1 hf.1.2.1 h.2.1, byP he.1.2.2.1 hf.1.2.2.1 h.2.2.1, byX he.1.2.2.2 hf.1.2.2.2 h.2.2.2⟩
    · rintro s1 _ s2 _ s3 _ ⟨i, k, l, h⟩ h1 ⟨i2, k2, l2, h2'⟩ h2 ⟨i3, k3, l3, h3'⟩ h3 e2 e3 n12 n13 n23
      simp only [ev3, mem_filter, mem_product, Prod.mk.injEq] at h1 h2 h3 e2 e3
      obtain ⟨⟨_, _, a3, a3'⟩, a4, a5⟩ := h1
      obtain ⟨⟨_, _, b3, b3'⟩, b4, b5⟩ := h2
      obtain ⟨⟨_, _, d3, d3'⟩, d4, d5⟩ := h3
      have za := zm a3; have za' := zm a3'; have zb := zm b3; have zb' := zm b3'; have zd := zm d3; have zd' := zm d3'
      simp only [bel] at a4 a5 b4 b5 d4 d5
      have ha := hub za'.1 l.1 (fun e => a4 (by rw [byP a3 a3' e]; exact a5))
      have hb := hub zb'.1 l2.1 (fun e => b4 (by rw [byP b3 b3' e]; exact b5))
      have hd := hub zd'.1 l3.1 (fun e => d4 (by rw [byP d3 d3' e]; exact d5))
      have lb := lab zb.1 h2'.2.2; have ld := lab zd.1 h3'.2.2
      rw [← e2.1, ← e2.2.1] at b4 b5; rw [← e3.1, ← e3.2.1] at d4 d5
      rw [← e2.2.2.1, ← e2.2.2.2] at hb lb; rw [← e3.2.2.1, ← e3.2.2.2] at hd ld
      exact F.three S i.1 l.1 k.2.2 h.2.2 za.1 za'.1 zb.1 zb'.1 zd.1 zd'.1 (za.2.2.trans za'.2.2.symm) (zb.2.2.trans zb'.2.2.symm) (zd.2.2.trans zd'.2.2.symm)
        (by rw [za.2.2, zb.2.2]; exact n12) (by rw [za.2.2, zd.2.2]; exact n13) (by rw [zb.2.2, zd.2.2]; exact n23)
        ((not_le.mp a4).trans_le (lab za.1 _)) (ha.trans_le a5) ((not_le.mp b4).trans_le lb) (hb.trans_le b5) ((not_le.mp d4).trans_le ld) (hd.trans_le d5)
    · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul_left _ ?_
      calc _ ≤ n * (n * (n * n)) := Nat.mul_le_mul hP (Nat.mul_le_mul hX (Nat.mul_le_mul hP hX))
        _ = n ^ 4 := by ring
  -- summing up
  let S3 := Sl.filter fun s => (Z s).card ^ 3 ≤ 40 * ((ev1 (Z s) bel).card + (ev2 (Z s) bel).card)
  let S4 := Sl.filter fun s => (Z s).card ^ 4 ≤ 60 * (ev3 (Z s) bel).card
  have sub : ∀ T ⊆ Sl, ((T.card : ℝ)) ≤ N := fun T hT => by exact_mod_cast (card_le_card hT).trans hN
  have pw : ∀ T ⊆ Sl, ∀ r : ℕ, (∑ s ∈ T, ((Z s).card : ℝ)) ^ (r + 1) ≤ (N : ℝ) ^ r * ∑ s ∈ T, ((Z s).card : ℝ) ^ (r + 1) := fun T hT r => by
    have hsum : (0 : ℝ) ≤ ∑ s ∈ T, ((Z s).card : ℝ) ^ (r + 1) := sum_nonneg fun _ _ => by positivity
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    have t0 : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
    have := pow_sum_div_card_le_sum_pow (s := T) (f := fun s => ((Z s).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) r
    rw [div_le_iff₀ (by positivity)] at this
    calc _ ≤ _ := this
      _ = (T.card : ℝ) ^ r * ∑ s ∈ T, ((Z s).card : ℝ) ^ (r + 1) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0.le (sub T hT) r) hsum
  refine ⟨∑ s ∈ S3, ((Z s).card : ℝ), ∑ s ∈ S4, ((Z s).card : ℝ), sum_nonneg fun _ _ => Nat.cast_nonneg _, sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · have e : M.card = ∑ s ∈ Sl, (Z s).card := card_eq_sum_card_image (fun m => (m.2.1, κ m)) M
    have : ∀ s ∈ Sl, (Z s).card ≤ 60 + (if (Z s).card ^ 3 ≤ 40 * ((ev1 (Z s) bel).card + (ev2 (Z s) bel).card) then (Z s).card else 0) +
        if (Z s).card ^ 4 ≤ 60 * (ev3 (Z s) bel).card then (Z s).card else 0 := fun s _ => by
      rcases lemma3 (Z s) bel with h | h | h
      · omega
      · rw [if_pos h]; omega
      · rw [if_pos h]; omega
    have t := sum_le_sum this
    rw [← e, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, ← sum_filter] at t
    have t' := (Nat.cast_le (α := ℝ)).mpr t
    push_cast at t'
    have := sub Sl subset_rfl
    show (M.card : ℝ) ≤ 60 * N + ∑ s ∈ S3, ((Z s).card : ℝ) + ∑ s ∈ S4, ((Z s).card : ℝ)
    linarith
  · refine (pw S3 (filter_subset _ _) 2).trans ?_
    have : ∑ s ∈ S3, (Z s).card ^ 3 ≤ 40 * (2 * b * n ^ 3 + 2 * b * n ^ 3) := by
      calc _ ≤ ∑ s ∈ S3, 40 * ((ev1 (Z s) bel).card + (ev2 (Z s) bel).card) := sum_le_sum fun s hs => (mem_filter.mp hs).2
        _ ≤ ∑ s ∈ Sl, 40 * ((ev1 (Z s) bel).card + (ev2 (Z s) bel).card) := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; exact Nat.mul_le_mul_left _ (Nat.add_le_add c1 c2)
    have t := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at t
    calc _ ≤ (N : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring
  · refine (pw S4 (filter_subset _ _) 3).trans ?_
    have : ∑ s ∈ S4, (Z s).card ^ 4 ≤ 60 * (2 * b * n ^ 4) := by
      calc _ ≤ ∑ s ∈ S4, 60 * (ev3 (Z s) bel).card := sum_le_sum fun s hs => (mem_filter.mp hs).2
        _ ≤ ∑ s ∈ Sl, 60 * (ev3 (Z s) bel).card := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ c3
    have t := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at t
    calc _ ≤ (N : ℝ) ^ 3 * _ := mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring

/-- **families sorted by `b`**, with numbers -/
theorem sorted4 [Nonempty Q] (F : Fam K M v) (S : Sorted M v) (n : ℕ) (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) :
    ∃ T3 T4 : ℝ, 0 ≤ T3 ∧ 0 ≤ T4 ∧ (M.card : ℝ) ≤ 60 * n + T3 + T4 ∧ T3 ^ 3 ≤ 160 * n ^ 5 ∧ T4 ^ 4 ≤ 120 * n ^ 7 := by
  have a1 : (M.image fun m => (m.2.1, m.2.1)).card ≤ n := by
    refine le_trans (card_le_card_of_injOn (fun s => s.1) (fun s _ => mem_coe.mpr (mem_univ _)) ?_) (card_univ.trans_le hQ)
    intro s hs s' hs' h
    obtain ⟨m, _, rfl⟩ := mem_image.mp (mem_coe.mp hs)
    obtain ⟨m', _, rfl⟩ := mem_image.mp (mem_coe.mp hs')
    exact Prod.ext h h
  have a2 : ∀ c, ((M.filter fun m => m.2.1 = c).image fun m => m.2.1).card ≤ 1 := fun c => by
    refine card_le_one.mpr fun q hq q' hq' => ?_
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
    obtain ⟨m', hm', rfl⟩ := mem_image.mp hq'
    exact (mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm
  obtain ⟨T3, T4, h1, h2, h3, h4, h5⟩ := lemma4 F (κ := fun m => m.2.1) (fun m1 h1 m2 h2 m3 h3 a b e => S m1 h1 m2 h2 m3 h3 a b e) n n 1 hP hX a1 a2
  refine ⟨T3, T4, h1, h2, h3, h4.trans (le_of_eq ?_), h5.trans (le_of_eq ?_)⟩
  · push_cast; ring
  · push_cast; ring
end Shapes.JThm
#print axioms Shapes.JThm.sorted4
