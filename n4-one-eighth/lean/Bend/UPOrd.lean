import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-!
# P1128, Theorem A, the order part: three levels of nested tables contain a regular Z table or its mirror table
Written with an ultrafilter in place of Ramsey's theorem.
-/
open Filter
namespace Shapes.UP

local notation "u" => (hyperfilter ℕ : Ultrafilter ℕ)

/-- place of the pair (row digit `x`, column digit `z`): row first if `w`, else column first -/
def vl (w x z : Bool) : ℕ := if w then 2 * x.toNat + z.toNat else 2 * z.toNat + x.toNat

variable {Ω : Type*} [LinearOrder Ω]

/-- the 2 x 2 table with rows `I false, I true` and columns `J false, J true` is in the order given by `w` -/
def Can (w : Bool) (c : ℕ → ℕ → Ω) (I J : Bool → ℕ) : Prop := ∀ x z x' z', vl w x z < vl w x' z' → c (I x) (J z) < c (I x') (J z')

lemma can_t {c : ℕ → ℕ → Ω} {I J : Bool → ℕ} (h1 : c (I false) (J false) < c (I false) (J true)) (h2 : c (I false) (J true) < c (I true) (J false))
    (h3 : c (I true) (J false) < c (I true) (J true)) : Can true c I J := by
  intro x z x' z' h
  cases x <;> cases z <;> cases x' <;> cases z' <;> simp [vl] at h <;>
    first | assumption | exact h1.trans h2 | exact h2.trans h3 | exact (h1.trans h2).trans h3

lemma can_f {c : ℕ → ℕ → Ω} {I J : Bool → ℕ} (h1 : c (I false) (J false) < c (I true) (J false)) (h2 : c (I true) (J false) < c (I false) (J true))
    (h3 : c (I false) (J true) < c (I true) (J true)) : Can false c I J := by
  intro x z x' z' h
  cases x <;> cases z <;> cases x' <;> cases z' <;> simp [vl] at h <;>
    first | assumption | exact h1.trans h2 | exact h2.trans h3 | exact (h1.trans h2).trans h3

/-- `i, i'` in this order if `s`, else the other way round -/
def pk (s : Bool) (i i' : ℕ) (x : Bool) : ℕ := if s = x then i' else i

abbrev Ty := Bool × Bool × Bool

/-- the type of a table: for `u`-almost all `i`, then `i'`, then `j`, then `j'` the 2 x 2 table is in the order `w` after the directions `s`, `t` are applied -/
def Has (c : ℕ → ℕ → Ω) (T : Ty) : Prop := ∀ᶠ i in u, ∀ᶠ i' in u, ∀ᶠ j in u, ∀ᶠ j' in u, Can T.1 c (pk T.2.1 i i') (pk T.2.2 j j')

lemma ne_ev (i : ℕ) : ∀ᶠ j in u, i ≠ j := by
  have : ({i} : Set ℕ)ᶜ ∈ hyperfilter ℕ := compl_mem_hyperfilter_of_finite (Set.finite_singleton i)
  filter_upwards [this] with j hj e
  exact hj (by simp [e])

/-- one of two directions holds almost always -/
lemma dich1 (p : ℕ → Prop) : ∃ s : Bool, ∀ᶠ i in u, (p i ↔ s = true) := by
  rcases (u : Ultrafilter ℕ).em p with h | h
  · exact ⟨true, h.mono fun i hi => by simp [hi]⟩
  · exact ⟨false, h.mono fun i hi => by simp [hi]⟩

lemma fconst {κ : Type*} [Finite κ] (g : ℕ → κ) : ∃ v, ∀ᶠ i in u, g i = v := by
  obtain ⟨v, hv⟩ := Ultrafilter.eq_pure_of_finite ((u : Ultrafilter ℕ).map g)
  refine ⟨v, ?_⟩
  have : {v} ∈ (u : Ultrafilter ℕ).map g := by rw [hv]; exact Set.mem_singleton v
  exact this

lemma dich3 (p : ℕ → ℕ → ℕ → Prop) : ∃ s : Bool, ∀ᶠ i in u, ∀ᶠ j in u, ∀ᶠ k in u, (p i j k ↔ s = true) := by
  choose f hf using fun i j => dich1 (p i j)
  choose g hg using fun i => fconst (f i)
  obtain ⟨s, hs⟩ := fconst g
  refine ⟨s, hs.mono fun i hi => (hg i).mono fun j hj => ?_⟩
  rw [← hi, ← hj]; exact hf i j

lemma dich4 (p : ℕ → ℕ → ℕ → ℕ → Prop) : ∃ s : Bool, ∀ᶠ i in u, ∀ᶠ j in u, ∀ᶠ k in u, ∀ᶠ l in u, (p i j k l ↔ s = true) := by
  choose f hf using fun i => dich3 (p i)
  obtain ⟨s, hs⟩ := fconst f
  exact ⟨s, hs.mono fun i hi => by rw [← hi]; exact hf i⟩

lemma has_ex {c : ℕ → ℕ → Ω} (inj : ∀ i j i' j', c i j = c i' j' → i = i' ∧ j = j') : ∃ T, Has c T := by
  obtain ⟨s, hs⟩ := dich3 fun i i' j => c i j < c i' j
  obtain ⟨t, ht⟩ := dich3 fun i j j' => c i j < c i j'
  obtain ⟨w, hw⟩ := dich4 fun i i' j j' => c (pk s i i' false) (pk t j j' true) < c (pk s i i' true) (pk t j j' false)
  refine ⟨(w, s, t), ?_⟩
  filter_upwards [hs, ht, hw] with i s1 t1 w1
  filter_upwards [s1, ht, w1, ne_ev i] with i' s2 t2 w2 ii
  filter_upwards [s2, t1, t2, w2] with j s3 t3 t4 w3
  filter_upwards [s2, t3, t4, w3, ne_ev j] with j' s5 t5 t6 w5 jj
  have r1 : c i j ≠ c i' j := fun e => ii (inj _ _ _ _ e).1
  have r2 : c i j' ≠ c i' j' := fun e => ii (inj _ _ _ _ e).1
  have r3 : c i j ≠ c i j' := fun e => jj (inj _ _ _ _ e).2
  have r4 : c i' j ≠ c i' j' := fun e => jj (inj _ _ _ _ e).2
  have r5 : c i j ≠ c i' j' := fun e => ii (inj _ _ _ _ e).1
  have r6 : c i j' ≠ c i' j := fun e => ii (inj _ _ _ _ e).1
  cases w
  · apply can_f <;> cases s <;> cases t <;> simp [pk] at s3 s5 t5 t6 w5 ⊢ <;> first | assumption | (exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))) | (exact lt_of_le_of_ne (by assumption) (by assumption))
  · apply can_t <;> cases s <;> cases t <;> simp [pk] at s3 s5 t5 t6 w5 ⊢ <;> first | assumption | (exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))) | (exact lt_of_le_of_ne (by assumption) (by assumption))

lemma has_can {c : ℕ → ℕ → Ω} {T : Ty} (h : Has c T) : ∃ I J, Can T.1 c I J := by
  obtain ⟨i, h⟩ := h.exists
  obtain ⟨i', h⟩ := h.exists
  obtain ⟨j, h⟩ := h.exists
  obtain ⟨j', h⟩ := h.exists
  exact ⟨_, _, h⟩

/-- four tables of one type with common rows and common columns -/
lemma lower {R : Bool → Bool → ℕ → ℕ → Ω} {T : Ty} (h : ∀ p q, Has (R p q) T) : ∃ I J : Bool → Bool → ℕ, ∀ p q, Can T.1 (R p q) (I p) (J q) := by
  have rows : ∀ p, ∃ I : Bool → ℕ, ∀ q, ∀ᶠ j in u, ∀ᶠ j' in u, Can T.1 (R p q) I (pk T.2.2 j j') := fun p => by
    obtain ⟨i, h1, h2⟩ := ((h p false).and (h p true)).exists
    obtain ⟨i', h1, h2⟩ := (h1.and h2).exists
    exact ⟨_, fun q => by cases q <;> assumption⟩
  choose I hI using rows
  have cols : ∀ q, ∃ J : Bool → ℕ, ∀ p, Can T.1 (R p q) (I p) J := fun q => by
    obtain ⟨j, h1, h2⟩ := ((hI false q).and (hI true q)).exists
    obtain ⟨j', h1, h2⟩ := (h1.and h2).exists
    exact ⟨_, fun p => by cases p <;> assumption⟩
  choose J hJ using cols
  exact ⟨I, J, fun p q => hJ q p⟩

/-- the order of the pairs of a table with three levels: the first level at which two pairs differ decides -/
def Lx {Ω : Type*} [LT Ω] (c1 : ℕ → ℕ → Ω) (c2 : ℕ × ℕ → ℕ × ℕ → Ω) (c3 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Ω) (a b a' b' : ℕ × ℕ × ℕ) : Prop :=
  c1 a.1 b.1 < c1 a'.1 b'.1 ∨ (a.1 = a'.1 ∧ b.1 = b'.1 ∧ (c2 (a.1, a.2.1) (b.1, b.2.1) < c2 (a'.1, a'.2.1) (b'.1, b'.2.1) ∨
    (a.2.1 = a'.2.1 ∧ b.2.1 = b'.2.1 ∧ c3 a b < c3 a' b')))

/-- place in the regular 4 x 4 table: row `(x, y)`, column `(z, v)` -/
def v4 (w x y z v : Bool) : ℕ := 4 * vl w x z + vl w y v

lemma v4_cases {w x y z v x' y' z' v' : Bool} (h : v4 w x y z v < v4 w x' y' z' v') : vl w x z < vl w x' z' ∨ (x = x' ∧ z = z' ∧ vl w y v < vl w y' v') := by
  revert h; cases w <;> cases x <;> cases y <;> cases z <;> cases v <;> cases x' <;> cases y' <;> cases z' <;> cases v' <;> decide

theorem order_inf {c1 : ℕ → ℕ → Ω} {c2 : ℕ × ℕ → ℕ × ℕ → Ω} {c3 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Ω}
    (h1 : ∀ i j i' j', c1 i j = c1 i' j' → i = i' ∧ j = j') (h2 : ∀ i j i' j', c2 i j = c2 i' j' → i = i' ∧ j = j')
    (h3 : ∀ i j i' j', c3 i j = c3 i' j' → i = i' ∧ j = j') :
    ∃ w, ∃ a b : Bool → Bool → ℕ × ℕ × ℕ, ∀ x y z v x' y' z' v', v4 w x y z v < v4 w x' y' z' v' → Lx c1 c2 c3 (a x y) (b z v) (a x' y') (b z' v') := by
  obtain ⟨T1, t1⟩ := has_ex h1
  have q2 : ∀ i j, ∃ T, Has (fun k l => c2 (i, k) (j, l)) T := fun i j => has_ex fun k l k' l' e => by
    have := h2 _ _ _ _ e; simpa using this
  choose T2 t2 using q2
  have q3 : ∀ i j : ℕ × ℕ, ∃ T, Has (fun k l => c3 (i.1, i.2, k) (j.1, j.2, l)) T := fun i j => has_ex fun k l k' l' e => by
    have := h3 _ _ _ _ e; simpa using this
  choose T3 t3 using q3
  -- the common types
  obtain ⟨V2, v2⟩ : ∃ V, ∀ᶠ i in u, ∀ᶠ j in u, T2 i j = V := by
    choose f hf using fun i => fconst (T2 i)
    obtain ⟨V, hV⟩ := fconst f
    exact ⟨V, hV.mono fun i hi => by rw [← hi]; exact hf i⟩
  obtain ⟨V3, v3⟩ : ∃ V, ∀ᶠ i in u, ∀ᶠ j in u, ∀ᶠ k in u, ∀ᶠ l in u, T3 (i, k) (j, l) = V := by
    choose f hf using fun i j k => fconst fun l => T3 (i, k) (j, l)
    choose f' hf' using fun i j => fconst (f i j)
    choose f'' hf'' using fun i => fconst (f' i)
    obtain ⟨V, hV⟩ := fconst f''
    refine ⟨V, hV.mono fun i hi => (hf'' i).mono fun j hj => (hf' i j).mono fun k hk => ?_⟩
    rw [← hi, ← hj, ← hk]; exact hf i j k
  -- levels 1 and 2
  by_cases c12 : T1.1 = V2.1
  · obtain ⟨i0, i1, j0, j1, C, F⟩ : ∃ i0 i1 j0 j1, Can T1.1 c1 (pk T1.2.1 i0 i1) (pk T1.2.2 j0 j1) ∧ (T2 i0 j0 = V2 ∧ T2 i0 j1 = V2 ∧ T2 i1 j0 = V2 ∧ T2 i1 j1 = V2) := by
      obtain ⟨i0, a1, a2⟩ := (t1.and v2).exists
      obtain ⟨i1, a1, a3⟩ := (a1.and v2).exists
      obtain ⟨j0, a1, a4, a5⟩ := (a1.and (a2.and a3)).exists
      obtain ⟨j1, a1, a6, a7⟩ := (a1.and (a2.and a3)).exists
      exact ⟨i0, i1, j0, j1, a1, a4, a6, a5, a7⟩
    obtain ⟨I, J, L⟩ := lower (R := fun p q k l => c2 (pk T1.2.1 i0 i1 p, k) (pk T1.2.2 j0 j1 q, l)) (T := V2) fun p q => by
      have : T2 (pk T1.2.1 i0 i1 p) (pk T1.2.2 j0 j1 q) = V2 := by unfold pk; split_ifs <;> tauto
      rw [← this]; exact t2 _ _
    refine ⟨T1.1, fun x y => (pk T1.2.1 i0 i1 x, I x y, 0), fun z v => (pk T1.2.2 j0 j1 z, J z v, 0), fun x y z v x' y' z' v' h => ?_⟩
    rcases v4_cases h with h | ⟨rfl, rfl, h'⟩
    · exact Or.inl (C _ _ _ _ h)
    · exact Or.inr ⟨rfl, rfl, Or.inl (L x z _ _ _ _ (c12 ▸ h'))⟩
  by_cases c23 : V2.1 = V3.1
  · obtain ⟨i, a1, a2⟩ := (v2.and v3).exists
    obtain ⟨j, e, F⟩ := (a1.and a2).exists
    have t := t2 i j
    rw [e] at t
    obtain ⟨k0, b1, b2⟩ := (t.and F).exists
    obtain ⟨k1, b1, b3⟩ := (b1.and F).exists
    obtain ⟨l0, b1, b4, b5⟩ := (b1.and (b2.and b3)).exists
    obtain ⟨l1, b1, b6, b7⟩ := (b1.and (b2.and b3)).exists
    obtain ⟨I, J, L⟩ := lower (R := fun p q k l => c3 (i, pk V2.2.1 k0 k1 p, k) (j, pk V2.2.2 l0 l1 q, l)) (T := V3) fun p q => by
      have : T3 (i, pk V2.2.1 k0 k1 p) (j, pk V2.2.2 l0 l1 q) = V3 := by unfold pk; split_ifs <;> assumption
      rw [← this]; exact t3 _ _
    refine ⟨V2.1, fun x y => (i, pk V2.2.1 k0 k1 x, I x y), fun z v => (j, pk V2.2.2 l0 l1 z, J z v), fun x y z v x' y' z' v' h => ?_⟩
    rcases v4_cases h with h | ⟨rfl, rfl, h'⟩
    · exact Or.inr ⟨rfl, rfl, Or.inl (b1 _ _ _ _ h)⟩
    · exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl, L x z _ _ _ _ (c23 ▸ h')⟩⟩
  have c13 : T1.1 = V3.1 := by
    revert c12 c23; cases T1.1 <;> cases V2.1 <;> cases V3.1 <;> simp
  obtain ⟨i0, a1, a2⟩ := (t1.and v3).exists
  obtain ⟨i1, a1, a3⟩ := (a1.and v3).exists
  obtain ⟨j0, a1, a4, a5⟩ := (a1.and (a2.and a3)).exists
  obtain ⟨j1, a1, a6, a7⟩ := (a1.and (a2.and a3)).exists
  obtain ⟨k0, b1, b2⟩ := (a4.and a6).exists
  obtain ⟨k1, b3, b4⟩ := (a5.and a7).exists
  obtain ⟨l0, d1, d2⟩ := (b1.and b3).exists
  obtain ⟨l1, d3, d4⟩ := (b2.and b4).exists
  obtain ⟨I, J, L⟩ := lower (R := fun p q k l => c3 (pk T1.2.1 i0 i1 p, pk T1.2.1 k0 k1 p, k) (pk T1.2.2 j0 j1 q, pk T1.2.2 l0 l1 q, l)) (T := V3) fun p q => by
    have : T3 (pk T1.2.1 i0 i1 p, pk T1.2.1 k0 k1 p) (pk T1.2.2 j0 j1 q, pk T1.2.2 l0 l1 q) = V3 := by unfold pk; split_ifs <;> assumption
    rw [← this]; exact t3 _ _
  refine ⟨T1.1, fun x y => (pk T1.2.1 i0 i1 x, pk T1.2.1 k0 k1 x, I x y), fun z v => (pk T1.2.2 j0 j1 z, pk T1.2.2 l0 l1 z, J z v), fun x y z v x' y' z' v' h => ?_⟩
  rcases v4_cases h with h | ⟨rfl, rfl, h'⟩
  · exact Or.inl (a1 _ _ _ _ h)
  · exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl, L x z _ _ _ _ (c13 ▸ h')⟩⟩

/-- **finite form**: three levels of `K x K` tables with different entries contain a regular `Z` table (`w = true`) or its mirror table (`w = false`) -/
theorem order_fin : ∃ K : ℕ, ∀ (c1 : ℕ → ℕ → ℕ) (c2 : ℕ × ℕ → ℕ × ℕ → ℕ) (c3 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ),
    (∀ i j i' j', i < K → j < K → i' < K → j' < K → c1 i j = c1 i' j' → i = i' ∧ j = j') →
    (∀ i j i' j' : ℕ × ℕ, (i.1 < K ∧ i.2 < K) → (j.1 < K ∧ j.2 < K) → (i'.1 < K ∧ i'.2 < K) → (j'.1 < K ∧ j'.2 < K) → c2 i j = c2 i' j' → i = i' ∧ j = j') →
    (∀ i j i' j' : ℕ × ℕ × ℕ, (i.1 < K ∧ i.2.1 < K ∧ i.2.2 < K) → (j.1 < K ∧ j.2.1 < K ∧ j.2.2 < K) → (i'.1 < K ∧ i'.2.1 < K ∧ i'.2.2 < K) →
      (j'.1 < K ∧ j'.2.1 < K ∧ j'.2.2 < K) → c3 i j = c3 i' j' → i = i' ∧ j = j') →
    ∃ w, ∃ a b : Bool → Bool → ℕ × ℕ × ℕ, (∀ x y, (a x y).1 < K ∧ (a x y).2.1 < K ∧ (a x y).2.2 < K) ∧ (∀ x y, (b x y).1 < K ∧ (b x y).2.1 < K ∧ (b x y).2.2 < K) ∧
      ∀ x y z v x' y' z' v', v4 w x y z v < v4 w x' y' z' v' → Lx c1 c2 c3 (a x y) (b z v) (a x' y') (b z' v') := by
  by_contra hc
  push Not at hc
  choose c1 c2 c3 h1 h2 h3 hn using hc
  have big : ∀ i : ℕ, ∀ᶠ K : ℕ in u, i < K := fun i => by
    have : ({K : ℕ | i < K}ᶜ : Set ℕ).Finite := (Set.finite_Iic i).subset fun K hK => by simpa using hK
    exact mem_hyperfilter_of_finite_compl this
  let L := Filter.Germ (hyperfilter ℕ : Filter ℕ) ℕ
  have key : ∀ {p q : ℕ → ℕ}, ((p : L) = (q : L)) → ∀ᶠ K in u, p K = q K := fun h => Germ.coe_eq.mp h
  have key2 : ∀ {p q : ℕ → ℕ}, ((p : L) < (q : L)) → ∀ᶠ K in u, p K < q K := fun h => Germ.coe_lt.mp h
  obtain ⟨w, a, b, H⟩ := order_inf (Ω := L) (c1 := fun i j => ((fun K => c1 K i j : ℕ → ℕ) : L)) (c2 := fun i j => ((fun K => c2 K i j : ℕ → ℕ) : L))
    (c3 := fun i j => ((fun K => c3 K i j : ℕ → ℕ) : L))
    (fun i j i' j' e => by
      obtain ⟨K, e, k1, k2, k3, k4⟩ := ((key e).and ((big i).and ((big j).and ((big i').and (big j'))))).exists
      exact h1 K i j i' j' k1 k2 k3 k4 e)
    (fun i j i' j' e => by
      obtain ⟨K, e, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ((key e).and ((big i.1).and ((big i.2).and ((big j.1).and ((big j.2).and ((big i'.1).and ((big i'.2).and
        ((big j'.1).and (big j'.2))))))))).exists
      exact h2 K i j i' j' ⟨k1, k2⟩ ⟨k3, k4⟩ ⟨k5, k6⟩ ⟨k7, k8⟩ e)
    (fun i j i' j' e => by
      obtain ⟨K, e, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := ((key e).and ((big i.1).and ((big i.2.1).and ((big i.2.2).and ((big j.1).and ((big j.2.1).and
        ((big j.2.2).and ((big i'.1).and ((big i'.2.1).and ((big i'.2.2).and ((big j'.1).and ((big j'.2.1).and (big j'.2.2))))))))))))).exists
      exact h3 K i j i' j' ⟨k1, k2, k3⟩ ⟨k4, k5, k6⟩ ⟨k7, k8, k9⟩ ⟨k10, k11, k12⟩ e)
  have E : ∀ᶠ K in u, (∀ x y, (a x y).1 < K ∧ (a x y).2.1 < K ∧ (a x y).2.2 < K) ∧ (∀ x y, (b x y).1 < K ∧ (b x y).2.1 < K ∧ (b x y).2.2 < K) ∧
      ∀ x y z v x' y' z' v', v4 w x y z v < v4 w x' y' z' v' → Lx (c1 K) (c2 K) (c3 K) (a x y) (b z v) (a x' y') (b z' v') := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · simp only [eventually_all]; exact fun x y => (big _).and ((big _).and (big _))
    · simp only [eventually_all]; exact fun x y => (big _).and ((big _).and (big _))
    · simp only [eventually_all]
      intro x y z v x' y' z' v' h
      rcases H x y z v x' y' z' v' h with q | ⟨q1, q2, q | ⟨q3, q4, q⟩⟩
      · exact (key2 q).mono fun K h => Or.inl h
      · exact (key2 q).mono fun K h => Or.inr ⟨q1, q2, Or.inl h⟩
      · exact (key2 q).mono fun K h => Or.inr ⟨q1, q2, Or.inr ⟨q3, q4, h⟩⟩
  obtain ⟨K, e1, e2, e3⟩ := E.exists
  obtain ⟨x, y, z, v, x', y', z', v', h, n⟩ := hn K w a b e1 e2
  exact n (e3 x y z v x' y' z' v' h)
end Shapes.UP
#print axioms Shapes.UP.order_fin
