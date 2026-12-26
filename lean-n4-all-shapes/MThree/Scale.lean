import MThree.Near

/-!
# P833, Theorem 10, steps (1) to (5): one scale, and whole numbers
-/
open Finset
namespace Shapes.MThree
namespace Sys

section nr
variable {T : Type} [Fintype T]

open Classical in
/-- at least `k` elements within `r` below `u`, and at least `k` within `r` above -/
def Nr (a : T → ℝ) (k : ℕ) (u : T) (r : ℝ) : Prop :=
  k ≤ (univ.filter fun v => a u - r ≤ a v ∧ a v < a u).card ∧ k ≤ (univ.filter fun v => a u < a v ∧ a v ≤ a u + r).card

lemma Nr.mono {a : T → ℝ} {k k' : ℕ} {u : T} {r r' : ℝ} (h : Nr a k u r) (hk : k' ≤ k) (hr : r ≤ r') : Nr a k' u r' := by
  classical
  refine ⟨hk.trans (h.1.trans (card_le_card fun v hv => ?_)), hk.trans (h.2.trans (card_le_card fun v hv => ?_))⟩ <;>
  · obtain ⟨h0, h1, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h0, by linarith, by linarith⟩

lemma Nr_neg {a : T → ℝ} {k : ℕ} {u : T} {r : ℝ} : Nr (fun x => - a x) k u r ↔ Nr a k u r := by
  classical
  have e1 : (univ.filter fun v => -a u - r ≤ -a v ∧ -a v < -a u) = univ.filter fun v => a u < a v ∧ a v ≤ a u + r := by
    ext v; rw [mem_filter, mem_filter]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by linarith, by linarith⟩
  have e2 : (univ.filter fun v => -a u < -a v ∧ -a v ≤ -a u + r) = univ.filter fun v => a u - r ≤ a v ∧ a v < a u := by
    ext v; rw [mem_filter, mem_filter]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by linarith, by linarith⟩
  have : Nr (fun x => - a x) k u r ↔ k ≤ (univ.filter fun v => a u < a v ∧ a v ≤ a u + r).card ∧ k ≤ (univ.filter fun v => a u - r ≤ a v ∧ a v < a u).card := by
    unfold Nr; simp only [← e1, ← e2]
  rw [this]; exact and_comm

/-- few elements of a finite set have fewer than `k` elements of the set below them -/
lemma few {I : Type} (W : Finset I) (f : I → ℝ) (inj : Set.InjOn f W) (k : ℕ) [DecidablePred fun i => (W.filter fun j => f j < f i).card < k] :
    (W.filter fun i => (W.filter fun j => f j < f i).card < k).card ≤ k := by
  classical
  have := card_le_card_of_injOn (s := W.filter fun i => (W.filter fun j => f j < f i).card < k) (t := range k) (fun i => (W.filter fun j => f j < f i).card)
    (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun i hi j hj e => by
      have hi' := (mem_filter.mp hi).1; have hj' := (mem_filter.mp hj).1
      have key : ∀ i ∈ W, ∀ j ∈ W, f i < f j → (W.filter fun l => f l < f i).card < (W.filter fun l => f l < f j).card := fun i hi j hj l =>
        card_lt_card ⟨fun x hx => by obtain ⟨a, b⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨a, b.trans l⟩, fun h =>
          lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hi, l⟩))).2⟩
      dsimp only at e
      rcases lt_trichotomy (f i) (f j) with l | l | l
      · have := key i hi' j hj' l; omega
      · exact inj hi' hj' l
      · have := key j hj' i hi' l; omega)
  rwa [card_range] at this
end nr

variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

open Classical in
/-- members of `M1` at the same `q`, in the same block of `K`, below `m` -/
noncomputable def lowS (S : Sys P Q X) (M1 : Finset (P × Q × X)) (K : ℕ) (m : P × Q × X) : Finset (P × Q × X) :=
  M1.filter fun m' => m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K ∧ S.a m'.1 < S.a m.1
open Classical in
noncomputable def upS (S : Sys P Q X) (M1 : Finset (P × Q × X)) (K : ℕ) (m : P × Q × X) : Finset (P × Q × X) :=
  M1.filter fun m' => m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K ∧ S.a m.1 < S.a m'.1

lemma s_pos (S : Sys P Q X) {m : P × Q × X} (hm : m ∈ S.M) : 0 < S.s m := by have := S.pos m hm; unfold s; linarith

/-- the window of `s` is not longer than a window with `L` elements below -/
lemma s_le (S : Sys P Q X) {m : P × Q × X} {k : ℕ} {r : ℝ} (h : Nr S.a k m.1 r) (hD : S.Dp m < k) : S.s m ≤ r := by
  classical
  by_contra hh; push Not at hh
  have : k ≤ S.Dp m := by
    unfold Dp
    refine h.1.trans (card_le_card fun v hv => ?_)
    obtain ⟨h0, h1, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h0, by linarith, h2⟩
  omega

/-- same block: fewer than `K` places apart; so within `r` if `K` elements lie within `r` -/
lemma in_win (S : Sys P Q X) {K : ℕ} (hK : 0 < K) {p p' : P} {r : ℝ} (h : Nr S.a K p r) (hb : rk S.a p' / K = rk S.a p / K) : S.a p - r ≤ S.a p' ∧ S.a p' ≤ S.a p + r := by
  classical
  have g1 := Nat.div_mul_le_self (rk S.a p') K
  have g2 := Nat.lt_div_mul_add (a := rk S.a p') hK
  have g3 := Nat.div_mul_le_self (rk S.a p) K
  have g4 := Nat.lt_div_mul_add (a := rk S.a p) hK
  rw [hb] at g1 g2
  constructor
  · by_contra hh; push Not at hh
    have : (univ.filter fun v => S.a v < S.a p').card + K ≤ rk S.a p := by
      unfold rk
      refine (Nat.add_le_add_left h.1 _).trans ?_
      rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hx' => by
        have := (mem_filter.mp hx).2; have := (mem_filter.mp hx').2.1; linarith)]
      refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
      · have a1 := (mem_filter.mp hx).2; have a2 := h.1
        have r0 : 0 ≤ r := by
          by_contra hr; push Not at hr
          have : (univ.filter fun v => S.a p - r ≤ S.a v ∧ S.a v < S.a p) = ∅ := filter_eq_empty_iff.mpr fun v _ hv => by linarith [hv.1, hv.2]
          rw [this, card_empty] at a2; omega
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    have e : (univ.filter fun v => S.a v < S.a p').card = rk S.a p' := by unfold rk; congr!
    rw [e] at this; omega
  · by_contra hh; push Not at hh
    have : rk S.a p + K ≤ rk S.a p' := by
      have e : (univ.filter fun v => S.a v < S.a p).card = rk S.a p := by unfold rk; congr!
      rw [← e]
      refine (Nat.add_le_add_left h.2 _).trans ?_
      rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hx' => by
        have := (mem_filter.mp hx).2; have := (mem_filter.mp hx').2.1; linarith)]
      unfold rk
      refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
      · have a1 := (mem_filter.mp hx).2; have a2 := h.2
        have r0 : 0 ≤ r := by
          by_contra hr; push Not at hr
          have : (univ.filter fun v => S.a p < S.a v ∧ S.a v ≤ S.a p + r) = ∅ := filter_eq_empty_iff.mpr fun v _ hv => by linarith [hv.1, hv.2]
          rw [this, card_empty] at a2; omega
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      · have := (mem_filter.mp hx).2.2
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
    omega

/-- **the transfer** from `p` to `x` with `q` fixed -/
lemma transfer (S : Sys P Q X) (M1 : Finset (P × Q × X)) (hM : M1 ⊆ S.M) (L k K : ℕ) (hD : ∀ m ∈ M1, S.Dp m < L) (hLK : L ≤ K) (hK : 0 < K) {m : P × Q × X} (hm : m ∈ M1)
    (h1 : k + 2 * L ≤ (S.lowS M1 K m).card) (h2 : k + 2 * L ≤ (S.upS M1 K m).card) {r : ℝ} (h : Nr S.a K m.1 r) : Nr S.d k m.2.2 (2 * r) := by
  classical
  have sm := S.s_pos (hM hm)
  have sr := S.s_le h ((hD m hm).trans_le hLK)
  have es : ∀ m : P × Q × X, S.d m.2.2 = S.a m.1 + S.b m.2.1 - S.s m := fun m => by unfold s; ring
  -- for one `q`, different members have different `p` and different `x`
  have ip : ∀ {W : Finset (P × Q × X)}, W ⊆ M1 → (∀ w ∈ W, w.2.1 = m.2.1) → Set.InjOn (fun w : P × Q × X => S.a w.1) W := fun hW hq w hw w' hw' e => by
    by_contra hne
    exact (S.dis w (hM (hW hw)) w' (hM (hW hw')) hne).1 ⟨S.ia e, (hq w hw).trans (hq w' hw').symm⟩
  have ix : ∀ {W : Finset (P × Q × X)}, W ⊆ M1 → (∀ w ∈ W, w.2.1 = m.2.1) → Set.InjOn (fun w : P × Q × X => w.2.2) W := fun hW hq w hw w' hw' e => by
    by_contra hne
    exact (S.dis w (hM (hW hw)) w' (hM (hW hw')) hne).2.2 ⟨(hq w hw).trans (hq w' hw').symm, e⟩
  constructor
  · set W := S.lowS M1 K m with hW
    have sW : W ⊆ M1 := filter_subset _ _
    have qW : ∀ w ∈ W, w.2.1 = m.2.1 := fun w hw => (mem_filter.mp hw).2.1
    let E1 := W.filter fun w => S.a m.1 - S.s m < S.a w.1
    let E2 := W.filter fun w => (W.filter fun j => S.a j.1 < S.a w.1).card < L
    have c1 : E1.card ≤ L := by
      refine le_trans ?_ (hD m hm).le
      unfold Dp
      refine card_le_card_of_injOn (fun w => w.1) (fun w hw => ?_) fun w hw w' hw' e => ip sW qW (mem_filter.mp hw).1 (mem_filter.mp hw').1 (congrArg S.a e)
      obtain ⟨a1, a2⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _, a2, (mem_filter.mp a1).2.2.2⟩
    have c2 : E2.card ≤ L := few W (fun w => S.a w.1) (ip sW qW) L
    have c3 : k ≤ ((W \ E1) \ E2).card := by
      have := le_card_sdiff E1 W; have := le_card_sdiff E2 (W \ E1); omega
    refine c3.trans (card_le_card_of_injOn (fun w => w.2.2) (fun w hw => ?_) ((ix sW qW).mono fun w hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).1))
    obtain ⟨hw, e2⟩ := mem_sdiff.mp hw
    obtain ⟨hw, e1⟩ := mem_sdiff.mp hw
    obtain ⟨w0, w1, w2, w3⟩ := mem_filter.mp hw
    have n1 : S.a w.1 ≤ S.a m.1 - S.s m := by by_contra hh; push Not at hh; exact e1 (mem_filter.mpr ⟨hw, hh⟩)
    have sw := S.s_pos (hM w0)
    have n2 : S.a m.1 - r ≤ S.a w.1 - S.s w := by
      by_contra hh; push Not at hh
      refine e2 (mem_filter.mpr ⟨hw, lt_of_le_of_lt ?_ (hD w w0)⟩)
      unfold Dp
      refine card_le_card_of_injOn (fun w => w.1) (fun j hj => ?_) (fun x hx y hy e => ip sW qW (mem_filter.mp hx).1 (mem_filter.mp hy).1 (congrArg S.a e))
      obtain ⟨a1, a2⟩ := mem_filter.mp hj
      have := (S.in_win hK h (mem_filter.mp a1).2.2.1).1
      exact mem_filter.mpr ⟨mem_univ _, by linarith, a2⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · show S.d m.2.2 - 2 * r ≤ S.d w.2.2
      rw [es m, es w, w1]; linarith
    · show S.d w.2.2 < S.d m.2.2
      rw [es m, es w, w1]; linarith
  · set W := S.upS M1 K m with hW
    have sW : W ⊆ M1 := filter_subset _ _
    have qW : ∀ w ∈ W, w.2.1 = m.2.1 := fun w hw => (mem_filter.mp hw).2.1
    let E2 := W.filter fun w => (W.filter fun j => S.a j.1 < S.a w.1).card < L
    have c2 : E2.card ≤ L := few W (fun w => S.a w.1) (ip sW qW) L
    have c3 : k ≤ (W \ E2).card := by have := le_card_sdiff E2 W; omega
    refine c3.trans (card_le_card_of_injOn (fun w => w.2.2) (fun w hw => ?_) ((ix sW qW).mono fun w hw => (mem_sdiff.mp hw).1))
    obtain ⟨hw, e2⟩ := mem_sdiff.mp hw
    obtain ⟨w0, w1, w2, w3⟩ := mem_filter.mp hw
    have sw := S.s_pos (hM w0)
    have n2 : S.a m.1 < S.a w.1 - S.s w + S.s m := by
      by_contra hh; push Not at hh
      refine e2 (mem_filter.mpr ⟨hw, lt_of_le_of_lt ?_ (hD w w0)⟩)
      unfold Dp
      refine card_le_card_of_injOn (fun w => w.1) (fun j hj => ?_) (fun x hx y hy e => ip sW qW (mem_filter.mp hx).1 (mem_filter.mp hy).1 (congrArg S.a e))
      obtain ⟨a1, a2⟩ := mem_filter.mp hj
      have := (mem_filter.mp a1).2.2.2
      exact mem_filter.mpr ⟨mem_univ _, by linarith, a2⟩
    have := (S.in_win hK h w2).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · show S.d m.2.2 < S.d w.2.2
      rw [es m, es w, w1]; linarith
    · show S.d w.2.2 ≤ S.d m.2.2 + 2 * r
      rw [es m, es w, w1]; linarith

open Classical in
/-- members with few members below them in the same block and at the same `q` are few -/
lemma bad_card (S : Sys P Q X) (M1 : Finset (P × Q × X)) (hM : M1 ⊆ S.M) (K t n : ℕ) (cp : Fintype.card P ≤ n) (cq : Fintype.card Q ≤ n) (f : P → ℝ) (hf : Function.Injective f) :
    (M1.filter fun m => (M1.filter fun m' : P × Q × X => (m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K) ∧ f m'.1 < f m.1).card < t).card ≤ t * (n * (n / K + 1)) := by
  classical
  set B := M1.filter fun m => (M1.filter fun m' => (m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K) ∧ f m'.1 < f m.1).card < t with hB
  let key : P × Q × X → Q × ℕ := fun m => (m.2.1, rk S.a m.1 / K)
  have maps : ∀ m ∈ B, key m ∈ (univ : Finset Q) ×ˢ range (n / K + 1) := fun m _ =>
    mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((rk_card m.1).le.trans cp)))⟩
  have fib : ∀ z ∈ (univ : Finset Q) ×ˢ range (n / K + 1), (B.filter fun m => key m = z).card ≤ t := fun z _ => by
    let W := M1.filter fun m => key m = z
    refine le_trans (card_le_card fun m hm => ?_) (few W (fun w => f w.1) (fun w hw w' hw' e => ?_) t)
    · obtain ⟨h1, h2⟩ := mem_filter.mp hm
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h3, h2⟩, lt_of_le_of_lt (card_le_card fun j hj => ?_) h4⟩
      obtain ⟨j1, j2⟩ := mem_filter.mp hj
      obtain ⟨j3, j4⟩ := mem_filter.mp j1
      exact mem_filter.mpr ⟨j3, Prod.mk.inj (j4.trans h2.symm), j2⟩
    · by_contra hne
      have a := (mem_filter.mp hw); have b := (mem_filter.mp hw')
      exact (S.dis w (hM a.1) w' (hM b.1) hne).1 ⟨hf e, (Prod.mk.inj (a.2.trans b.2.symm)).1⟩
  refine (card_le_mul_card_image_of_maps_to maps t fib).trans ?_
  rw [card_product, card_univ, card_range]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cq)

/-- "the transfer `K → k` holds at `m`" -/
def Tr (S : Sys P Q X) (k K : ℕ) (m : P × Q × X) : Prop := ∀ r, Nr S.a K m.1 r → Nr S.d k m.2.2 (2 * r)

/-- **the transfer fails for few members** -/
lemma tr_most (ε : ℝ) (hε : 0 < ε) (L k : ℕ) : ∃ K : ℕ, k ≤ K ∧ ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n →
    K ≤ n → ∀ M1 ⊆ S.M, (∀ m ∈ M1, S.Dp m < L) → ∀ B ⊆ M1, (∀ m ∈ B, ¬ S.Tr k K m) → (B.card : ℝ) ≤ ε * n ^ 2 := by
  classical
  obtain ⟨K0, hK0⟩ := exists_nat_ge (4 * ((k : ℝ) + 2 * L) / ε)
  refine ⟨K0 + k + L + 1, by omega, fun P Q X _ _ _ S n cp cq Kn M1 hM hD B hB hb => ?_⟩
  set K := K0 + k + L + 1 with hKdef
  set t := k + 2 * L with ht
  let B1 := M1.filter fun m => (M1.filter fun m' => (m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K) ∧ S.a m'.1 < S.a m.1).card < t
  let B2 := M1.filter fun m => (M1.filter fun m' => (m'.2.1 = m.2.1 ∧ rk S.a m'.1 / K = rk S.a m.1 / K) ∧ - S.a m'.1 < - S.a m.1).card < t
  have sub : B ⊆ B1 ∪ B2 := fun m hm => by
    by_contra hh
    rw [mem_union, not_or] at hh
    refine hb m hm fun r hr => S.transfer M1 hM L k K hD (by omega) (by omega) (hB hm) ?_ ?_ hr
    · by_contra hc; push Not at hc
      refine hh.1 (mem_filter.mpr ⟨hB hm, lt_of_le_of_lt (card_le_card fun j hj => ?_) hc⟩)
      obtain ⟨a, b, c⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a, b.1, b.2, c⟩
    · by_contra hc; push Not at hc
      refine hh.2 (mem_filter.mpr ⟨hB hm, lt_of_le_of_lt (card_le_card fun j hj => ?_) hc⟩)
      obtain ⟨a, b, c⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a, b.1, b.2, by linarith⟩
  have c1 : B1.card ≤ t * (n * (n / K + 1)) := S.bad_card M1 hM K t n cp cq S.a S.ia
  have c2 : B2.card ≤ t * (n * (n / K + 1)) := S.bad_card M1 hM K t n cp cq (fun p => - S.a p) fun x y h => S.ia (neg_injective h)
  have c3 : B.card ≤ 2 * (t * (n * (n / K + 1))) := (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  have K0' : (0 : ℝ) < K := by rw [hKdef]; positivity
  have c4 : ((n / K + 1 : ℕ) : ℝ) ≤ 2 * n / K := by
    rw [le_div_iff₀ K0']
    have : (n / K + 1) * K ≤ 2 * n := by have := Nat.div_mul_le_self n K; nlinarith
    exact_mod_cast this
  have c5 : 4 * (t : ℝ) ≤ ε * K := by
    have h1 := (div_le_iff₀ hε).mp hK0
    have : (K0 : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    rw [ht]; push_cast; nlinarith
  calc (B.card : ℝ) ≤ 2 * (t * (n * ((n / K + 1 : ℕ) : ℝ))) := by exact_mod_cast c3
    _ ≤ 2 * (t * (n * (2 * n / K))) := by gcongr
    _ = 4 * t / K * n ^ 2 := by ring
    _ ≤ ε * n ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ K0']; exact c5

end Sys
end Shapes.MThree
#print axioms Shapes.MThree.Sys.tr_most
