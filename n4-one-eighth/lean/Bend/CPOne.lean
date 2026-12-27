import Bend.CPGeo

/-!
# Theorem 1 of P1083, first for corners in general position
-/
open Finset
namespace Shapes.CP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the triangle `a x b` is a strict lower face of the lifted corners `S` -/
def Low (z : ι → Pl) (H : ι → ℝ) (S : Finset ι) (a x b : ι) : Prop :=
  ∃ g : Aff, ev g (z a) = H a ∧ ev g (z x) = H x ∧ ev g (z b) = H b ∧ ∀ c ∈ S, c ≠ a → c ≠ x → c ≠ b → ev g (z c) < H c

/-- heights at the time `t` -/
def ht (s d : ι → ℝ) (t : ℝ) (c : ι) : ℝ := s c + t * d c

lemma Edge.mid {z : ι → Pl} {s d : ι → ℝ} {S : Finset ι} {a b : ι} {t1 t2 t3 : ℝ} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : Edge z (ht s d t1) S a b) (h3 : Edge z (ht s d t3) S a b) : Edge z (ht s d t2) S a b := by
  rcases (h12.trans h23).lt_or_eq with h | h
  · obtain ⟨g, a1, a2, a3⟩ := h1
    obtain ⟨g', b1, b2, b3⟩ := h3
    have pos : 0 < t3 - t1 := by linarith
    obtain ⟨u, hu⟩ : ∃ u, u = (t3 - t2) / (t3 - t1) := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; exact div_nonneg (by linarith) pos.le
    have u1 : u ≤ 1 := by rw [hu, div_le_one pos]; linarith
    have e : t2 = u * t1 + (1 - u) * t3 := by rw [hu]; field_simp; ring
    have hh : ∀ c, ht s d t2 c = u * ht s d t1 c + (1 - u) * ht s d t3 c := fun c => by unfold ht; rw [e]; ring
    refine ⟨u • g + (1 - u) • g', ?_, ?_, fun c hc => ?_⟩
    · rw [ev_add, ev_smul, ev_smul, a1, b1, hh]
    · rw [ev_add, ev_smul, ev_smul, a2, b2, hh]
    · rw [ev_add, ev_smul, ev_smul, hh]
      exact add_le_add (mul_le_mul_of_nonneg_left (a3 c hc) u0) (mul_le_mul_of_nonneg_left (b3 c hc) (by linarith))
  · have : t2 = t1 := le_antisymm (h23.trans h.symm.le) h12
    rwa [this]

/-- the members in order of time -/
structure Mem (ι : Type) [Fintype ι] [DecidableEq ι] (M G : ℕ) where
  pos : ι → ℕ
  inj : Function.Injective pos
  z : ι → Pl
  conv : Conv pos z
  A : Finset ι
  X : Finset ι
  B : Finset ι
  hA : ∀ a ∈ A, ∀ x ∈ X, pos a < pos x
  hB : ∀ b ∈ B, ∀ x ∈ X, pos x < pos b
  s : ι → ℝ
  d : ι → ℝ
  t : ℕ → ℝ
  mono : ∀ i j, i ≤ j → j < M → t i ≤ t j
  gen : ∀ k, k < M → Gen pos z (ht s d (t k))
  a0 : ι
  b0 : ι
  ha0 : a0 ∈ A
  hb0 : b0 ∈ B
  a : ℕ → {a // a ∈ A ∧ a ≠ a0}
  x : ℕ → ι
  b : ℕ → {b // b ∈ B ∧ b ≠ b0}
  hx : ∀ k, x k ∈ X
  low : ∀ k, k < M → Low z (ht s d (t k)) (A ∪ X ∪ B) (a k).1 (x k) (b k).1
  r : ℕ → ℕ
  rm : ∀ i j, i ≤ j → j < M → r i ≤ r j
  rG : ∀ i, i < M → r i < G
  rx : ∀ i j, i < M → j < M → r i = r j → x i = x j
  fa : ∀ i j, i < M → j < M → x i = x j → a i = a j → i = j
  fb : ∀ i j, i < M → j < M → x i = x j → b i = b j → i = j
  fx : ∀ i j, i < M → j < M → a i = a j → b i = b j → i = j

namespace Mem
variable {M G : ℕ} (S : Mem ι M G)

abbrev TA := {a // a ∈ S.A ∧ a ≠ S.a0}
abbrev TB := {b // b ∈ S.B ∧ b ≠ S.b0}
def oa (o : Option S.TA) : ι := o.elim S.a0 (·.1)
def ob (o : Option S.TB) : ι := o.elim S.b0 (·.1)
def co : S.TA ⊕ S.TB → ι := Sum.elim (·.1) (·.1)
abbrev H (k : ℕ) : ι → ℝ := ht S.s S.d (S.t k)

lemma oa_mem (o : Option S.TA) : S.oa o ∈ S.A := by cases o with | none => exact S.ha0 | some a => exact a.2.1
lemma ob_mem (o : Option S.TB) : S.ob o ∈ S.B := by cases o with | none => exact S.hb0 | some a => exact a.2.1
lemma oa_inj {o o' : Option S.TA} (h : S.oa o = S.oa o') : o = o' := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some a => exact absurd h.symm a.2.2
  | some a => cases o' with
    | none => exact absurd h a.2.2
    | some a' => exact congrArg some (Subtype.ext h)
lemma ob_inj {o o' : Option S.TB} (h : S.ob o = S.ob o') : o = o' := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some a => exact absurd h.symm a.2.2
  | some a => cases o' with
    | none => exact absurd h a.2.2
    | some a' => exact congrArg some (Subtype.ext h)

def bad (k : ℕ) (a : Option S.TA) (b : Option S.TB) (c : ι) : Prop := ∃ g, Pn S.z (S.H k) S.X (S.oa a) (S.ob b) g ∧ S.H k c < ev g (S.z c)
def viol (k : ℕ) (a : Option S.TA) (b : Option S.TB) (e : S.TA ⊕ S.TB) : Prop := S.bad k a b (S.co e)
def NV (k : ℕ) (a : Option S.TA) (b : Option S.TB) : Prop := ¬ S.bad k a b S.a0 ∧ ¬ S.bad k a b S.b0

noncomputable def RA (R : Finset (S.TA ⊕ S.TB)) : Finset ι := (LA R).image S.oa
noncomputable def RB (R : Finset (S.TA ⊕ S.TB)) : Finset ι := (LB R).image S.ob

lemma mem_RA {R : Finset (S.TA ⊕ S.TB)} {c : ι} : c ∈ S.RA R ↔ ∃ o, inA R o ∧ S.oa o = c := by simp [RA, LA]
lemma mem_RB {R : Finset (S.TA ⊕ S.TB)} {c : ι} : c ∈ S.RB R ↔ ∃ o, inB R o ∧ S.ob o = c := by simp [RB, LB]

lemma btw (a : Option S.TA) (b : Option S.TB) : ∀ x ∈ S.X, S.pos (S.oa a) < S.pos x ∧ S.pos x < S.pos (S.ob b) :=
  fun x hx => ⟨S.hA _ (S.oa_mem a) x hx, S.hB _ (S.ob_mem b) x hx⟩

lemma ok_of {k : ℕ} {a : Option S.TA} {b : Option S.TB} {c : ι} {g : Aff} (h : Pn S.z (S.H k) S.X (S.oa a) (S.ob b) g) (n : ¬ S.bad k a b c) :
    ev g (S.z c) ≤ S.H k c := not_lt.mp fun l => n ⟨g, h, l⟩

lemma opt_iff {R : Finset (S.TA ⊕ S.TB)} {k : ℕ} {a : Option S.TA} {b : Option S.TB} : OptP S.viol S.NV R k a b ↔
    inA R a ∧ inB R b ∧ ∃ g, Pn S.z (S.H k) S.X (S.oa a) (S.ob b) g ∧ ∀ c ∈ S.RA R ∪ S.RB R, ev g (S.z c) ≤ S.H k c := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨g, hg⟩ := Pn_ex S.conv (S.H k) (S.btw a b) ⟨S.x 0, S.hx 0⟩
    refine ⟨h1, h2, g, hg, fun c hc => S.ok_of hg ?_⟩
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨o, ho, rfl⟩ := S.mem_RA.mp hc
      cases o with
      | none => exact h3.1
      | some e => exact h4 _ (ho e rfl)
    · obtain ⟨o, ho, rfl⟩ := S.mem_RB.mp hc
      cases o with
      | none => exact h3.2
      | some e => exact h4 _ (ho e rfl)
  · rintro ⟨h1, h2, g, hg, h⟩
    have nb : ∀ c ∈ S.RA R ∪ S.RB R, ¬ S.bad k a b c := by
      rintro c hc ⟨g', hg', l⟩
      rw [Pn_uniq S.conv (S.H k) (S.btw a b) hg' hg] at l
      exact absurd (h c hc) (not_le.mpr l)
    refine ⟨h1, h2, ⟨nb _ (mem_union_left _ (S.mem_RA.mpr ⟨none, by intro _ h; simp at h, rfl⟩)),
      nb _ (mem_union_right _ (S.mem_RB.mpr ⟨none, by intro _ h; simp at h, rfl⟩))⟩, ?_⟩
    rintro (e | e) he
    · exact nb _ (mem_union_left _ (S.mem_RA.mpr ⟨some e, by intro _ h; rw [← Option.some.inj h]; exact he, rfl⟩))
    · exact nb _ (mem_union_right _ (S.mem_RB.mpr ⟨some e, by intro _ h; rw [← Option.some.inj h]; exact he, rfl⟩))

/-- all corners used by a sample -/
noncomputable def al (R : Finset (S.TA ⊕ S.TB)) : Finset ι := S.RA R ∪ S.RB R ∪ S.X

/-- the pair of the central triangle is a lower edge, and no lower edge is nearer -/
lemma near {R : Finset (S.TA ⊕ S.TB)} {k : ℕ} (hk : k < M) {a a' : Option S.TA} {b b' : Option S.TB} (h : OptP S.viol S.NV R k a b)
    (ha : inA R a') (hb : inB R b') (e : Edge S.z (S.H k) (S.al R) (S.oa a') (S.ob b')) :
    S.pos (S.oa a') ≤ S.pos (S.oa a) ∧ S.pos (S.ob b) ≤ S.pos (S.ob b') := by
  obtain ⟨h1, h2, g, hg, h⟩ := S.opt_iff.mp h
  obtain ⟨g', e1, e2, e3⟩ := e
  have ma : ∀ o, inA R o → S.oa o ∈ S.RA R ∪ S.RB R := fun o ho => mem_union_left _ (S.mem_RA.mpr ⟨o, ho, rfl⟩)
  have mb : ∀ o, inB R o → S.ob o ∈ S.RA R ∪ S.RB R := fun o ho => mem_union_right _ (S.mem_RB.mpr ⟨o, ho, rfl⟩)
  exact nearest S.conv (S.H k) (S.gen k hk) (S.btw a b) (S.btw a' b') hg (h _ (ma _ ha)) (h _ (mb _ hb)) e1 e2 (e3 _ (mem_union_left _ (ma _ h1)))
    (e3 _ (mem_union_left _ (mb _ h2))) fun x hx => e3 x (mem_union_right _ hx)

lemma edge {R : Finset (S.TA ⊕ S.TB)} {k : ℕ} {a : Option S.TA} {b : Option S.TB} (h : OptP S.viol S.NV R k a b) :
    Edge S.z (S.H k) (S.al R) (S.oa a) (S.ob b) := by
  obtain ⟨_, _, g, hg, h⟩ := S.opt_iff.mp h
  refine ⟨g, hg.1, hg.2.1, fun c hc => ?_⟩
  rcases mem_union.mp hc with hc | hc
  · exact h c hc
  · exact hg.2.2.1 c hc

lemma two_near {a a' : Option S.TA} {b b' : Option S.TB} (h : S.pos (S.oa a') ≤ S.pos (S.oa a) ∧ S.pos (S.ob b) ≤ S.pos (S.ob b'))
    (h' : S.pos (S.oa a) ≤ S.pos (S.oa a') ∧ S.pos (S.ob b') ≤ S.pos (S.ob b)) : a = a' ∧ b = b' :=
  ⟨S.oa_inj (S.inj (le_antisymm h'.1 h.1)), S.ob_inj (S.inj (le_antisymm h.2 h'.2))⟩

noncomputable def walk : Walk S.TA S.TB M G where
  viol := S.viol
  NV := S.NV
  a := S.a
  b := S.b
  r := S.r
  uniq := fun R k a a' b b' hk h h' => S.two_near (S.near hk h h'.1 h'.2.1 (S.edge h')) (S.near hk h' h.1 h.2.1 (S.edge h))
  exO := fun R k hk => by
    obtain ⟨a, ha, b, hb, g, hg, h⟩ := central_ex S.conv (S.H k) (X := S.X) (RA := S.RA R) (RB := S.RB R)
      (fun a ha x hx => by obtain ⟨o, _, rfl⟩ := S.mem_RA.mp ha; exact S.hA _ (S.oa_mem o) x hx)
      (fun b hb x hx => by obtain ⟨o, _, rfl⟩ := S.mem_RB.mp hb; exact S.hB _ (S.ob_mem o) x hx) S.inj
      ⟨_, S.mem_RA.mpr ⟨none, by intro _ h; simp at h, rfl⟩⟩ ⟨_, S.mem_RB.mpr ⟨none, by intro _ h; simp at h, rfl⟩⟩ ⟨S.x 0, S.hx 0⟩
    obtain ⟨o, h1, rfl⟩ := S.mem_RA.mp ha
    obtain ⟨o', h2, rfl⟩ := S.mem_RB.mp hb
    exact ⟨(o, o'), S.opt_iff.mpr ⟨h1, h2, g, hg, h⟩⟩
  changes := fun R o ho => by
    classical
    let L : ℕ → Option S.TA × Option S.TB → Prop := fun k e => Edge S.z (S.H k) (S.al R) (S.oa e.1) (S.ob e.2)
    have mid : ∀ i j l e, i ≤ j → j ≤ l → l < M → L i e → L l e → L j e := fun i j l e h1 h2 h3 a b =>
      Edge.mid (S.mono i j h1 (by omega)) (S.mono j l h2 h3) a b
    have LL : ∀ k, k < M → o k ∈ LA R ×ˢ LB R := fun k hk => by
      have := ho k hk
      exact mem_product.mpr ⟨by simpa [LA] using this.1, by simpa [LB] using this.2.1⟩
    let P1 := (range M).filter fun k => k + 1 < M ∧ ¬ L (k + 1) (o k)
    let P2 := (range M).filter fun k => k + 1 < M ∧ ¬ L k (o (k + 1))
    have c1 : P1.card ≤ (LA R ×ˢ LB R).card := by
      refine card_le_card_of_injOn o (fun k hk => LL k (mem_range.mp (mem_filter.mp hk).1)) ?_
      have key : ∀ k ∈ P1, ∀ l ∈ P1, o k = o l → ¬ k < l := by
        intro k hk l hl e h
        obtain ⟨k1, k2, k3⟩ := mem_filter.mp hk
        have l1 := mem_range.mp (mem_filter.mp hl).1
        exact k3 (mid k (k + 1) l _ (by omega) h l1 (S.edge (ho k (by omega))) (by rw [e]; exact S.edge (ho l l1)))
      intro k hk l hl e
      exact le_antisymm (not_lt.mp (key l hl k hk e.symm)) (not_lt.mp (key k hk l hl e))
    have c2 : P2.card ≤ (LA R ×ˢ LB R).card := by
      refine card_le_card_of_injOn (fun k => o (k + 1)) (fun k hk => LL (k + 1) (mem_filter.mp hk).2.1) ?_
      have key : ∀ k ∈ P2, ∀ l ∈ P2, o (k + 1) = o (l + 1) → ¬ k < l := by
        intro k hk l hl e h
        obtain ⟨k1, k2, k3⟩ := mem_filter.mp hk
        obtain ⟨l1, l2, l3⟩ := mem_filter.mp hl
        refine l3 (mid (k + 1) l (l + 1) _ h (by omega) l2 ?_ (S.edge (ho (l + 1) l2)))
        rw [← e]; exact S.edge (ho (k + 1) k2)
      intro k hk l hl e
      exact le_antisymm (not_lt.mp (key l hl k hk e.symm)) (not_lt.mp (key k hk l hl e))
    have sub : ((range M).filter fun k => k + 1 < M ∧ o k ≠ o (k + 1)) ⊆ P1 ∪ P2 := by
      intro k hk
      obtain ⟨k1, k2, k3⟩ := mem_filter.mp hk
      have k1' := mem_range.mp k1
      by_contra hc
      rw [mem_union, not_or] at hc
      have a1 : L (k + 1) (o k) := by by_contra h; exact hc.1 (mem_filter.mpr ⟨k1, k2, h⟩)
      have a2 : L k (o (k + 1)) := by by_contra h; exact hc.2 (mem_filter.mpr ⟨k1, k2, h⟩)
      have h1 := ho k k1'
      have h2 := ho (k + 1) k2
      obtain ⟨u, v⟩ := S.two_near (S.near k1' h1 h2.1 h2.2.1 a2) (S.near k2 h2 h1.1 h1.2.1 a1)
      exact k3 (Prod.ext u v)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_product] at c1 c2
    omega
  miss := fun k hk a' b' hv => by
    by_contra hc
    push Not at hc
    obtain ⟨n1, n2, n3⟩ := hc
    obtain ⟨g, hg⟩ := Pn_ex S.conv (S.H k) (S.btw a' b') ⟨S.x 0, S.hx 0⟩
    obtain ⟨m, m1, m2, m3, m4⟩ := S.low k hk
    have ml : ∀ c ∈ S.A ∪ S.X ∪ S.B, ev m (S.z c) ≤ S.H k c := fun c hc => by
      by_cases h1 : c = (S.a k).1
      · rw [h1, m1]
      by_cases h2 : c = S.x k
      · rw [h2, m2]
      by_cases h3 : c = (S.b k).1
      · rw [h3, m3]
      exact (m4 c hc h1 h2 h3).le
    have ia : ∀ o, S.oa o ∈ S.A ∪ S.X ∪ S.B := fun o => mem_union_left _ (mem_union_left _ (S.oa_mem o))
    have ib : ∀ o, S.ob o ∈ S.A ∪ S.X ∪ S.B := fun o => mem_union_right _ (S.ob_mem o)
    have ix : ∀ x ∈ S.X, x ∈ S.A ∪ S.X ∪ S.B := fun x hx => mem_union_left _ (mem_union_right _ hx)
    have pm : Pn S.z (S.H k) S.X (S.oa (some (S.a k))) (S.ob (some (S.b k))) m := ⟨m1, m3, fun x hx => ml x (ix x hx), S.x k, S.hx k, m2⟩
    have q1 : ev g (S.z (S.oa (some (S.a k)))) ≤ S.H k (S.oa (some (S.a k))) := S.ok_of hg n2
    have q2 : ev g (S.z (S.ob (some (S.b k)))) ≤ S.H k (S.ob (some (S.b k))) := S.ok_of hg n3
    have r1 := nearest S.conv (S.H k) (S.gen k hk) (S.btw a' b') (S.btw (some (S.a k)) (some (S.b k))) hg q1 q2 pm.1 pm.2.1 (ml _ (ia _)) (ml _ (ib _)) pm.2.2.1
    have r2 := nearest S.conv (S.H k) (S.gen k hk) (S.btw (some (S.a k)) (some (S.b k))) (S.btw a' b') pm (ml _ (ia _)) (ml _ (ib _)) hg.1 hg.2.1 q1 q2 hg.2.2.1
    obtain ⟨u, v⟩ := S.two_near r2 r1
    exact n1 u v
  rch := by
    refine (card_le_card_of_injOn S.r (t := range G) (fun k hk => mem_coe.mpr (mem_range.mpr (S.rG k (mem_range.mp (mem_filter.mp hk).1)))) ?_).trans (card_range G).le
    have key : ∀ k ∈ (range M).filter fun k => k + 1 < M ∧ S.r k ≠ S.r (k + 1), ∀ l ∈ (range M).filter fun k => k + 1 < M ∧ S.r k ≠ S.r (k + 1), S.r k = S.r l → ¬ k < l := by
      intro k hk l hl e h
      obtain ⟨k1, k2, k3⟩ := mem_filter.mp hk
      have l1 := mem_range.mp (mem_filter.mp hl).1
      have := S.rm k (k + 1) (by omega) k2
      have := S.rm (k + 1) l h l1
      omega
    intro k hk l hl e
    exact le_antisymm (not_lt.mp (key l hl k hk e.symm)) (not_lt.mp (key k hk l hl e))
  fa := fun i j hi hj h e => S.fa i j hi hj (S.rx i j hi hj h) e
  fb := fun i j hi hj h e => S.fb i j hi hj (S.rx i j hi hj h) e
  fx := S.fx

include S in
theorem bound (hG : 1 ≤ G) : (M : ℝ) ≤ 300 * (Real.sqrt (S.A.card * S.B.card * G) + S.A.card + S.B.card) := by
  have h := S.walk.bound hG
  have ca : (Fintype.card S.TA : ℝ) ≤ S.A.card := by
    have : Fintype.card S.TA ≤ S.A.card := by
      rw [Fintype.card_subtype]; exact card_le_card fun c hc => (mem_filter.mp hc).2.1
    exact_mod_cast this
  have cb : (Fintype.card S.TB : ℝ) ≤ S.B.card := by
    have : Fintype.card S.TB ≤ S.B.card := by
      rw [Fintype.card_subtype]; exact card_le_card fun c hc => (mem_filter.mp hc).2.1
    exact_mod_cast this
  have : Real.sqrt (Fintype.card S.TA * Fintype.card S.TB * G) ≤ Real.sqrt (S.A.card * S.B.card * G) := Real.sqrt_le_sqrt (by gcongr)
  linarith
end Mem
end Shapes.CP
#print axioms Shapes.CP.Mem.bound
