import StraightSph.Statement
import LeanShapes.Chain

/-!
# Lemma 5 of Addendum 52 in general form
A family of positive ordered tetrahedra whose signed border is zero, and which covers one vector exactly once, is a straight sphere.
-/
open Finset TwoPolygons Filter Topology

namespace Straight

/-- ordered tetrahedra -/
abbrev T4 := V4 × V4 × V4 × V4

namespace T4
noncomputable def dt (t : T4) : ℝ := D t.1 t.2.1 t.2.2.1 t.2.2.2
noncomputable def cs (t : T4) : Finset V4 := {t.1, t.2.1, t.2.2.1, t.2.2.2}
def Cov (t : T4) (z : V4) : Prop := Covers t.1 t.2.1 t.2.2.1 t.2.2.2 z
end T4

/-- alternating functions of three corners -/
structure Alt (φ : V4 → V4 → V4 → ℤ) : Prop where
  s12 : ∀ a b c, φ b a c = - φ a b c
  s23 : ∀ a b c, φ a c b = - φ a b c

/-- signed border of a tetrahedron, tested by `φ` -/
def bd (φ : V4 → V4 → V4 → ℤ) (t : T4) : ℤ :=
  φ t.2.1 t.2.2.1 t.2.2.2 - φ t.1 t.2.2.1 t.2.2.2 + φ t.1 t.2.1 t.2.2.2 - φ t.1 t.2.1 t.2.2.1

/-- the signed border of the whole family is zero -/
def Closed (K : Multiset T4) : Prop := ∀ φ, Alt φ → (K.map (bd φ)).sum = 0

/-! ## Cones of independent vectors -/

/-- coordinates with respect to four independent vectors -/
lemma indep_of_D {a b c d : V4} (h : D a b c d ≠ 0) {x y z w : ℝ} (e : x • a + y • b + z • c + w • d = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have e1 : D (x • a + y • b + z • c + w • d) b c d = x * D a b c d := by simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : D a (x • a + y • b + z • c + w • d) c d = y * D a b c d := by simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : D a b (x • a + y • b + z • c + w • d) d = z * D a b c d := by simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e4 : D a b c (x • a + y • b + z • c + w • d) = w * D a b c d := by simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have z1 : D 0 b c d = 0 := by simp [D_eq]
  have z2 : D a 0 c d = 0 := by simp [D_eq]
  have z3 : D a b 0 d = 0 := by simp [D_eq]
  have z4 : D a b c 0 = 0 := by simp [D_eq]
  rw [e] at e1 e2 e3 e4
  rw [z1] at e1; rw [z2] at e2; rw [z3] at e3; rw [z4] at e4
  exact ⟨(mul_eq_zero.mp e1.symm).resolve_right h, (mul_eq_zero.mp e2.symm).resolve_right h, (mul_eq_zero.mp e3.symm).resolve_right h, (mul_eq_zero.mp e4.symm).resolve_right h⟩

lemma ne_of_D {a b c d : V4} (h : D a b c d ≠ 0) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp only [D_eq] <;> ring

variable {t : T4}

lemma T4.card (h : t.dt ≠ 0) : t.cs.card = 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ne_of_D h
  unfold T4.cs
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*]

lemma T4.sum (h : t.dt ≠ 0) (f : V4 → V4) : ∑ x ∈ t.cs, f x = f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ne_of_D h
  unfold T4.cs
  rw [sum_insert, sum_insert, sum_insert, sum_singleton] <;> simp [*, add_assoc]

/-- the coordinates of a vector in an independent tetrahedron are unique -/
lemma T4.uniq (h : t.dt ≠ 0) {c c' : V4 → ℝ} (e : ∑ x ∈ t.cs, c x • x = ∑ x ∈ t.cs, c' x • x) : ∀ x ∈ t.cs, c x = c' x := by
  have k : (c t.1 - c' t.1) • t.1 + (c t.2.1 - c' t.2.1) • t.2.1 + (c t.2.2.1 - c' t.2.2.1) • t.2.2.1 + (c t.2.2.2 - c' t.2.2.2) • t.2.2.2 = 0 := by
    rw [T4.sum h, T4.sum h] at e
    have := sub_eq_zero.mpr e
    rw [← this]; module
  obtain ⟨k1, k2, k3, k4⟩ := indep_of_D h k
  intro x hx
  simp only [T4.cs, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> linarith

lemma T4.indep (h : t.dt ≠ 0) : LinearIndepOn ℝ id (t.cs : Set V4) := by
  rw [linearIndepOn_finset_iff]
  intro g hg x hx
  have := T4.uniq h (c := g) (c' := fun _ => 0) (by simpa using hg) x hx
  simpa using this

/-- coordinate functions of an ordered tetrahedron -/
noncomputable def co (t : T4) (x z : V4) : ℝ :=
  if x = t.1 then D z t.2.1 t.2.2.1 t.2.2.2 / t.dt else if x = t.2.1 then D t.1 z t.2.2.1 t.2.2.2 / t.dt else
    if x = t.2.2.1 then D t.1 t.2.1 z t.2.2.2 / t.dt else D t.1 t.2.1 t.2.2.1 z / t.dt

lemma co_vals (h : t.dt ≠ 0) (z : V4) : co t t.1 z = D z t.2.1 t.2.2.1 t.2.2.2 / t.dt ∧ co t t.2.1 z = D t.1 z t.2.2.1 t.2.2.2 / t.dt ∧
    co t t.2.2.1 z = D t.1 t.2.1 z t.2.2.2 / t.dt ∧ co t t.2.2.2 z = D t.1 t.2.1 t.2.2.1 z / t.dt := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ne_of_D h
  unfold co
  simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

lemma co_sum (h : t.dt ≠ 0) (z : V4) : z = ∑ x ∈ t.cs, co t x z • x := by
  rw [T4.sum h]
  obtain ⟨e1, e2, e3, e4⟩ := co_vals h z
  rw [e1, e2, e3, e4]
  have k := congrArg (fun x => (t.dt)⁻¹ • x) (cramer t.1 t.2.1 t.2.2.1 t.2.2.2 z)
  have h' : D t.1 t.2.1 t.2.2.1 t.2.2.2 ≠ 0 := h
  simp only [smul_smul, smul_add, T4.dt, inv_mul_cancel₀ h', one_smul] at k
  simpa only [T4.dt, div_eq_inv_mul] using k

lemma co_eq (h : t.dt ≠ 0) {c : V4 → ℝ} {z : V4} (e : z = ∑ x ∈ t.cs, c x • x) : ∀ x ∈ t.cs, co t x z = c x :=
  T4.uniq h ((co_sum h z).symm.trans e)

lemma co_cont (x : V4) : Continuous (co t x) := by
  have c0 : ∀ i : Fin 4, Continuous fun z : V4 => z i := fun i => continuous_apply i
  unfold co
  split_ifs <;> simp only [D_eq] <;> fun_prop

/-- closed cone of an independent tetrahedron -/
lemma mem_cone_iff (h : t.dt ≠ 0) {z : V4} : z ∈ cone t.cs ↔ ∀ x ∈ t.cs, 0 ≤ co t x z := by
  constructor
  · rintro ⟨c, c0, e⟩ x hx; rw [co_eq h e x hx]; exact c0 x
  · intro k
    refine ⟨fun x => if x ∈ t.cs then co t x z else 0, fun x => by dsimp only; split_ifs with hx; exacts [k x hx, le_rfl], ?_⟩
    conv_lhs => rw [co_sum h z]
    exact sum_congr rfl fun x hx => by simp [hx]

lemma cov_iff (h : t.dt ≠ 0) {z : V4} : t.Cov z ↔ ∀ x ∈ t.cs, 0 < co t x z := by
  obtain ⟨e1, e2, e3, e4⟩ := co_vals h z
  unfold T4.Cov
  rw [covers_iff h]
  simp only [T4.cs, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rw [e1, e2, e3, e4]; rfl

lemma cone_mono {S S' : Finset V4} (h : S ⊆ S') : cone S ⊆ cone S' := by
  rintro v ⟨c, c0, rfl⟩
  refine ⟨fun x => if x ∈ S then c x else 0, fun x => by dsimp only; split_ifs; exacts [c0 x, le_rfl], ?_⟩
  rw [← sum_subset h (f := fun x => (if x ∈ S then c x else 0) • x) (fun x _ hx => by simp [hx])]
  exact sum_congr rfl fun x hx => by simp [hx]

lemma cone_closed (h : t.dt ≠ 0) : IsClosed (cone t.cs) := by
  have : cone t.cs = ⋂ x ∈ t.cs, {z | 0 ≤ co t x z} := by ext z; simp [mem_cone_iff h]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le continuous_const (co_cont x)

lemma cov_open (h : t.dt ≠ 0) : IsOpen {z | t.Cov z} := by
  have : {z | t.Cov z} = ⋂ x ∈ t.cs, {z | 0 < co t x z} := by ext z; simp [cov_iff h]
  rw [this]
  exact isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (co_cont x)

/-- the open cone comes close to every vector of the closed cone -/
lemma cov_dense (h : t.dt ≠ 0) {v : V4} (hv : v ∈ cone t.cs) : v ∈ closure {z | t.Cov z} := by
  let s : V4 := ∑ x ∈ t.cs, x
  have hs : s = ∑ x ∈ t.cs, (1 : ℝ) • x := by simp [s]
  have key : ∀ ε : ℝ, 0 < ε → t.Cov (v + ε • s) := by
    intro ε hε
    rw [cov_iff h]
    intro x hx
    have e : v + ε • s = ∑ x ∈ t.cs, (co t x v + ε) • x := by
      conv_lhs => rw [co_sum h v, hs, smul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by module
    rw [co_eq h e x hx]
    have := (mem_cone_iff h).mp hv x hx; linarith
  have ct : Tendsto (fun ε : ℝ => v + ε • s) (𝓝[>] 0) (𝓝 v) := by
    have : Tendsto (fun ε : ℝ => v + ε • s) (𝓝 0) (𝓝 (v + (0 : ℝ) • s)) := (by fun_prop : Continuous fun ε : ℝ => v + ε • s).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ct (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Straight
