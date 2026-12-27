import TwoPolygons.Perturb
/-! # Theorem Z for a closed polygon (no genericity of the spheres needed) -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset Topology Filter

section An2
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
lemma An.lin {F : E → V4} (hc : Continuous F) (h : ∀ (x d : E) (s : ℝ), F (x + s • d) = F x + s • F d) : An F := by
  refine ⟨hc, fun x d t i => ?_⟩
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
end An2

variable {I : Type} [Fintype I]

/-- parameters: normals, auxiliary vectors, cone point, test polygon -/
abbrev Par (I : Type) := (ℕ → V4) × (ℕ → V4) × V4 × (I → V4)

lemma an1 (k : ℕ) : An (fun θ : Par I => θ.1 k) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma an2 (k : ℕ) : An (fun θ : Par I => θ.2.1 k) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma an3 : An (fun θ : Par I => θ.2.2.1) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma an4 (i : I) : An (fun θ : Par I => θ.2.2.2 i) := An.lin (by fun_prop) fun _ _ _ => rfl

lemma Dne {a b c d : V4} {r : ℝ} (hr : r ≠ 0) (h : D a b c d = r ∨ D a b c d = -r) : D a b c d ≠ 0 := by
  rcases h with h | h <;> rw [h]
  · exact hr
  · exact neg_ne_zero.mpr hr

macro "permD" : tactic => `(tactic| first | (left; rfl) | (left; simp only [D_eq]; ring1) | (right; simp only [D_eq]; ring1))

/-- generic position of a triple that depends on the first two parameters, a cone point and an arc -/
lemma OD_gen6 {X1 X2 X3 : (ℕ → V4) → (ℕ → V4) → V4}
    (h1 : An fun θ : Par I => X1 θ.1 θ.2.1) (h2 : An fun θ : Par I => X2 θ.1 θ.2.1) (h3 : An fun θ : Par I => X3 θ.1 θ.2.1)
    (hw : ∃ ν ρ, cr3 (X1 ν ρ) (X2 ν ρ) (X3 ν ρ) ≠ 0) {i i' : I} (hi : i' ≠ i) :
    OD {θ : Par I | Gen6 θ.2.2.1 (X1 θ.1 θ.2.1) (X2 θ.1 θ.2.1) (X3 θ.1 θ.2.1) (θ.2.2.2 i) (θ.2.2.2 i')} := by
  classical
  obtain ⟨ν, ρ, hn⟩ := hw
  have hd : D (X1 ν ρ) (X2 ν ρ) (X3 ν ρ) (cr3 (X1 ν ρ) (X2 ν ρ) (X3 ν ρ)) ≠ 0 := by
    rw [← dot_cr3]; exact (dot_self_pos hn).ne'
  -- witness parameters
  let W : V4 → V4 → V4 → Par I := fun z a b => (ν, ρ, z, fun j => if j = i then a else b)
  have wi : ∀ z a b, (W z a b).2.2.2 i = a := fun z a b => by simp [W]
  have wi' : ∀ z a b, (W z a b).2.2.2 i' = b := fun z a b => by simp [W, hi]
  have wz : ∀ z a b, (W z a b).2.2.1 = z := fun z a b => rfl
  have w1 : ∀ z a b, (W z a b).1 = ν := fun z a b => rfl
  have w2 : ∀ z a b, (W z a b).2.1 = ρ := fun z a b => rfl
  have z := an3 (I := I)
  have e := an4 (I := I) i
  have f := an4 (I := I) i'
  generalize hx1 : X1 ν ρ = x1 at hd
  generalize hx2 : X2 ν ρ = x2 at hd
  generalize hx3 : X3 ν ρ = x3 at hd
  generalize cr3 x1 x2 x3 = n at hd
  have c0 := OD_D z h1 h2 h3 ⟨W n n n, by simp only [wz, w1, w2, hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c1 := OD_D z h1 h2 e ⟨W x3 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c2 := OD_D z h1 h2 f ⟨W x3 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c3 := OD_D z h1 h3 e ⟨W x2 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c4 := OD_D z h1 h3 f ⟨W x2 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c5 := OD_D z h1 e f ⟨W x2 x3 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c6 := OD_D z h2 h3 e ⟨W x1 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c7 := OD_D z h2 h3 f ⟨W x1 n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c8 := OD_D z h2 e f ⟨W x1 x3 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c9 := OD_D z h3 e f ⟨W x1 x2 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c10 := OD_D h1 h2 h3 e ⟨W n n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c11 := OD_D h1 h2 h3 f ⟨W n n n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c12 := OD_D h1 h2 e f ⟨W n x3 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c13 := OD_D h1 h3 e f ⟨W n x2 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have c14 := OD_D h2 h3 e f ⟨W n x1 n, by simp only [wz, w1, w2, wi, wi', hx1, hx2, hx3]; exact Dne hd (by permD)⟩
  have all := (((((((((((((c0.inter c1).inter c2).inter c3).inter c4).inter c5).inter c6).inter c7).inter c8).inter c9).inter c10).inter c11).inter c12).inter c13).inter c14
  convert all using 1
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩

/-- vertices and nodes as functions of the parameters -/
noncomputable def uu (M : ℕ) (ν ρ : ℕ → V4) (k : ℕ) : V4 := cr3 (ν (k - 1)) (ν (sc M k)) (ρ k)
noncomputable def qq (ν : ℕ → V4) (m : ℕ) : V4 := cr3 (ν m) (ν (m + 1)) (ν (m + 2))

def e0 : V4 := ![1, 0, 0, 0]
def e1 : V4 := ![0, 1, 0, 0]
def e2 : V4 := ![0, 0, 1, 0]
def e3 : V4 := ![0, 0, 0, 1]

lemma ne_of_D {a b c d : V4} (h : D a b c d ≠ 0) : cr3 a b c ≠ 0 := by
  intro H; apply h; rw [← dot_cr3, H]; simp [dot]

macro "numw" : tactic => `(tactic| (refine ne_of_D (d := e0 + e1 + e2 + e3) ?_; simp [D_eq, cr3, e0, e1, e2, e3]))

lemma witA (M k : ℕ) (hk : k < M + 3) : ∃ ν ρ : ℕ → V4,
    cr3 (uu M ν ρ (k - 1)) (uu M ν ρ (sc M k)) (qq ν (k - 2)) ≠ 0 := by
  rcases k with _ | _ | k
  · refine ⟨fun j => if j = 0 then e2 else if j = 1 then e1 else e0, fun _ => e3, ?_⟩
    have s0 : sc M 0 = 1 := by unfold sc; omega
    have s1 : sc M 1 = 2 := by unfold sc; omega
    simp only [uu, qq, s0, s1]
    norm_num
    numw
  · refine ⟨fun j => if j = 0 then e0 else if j = 1 then e2 else e1, fun _ => e3, ?_⟩
    have s0 : sc M 0 = 1 := by unfold sc; omega
    have s1 : sc M 1 = 2 := by unfold sc; omega
    have s2 : sc M 2 ≠ 0 := by unfold sc; omega
    have s3 : sc M 2 ≠ 1 := by unfold sc; omega
    simp only [uu, qq, s0, s1, zero_add]
    norm_num [s2, s3]
    numw
  · refine ⟨fun j => if j = k + 2 then e2 else if j = k then e0 else e1, fun _ => e3, ?_⟩
    have s0 : sc M (k + 1) = k + 2 := by unfold sc; omega
    have a1 : k + 2 - 1 = k + 1 := by omega
    have a2 : k + 2 - 2 = k := by omega
    have a3 : k + 1 - 1 = k := by omega
    by_cases hl : k + 2 = M + 2
    · have s1 : sc M (k + 2) = k + 2 := by unfold sc; omega
      simp only [uu, qq, s0, s1, a1, a2, a3, show k + 1 + 1 = k + 2 from rfl]
      norm_num
      numw
    · have s1 : sc M (k + 2) = k + 3 := by unfold sc; omega
      have s2 : sc M (k + 3) ≠ k + 2 := by unfold sc; omega
      have s3 : sc M (k + 3) ≠ k := by unfold sc; omega
      have a4 : k + 3 - 1 = k + 2 := by omega
      simp only [uu, qq, s0, s1, a1, a2, a3, a4, show k + 1 + 1 = k + 2 from rfl]
      norm_num [s2, s3]
      numw

lemma witB (M m : ℕ) (hm : m < M) : ∃ ν ρ : ℕ → V4,
    cr3 (qq ν m) (uu M ν ρ (m + 3)) (qq ν (m + 1)) ≠ 0 := by
  refine ⟨fun j => if j = m then e0 else if j = m + 1 then e1 else if j = m + 2 then e2 else e3, fun _ => e0, ?_⟩
  have s0 : sc M (m + 3) ≠ m := by unfold sc; omega
  have s1 : sc M (m + 3) ≠ m + 1 := by unfold sc; omega
  have s2 : sc M (m + 3) ≠ m + 2 := by unfold sc; omega
  have a1 : m + 3 - 1 = m + 2 := by omega
  simp only [uu, qq, a1, show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl]
  norm_num [s0, s1, s2]
  numw

lemma witB' (M m : ℕ) (hm : m < M) : ∃ ν ρ : ℕ → V4,
    cr3 (qq ν m) (uu M ν ρ (m + 2)) (qq ν (m + 1)) ≠ 0 := by
  refine ⟨fun j => if j = m then e0 else if j = m + 1 then e1 else if j = m + 2 then e2 else e3, fun _ => e0, ?_⟩
  have s0 : sc M (m + 2) = m + 3 := by unfold sc; omega
  have a1 : m + 2 - 1 = m + 1 := by omega
  simp only [uu, qq, a1, s0, show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl]
  norm_num
  numw

lemma an_uu (M k : ℕ) : An fun θ : Par I => uu M θ.1 θ.2.1 k := An.cr3 (an1 _) (an1 _) (an2 _)
lemma an_qq (m : ℕ) : An fun θ : Par I => qq θ.1 m := An.cr3 (an1 _) (an1 _) (an1 _)

lemma dot_cr3_1 (a b c : V4) : dot a (cr3 a b c) = 0 := by rw [dot_comm, dot_cr3]; simp only [D_eq]; ring
lemma dot_cr3_2 (a b c : V4) : dot b (cr3 a b c) = 0 := by rw [dot_comm, dot_cr3]; simp only [D_eq]; ring
lemma dot_cr3_3 (a b c : V4) : dot c (cr3 a b c) = 0 := by rw [dot_comm, dot_cr3]; simp only [D_eq]; ring

lemma OD.congr {E : Type*} [TopologicalSpace E] {S T : Set E} (h : OD S) (e : ∀ x, x ∈ T ↔ x ∈ S) : OD T := by
  rwa [Set.ext e]

/-- the ladder hypotheses hold on an open dense set of parameters -/
lemma OD_ladder (M : ℕ) (σ : Equiv.Perm I) (hσ : ∀ i, σ i ≠ i) :
    OD {θ : Par I | Ladder M (uu M θ.1 θ.2.1) (qq θ.1) θ.1 θ.2.2.1 θ.2.2.2 (fun i => θ.2.2.2 (σ i))} := by
  have A := OD.range (M + 3) fun k hk => OD.all fun i : I =>
    OD_gen6 (X1 := fun ν ρ => uu M ν ρ (k - 1)) (X2 := fun ν ρ => uu M ν ρ (sc M k)) (X3 := fun ν _ => qq ν (k - 2))
      (an_uu M _) (an_uu M _) (an_qq _) (witA M k hk) (hσ i)
  have B := OD.range M fun m hm => OD.all fun i : I =>
    OD_gen6 (X1 := fun ν _ => qq ν m) (X2 := fun ν ρ => uu M ν ρ (m + 3)) (X3 := fun ν _ => qq ν (m + 1))
      (an_qq _) (an_uu M _) (an_qq _) (witB M m hm) (hσ i)
  have B' := OD.range M fun m hm => OD.all fun i : I =>
    OD_gen6 (X1 := fun ν _ => qq ν m) (X2 := fun ν ρ => uu M ν ρ (m + 2)) (X3 := fun ν _ => qq ν (m + 1))
      (an_qq _) (an_uu M _) (an_qq _) (witB' M m hm) (hσ i)
  have P := OD.range (M + 3) (S := fun k => {θ : Par I | ∀ i : I, θ ∈ {θ : Par I | dot (θ.1 k) (θ.2.2.2 i) ≠ 0}}) fun k _ => OD.all fun i : I => by
    refine OD_of ?_ ?_ ⟨(fun _ => e0, fun _ => e0, e0, fun _ => e0), by simp [dot, e0]⟩
    · unfold dot; fun_prop
    · intro x d t
      have a := (an1 (I := I) k).2 x d t
      have b := (an4 (I := I) i).2 x d t
      have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
      have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
      unfold dot; an
  have all := ((A.inter B).inter B').inter P
  refine all.congr fun θ => ⟨fun L => ?_, fun h => ?_⟩
  · exact ⟨⟨⟨fun k hk i => L.hA k hk i, fun m hm i => L.hB m hm i⟩, fun m hm i => L.hB' m hm i⟩, fun k hk i => L.hp k hk i⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact {
          hA := h1, hB := h2, hB' := h3
          o1 := by
            intro k hk
            rcases k with _ | k
            · exact dot_cr3_1 _ _ _
            · have : sc M (k + 1 - 1) = k + 1 := by unfold sc; omega
              unfold uu; rw [this]; exact dot_cr3_2 _ _ _
          o2 := by
            intro k hk
            by_cases hl : k = M + 2
            · have : sc M (sc M k) = k := by unfold sc; omega
              unfold uu; rw [this]; exact dot_cr3_2 _ _ _
            · have : sc M k - 1 = k := by unfold sc; omega
              unfold uu; rw [this]; exact dot_cr3_1 _ _ _
          q0 := fun m _ => dot_cr3_1 _ _ _
          q1 := fun m _ => dot_cr3_2 _ _ _
          q2 := fun m _ => dot_cr3_3 _ _ _
          hp := h4
          hp' := fun k hk i => h4 k hk (σ i) }

/-! ## From the ladder to a closed polygon -/

/-- corner index and vertex index in ladder order, `n = M + 3` corners -/
def cor (M k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else M + 2 - k / 2
def ver (M k : ℕ) : ℕ := if k % 2 = 1 then (k + 1) / 2 else M + 3 - k / 2

lemma sum_cor (M : ℕ) (F : ℕ → ℤ) : ∑ k ∈ range (M + 3), F (cor M k) = ∑ i ∈ range (M + 3), F i := by
  refine Finset.sum_nbij' (cor M) (fun i => if i ≤ (M + 2) / 2 then 2 * i else 2 * (M + 2 - i) + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at *; unfold cor; split <;> omega
  · intro i hi; simp only [Finset.mem_range] at *; split <;> omega
  · intro k hk; simp only [Finset.mem_range] at *; unfold cor
    by_cases h : k % 2 = 0
    · simp only [h, ite_true]; split <;> omega
    · simp only [h, ite_false]; split <;> omega
  · intro i hi; simp only [Finset.mem_range] at *; unfold cor
    by_cases h : i ≤ (M + 2) / 2
    · simp only [h, ite_true]; split <;> omega
    · simp only [h, ite_false]; split <;> omega
  · intro k _; rfl

/-- edge of ladder corner `k`: for even `k` it is `[y i, y (i+1)]`, for odd `k` it is reversed -/
lemma edge_even {M k : ℕ} {y : ℕ → V4} (hy : y (M + 3) = y 0) (hk : k < M + 3) (h : k % 2 = 0) :
    y (ver M (k - 1)) = y (cor M k) ∧ y (ver M (sc M k)) = y (cor M k + 1) := by
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl | hp
    · have : ver M (0 - 1) = M + 3 := by unfold ver; simp
      rw [this, hy]; unfold cor; simp
    · congr 1; unfold ver cor; split_ifs <;> omega
  · congr 1; unfold ver cor sc; split_ifs <;> omega

lemma edge_odd {M k : ℕ} {y : ℕ → V4} (hk : k < M + 3) (h : k % 2 = 1) :
    y (ver M (k - 1)) = y (cor M k + 1) ∧ y (ver M (sc M k)) = y (cor M k) := by
  constructor
  · congr 1; unfold ver cor; split_ifs <;> omega
  · congr 1; unfold ver cor sc; split_ifs <;> omega

lemma gram_ne {a b v v' : V4} (h1 : dot a v = 0) (h2 : dot b v ≠ 0) (h3 : dot a v' ≠ 0) :
    dot a a * dot b b - dot a b * dot a b ≠ 0 := by
  intro H
  have ha : a ≠ 0 := by rintro rfl; apply h3; simp [dot]
  have pa := dot_self_pos ha
  by_cases hd : dot a a • b - dot a b • a = 0
  · have := congrArg (fun x => dot x v) hd
    simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have e : dot a a * dot b v - dot a b * dot a v = 0 := by
      simp only [dot]; linarith
    rw [h1, mul_zero, sub_zero] at e
    exact (mul_ne_zero pa.ne' h2) e
  · have := dot_self_pos hd
    have e : dot (dot a a • b - dot a b • a) (dot a a • b - dot a b • a) = dot a a * (dot a a * dot b b - dot a b * dot a b) := by
      simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, H, mul_zero] at this
    exact lt_irrefl _ this

lemma cr3_smul (a b x : V4) (r : ℝ) : cr3 a b (r • x) = r • cr3 a b x := by
  funext i
  fin_cases i <;> simp only [cr3, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

lemma D_ne_swap12 {a b c d : V4} (h : D a b c d ≠ 0) : D b a c d ≠ 0 := by rw [D_swap12]; exact neg_ne_zero.mpr h
lemma D_ne_swap23 {a b c d : V4} (h : D a b c d ≠ 0) : D a c b d ≠ 0 := by rw [D_swap23]; exact neg_ne_zero.mpr h

lemma Gen5.swap {a b c p q : V4} (h : Gen5 a b c p q) : Gen5 a c b p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨D_ne_swap23 h1, D_ne_swap23 h2, D_ne_swap12 h3, h5, h4⟩

lemma Closed.perm (w : I → V4) (σ : Equiv.Perm I) : Closed w (fun i => w (σ i)) :=
  fun F => Equiv.sum_comp σ fun i => F (w i)

/-- **Theorem Z** for a closed polygon `y 0, ..., y (n-1)` (`n = M+3`), great spheres
`span (y i, c i, y (i+1))`, and a test cycle with arcs `[w i, w (σ i)]`; multiplied by 2. -/
theorem Z_closed {M : ℕ} {y c : ℕ → V4} (hy : y (M + 3) = y 0) {z : V4} {w : I → V4} {σ : Equiv.Perm I}
    (hσ : ∀ i, σ i ≠ i)
    (H1 : ∀ i < M + 3, ∀ j, Gen5 z (y i) (y (i + 1)) (w j) (w (σ j)))
    (H2 : ∀ i < M + 3, ∀ j, D (y i) (c i) (y (i + 1)) (w j) ≠ 0)
    (H3 : ∀ i < M + 3, ∀ i' < M + 3, i ≠ i' → ∃ v, D (y i) (c i) (y (i + 1)) v = 0 ∧ D (y i') (c i') (y (i' + 1)) v ≠ 0) :
    2 * ∑ i ∈ range (M + 3), Gt w (fun j => w (σ j)) z (y i) (y (i + 1))
      ≤ ∑ i ∈ range (M + 3), ∑ j, z2 (y i) (c i) (y (i + 1)) (w j) (w (σ j)) := by
  let N : ℕ → V4 := fun k => cr3 (y (cor M k)) (c (cor M k)) (y (cor M k + 1))
  let U : ℕ → V4 := fun k => y (ver M k)
  let Gr : ℕ → ℝ := fun k => dot (N (k - 1)) (N (k - 1)) * dot (N (sc M k)) (N (sc M k)) - dot (N (k - 1)) (N (sc M k)) * dot (N (k - 1)) (N (sc M k))
  let R : ℕ → V4 := fun k => (-(Gr k)⁻¹) • cr3 (N (k - 1)) (N (sc M k)) (U k)
  let θ₀ : Par I := (N, R, z, w)
  have cor_lt : ∀ k < M + 3, cor M k < M + 3 := by intro k hk; unfold cor; split <;> omega
  -- corner k contains its edge
  have o1 : ∀ k < M + 3, dot (N k) (U (k - 1)) = 0 := by
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show U (k - 1) = y (cor M k) from (edge_even hy hk h).1]; exact (dot_comm _ _).trans (dot_cr3_1 _ _ _)
    · rw [show U (k - 1) = y (cor M k + 1) from (edge_odd hk h).1]; exact (dot_comm _ _).trans (dot_cr3_3 _ _ _)
  have o2 : ∀ k < M + 3, dot (N k) (U (sc M k)) = 0 := by
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show U (sc M k) = y (cor M k + 1) from (edge_even hy hk h).2]; exact (dot_comm _ _).trans (dot_cr3_3 _ _ _)
    · rw [show U (sc M k) = y (cor M k) from (edge_odd hk h).2]; exact (dot_comm _ _).trans (dot_cr3_1 _ _ _)
  have uU : ∀ k < M + 3, uu M N R k = U k := by
    intro k hk
    have a1 : dot (N (k - 1)) (U k) = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · exact o1 0 (by omega)
      · have := o2 (k - 1) (by omega)
        rwa [show sc M (k - 1) = k by unfold sc; omega] at this
    have a2 : dot (N (sc M k)) (U k) = 0 := by
      by_cases hl : k = M + 2
      · have := o2 k hk
        have e : sc M k = k := by unfold sc; omega
        rw [e] at this ⊢; exact this
      · have := o1 (sc M k) (by unfold sc; omega)
        rwa [show sc M k - 1 = k by unfold sc; omega] at this
    have hG : Gr k ≠ 0 := by
      have q1 : k - 1 < M + 3 := by omega
      have q2 : sc M k < M + 3 := by unfold sc; omega
      have ne : cor M (k - 1) ≠ cor M (sc M k) := by unfold cor sc; split_ifs <;> omega
      obtain ⟨v, hv1, hv2⟩ := H3 _ (cor_lt _ q1) _ (cor_lt _ q2) ne
      obtain ⟨v', hv1', hv2'⟩ := H3 _ (cor_lt _ q2) _ (cor_lt _ q1) ne.symm
      exact gram_ne (v := v) (v' := v') (by rw [dot_cr3]; exact hv1) (by rw [dot_cr3]; exact hv2) (by rw [dot_cr3]; exact hv2')
    unfold uu
    rw [cr3_smul, cr3_cr3 _ _ _ a1 a2, smul_smul]
    have : -(Gr k)⁻¹ * -(dot (N (k - 1)) (N (k - 1)) * dot (N (sc M k)) (N (sc M k)) - dot (N (k - 1)) (N (sc M k)) * dot (N (k - 1)) (N (sc M k))) = 1 := by
      rw [neg_mul_neg]; exact inv_mul_cancel₀ hG
    rw [this, one_smul]
  -- general position at the start
  have g0 : ∀ k < M + 3, ∀ j, Gen5 z (U (k - 1)) (U (sc M k)) (w j) (w (σ j)) := by
    intro k hk j
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show U (k - 1) = y (cor M k) from (edge_even hy hk h).1, show U (sc M k) = y (cor M k + 1) from (edge_even hy hk h).2]
      exact H1 _ (cor_lt k hk) j
    · rw [show U (k - 1) = y (cor M k + 1) from (edge_odd hk h).1, show U (sc M k) = y (cor M k) from (edge_odd hk h).2]
      exact (H1 _ (cor_lt k hk) j).swap
  have s0 : ∀ k < M + 3, ∀ j, dot (N k) (w j) ≠ 0 := by
    intro k hk j; rw [dot_cr3]; exact H2 _ (cor_lt k hk) j
  -- the signs are the same near the start
  have ev : ∀ᶠ θ : Par I in 𝓝 θ₀, ∀ k ∈ range (M + 3), ∀ j : I,
      Gt θ.2.2.2 (fun j => θ.2.2.2 (σ j)) θ.2.2.1 (uu M θ.1 θ.2.1 (k - 1)) (uu M θ.1 θ.2.1 (sc M k))
        = Gt w (fun j => w (σ j)) z (U (k - 1)) (U (sc M k)) ∧
      wt M (uu M θ.1 θ.2.1) θ.1 (θ.2.2.2 j) (θ.2.2.2 (σ j)) k = wt M U N (w j) (w (σ j)) k := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hk := Finset.mem_range.mp hk
    rw [Filter.eventually_all]
    intro j₀
    have q1 : k - 1 < M + 3 := by omega
    have q2 : sc M k < M + 3 := by unfold sc; omega
    have u1 : uu M θ₀.1 θ₀.2.1 (k - 1) = U (k - 1) := uU _ q1
    have u2 : uu M θ₀.1 θ₀.2.1 (sc M k) = U (sc M k) := uU _ q2
    have E : ∀ j : I, ∀ᶠ θ : Par I in 𝓝 θ₀,
        gt θ.2.2.1 (uu M θ.1 θ.2.1 (k - 1)) (uu M θ.1 θ.2.1 (sc M k)) (θ.2.2.2 j) (θ.2.2.2 (σ j)) = gt z (U (k - 1)) (U (sc M k)) (w j) (w (σ j))
        ∧ nb (uu M θ.1 θ.2.1 (k - 1)) (uu M θ.1 θ.2.1 (sc M k)) (θ.2.2.2 j) (θ.2.2.2 (σ j)) = nb (U (k - 1)) (U (sc M k)) (w j) (w (σ j)) := by
      intro j
      have G := g0 k hk j
      have n1 := nb_ev an3 (an_uu M (k - 1)) (an_uu M (sc M k)) (an4 j) (x := θ₀) (by rw [u1, u2]; exact G.h1)
      have n2 := nb_ev an3 (an_uu M (k - 1)) (an_uu M (sc M k)) (an4 (σ j)) (x := θ₀) (by rw [u1, u2]; exact G.h2)
      have n3 := nb_ev (an_uu M (k - 1)) (an_uu M (sc M k)) (an4 j) (an4 (σ j)) (x := θ₀) (by rw [u1, u2]; exact G.h3)
      have n4 := nb_ev an3 (an_uu M (sc M k)) (an4 j) (an4 (σ j)) (x := θ₀) (by rw [u2]; exact G.h4)
      have n5 := nb_ev an3 (an_uu M (k - 1)) (an4 j) (an4 (σ j)) (x := θ₀) (by rw [u1]; exact G.h5)
      filter_upwards [n1, n2, n3, n4, n5] with θ m1 m2 m3 m4 m5
      rw [u1, u2] at m1 m2 m3
      rw [u2] at m4
      rw [u1] at m5
      refine ⟨?_, m3.2⟩
      rw [gt_eq ⟨m1.1, m2.1, m3.1, m4.1, m5.1⟩, gt_eq G, m1.2, m2.2, m3.2, m4.2, m5.2]
    have Sd : ∀ j : I, ∀ᶠ θ : Par I in 𝓝 θ₀, sd (θ.1 k) (θ.2.2.2 j) = sd (N k) (w j) := by
      intro j
      have cont : Continuous fun θ : Par I => dot (θ.1 k) (θ.2.2.2 j) := by unfold dot; fun_prop
      have c := cont.continuousAt (x := θ₀)
      have h := s0 k hk j
      rcases lt_or_gt_of_ne h with h | h
      · filter_upwards [c.eventually_lt continuousAt_const h] with θ hθ
        unfold sd; simp [hθ, h]
      · filter_upwards [continuousAt_const.eventually_lt c h] with θ hθ
        unfold sd; simp [not_lt.mpr hθ.le, not_lt.mpr h.le]
    have E' := (Filter.eventually_all).mpr E
    filter_upwards [E', Sd j₀, Sd (σ j₀)] with θ hE h1 h2
    refine ⟨?_, ?_⟩
    · unfold Gt; exact Finset.sum_congr rfl fun j _ => (hE j).1
    · unfold wt; rw [h1, h2, (hE j₀).2]
  obtain ⟨θ, L, hθ⟩ := ((mem_closure_iff_frequently.mp ((OD_ladder M σ hσ).2 θ₀)).and_eventually ev).exists
  have B := Ladder.bound L (Closed.perm _ σ)
  have l1 : ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt θ.2.2.2 (fun j => θ.2.2.2 (σ j)) θ.2.2.1 (uu M θ.1 θ.2.1 (k - 1)) (uu M θ.1 θ.2.1 (sc M k))
      = ∑ i ∈ range (M + 3), Gt w (fun j => w (σ j)) z (y i) (y (i + 1)) := by
    rw [← sum_cor M fun i => Gt w (fun j => w (σ j)) z (y i) (y (i + 1))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    by_cases hI : Nonempty I
    · obtain ⟨j⟩ := hI
      rw [(hθ k hk j).1]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_mul, show U (k - 1) = y (cor M k) from (edge_even hy hk' h).1, show U (sc M k) = y (cor M k + 1) from (edge_even hy hk' h).2]
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr h), show U (k - 1) = y (cor M k + 1) from (edge_odd hk' h).1, show U (sc M k) = y (cor M k) from (edge_odd hk' h).2,
          Gt_swap (H1 _ (cor_lt k hk'))]; ring
    · have : IsEmpty I := not_nonempty_iff.mp hI
      simp [Gt]
  have l2 : ∑ k ∈ range (M + 3), ∑ j, wt M (uu M θ.1 θ.2.1) θ.1 (θ.2.2.2 j) (θ.2.2.2 (σ j)) k
      = ∑ i ∈ range (M + 3), ∑ j, z2 (y i) (c i) (y (i + 1)) (w j) (w (σ j)) := by
    rw [← sum_cor M fun i => ∑ j, z2 (y i) (c i) (y (i + 1)) (w j) (w (σ j))]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
    have hk' := Finset.mem_range.mp hk
    rw [(hθ k hk j).2]
    have sdN : ∀ x, sd (N k) x = nb (y (cor M k)) (c (cor M k)) (y (cor M k + 1)) x := by
      intro x; unfold sd nb; rw [dot_cr3]
    unfold wt z2
    rw [sdN, sdN]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show U (k - 1) = y (cor M k) from (edge_even hy hk' h).1, show U (sc M k) = y (cor M k + 1) from (edge_even hy hk' h).2]
      simp [h]
    · rw [show U (k - 1) = y (cor M k + 1) from (edge_odd hk' h).1, show U (sc M k) = y (cor M k) from (edge_odd hk' h).2,
        nb_swap12 (H1 _ (cor_lt k hk') j).h3]
      simp [h]
  rw [l1, l2] at B
  exact B

end TwoPolygons
