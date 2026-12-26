import LeanShapes.Examples
import LeanShapes.Corollaries

/-!
# A checker for concrete shapes with whole coordinates (written by the reviewer, S14)
Everything about a concrete shape (corners `P i`, map `M i`, counting point `z`, all whole numbers) is reduced to signs of
determinants of whole numbers, which the kernel computes.  The facets are found from the definition of `IsFacet` alone:
Euler's relation is not used.
-/
open Finset TwoPolygons Function

namespace Shapes.Check
set_option maxRecDepth 20000

/-- 4 x 4 determinant of whole numbers -/
def d4 (a b c d : Fin 4 → ℤ) : ℤ :=
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
  - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
  + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
  - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

/-- the vector `x` without its entry `j` -/
def cut (j : Fin 5) (x : Fin 5 → ℤ) : Fin 4 → ℤ := fun i => x (j.succAbove i)

/-- 5 x 5 determinant of whole numbers, by its first row -/
def d5 (a b c d e : Fin 5 → ℤ) : ℤ :=
  a 0 * d4 (cut 0 b) (cut 0 c) (cut 0 d) (cut 0 e) - a 1 * d4 (cut 1 b) (cut 1 c) (cut 1 d) (cut 1 e)
    + a 2 * d4 (cut 2 b) (cut 2 c) (cut 2 d) (cut 2 e) - a 3 * d4 (cut 3 b) (cut 3 c) (cut 3 d) (cut 3 e)
    + a 4 * d4 (cut 4 b) (cut 4 c) (cut 4 d) (cut 4 e)

def r5 (x : Fin 5 → ℤ) : V5 := fun k => (x k : ℝ)
def r4 (x : Fin 4 → ℤ) : V4 := fun k => (x k : ℝ)

lemma d4_cast (a b c d : Fin 4 → ℤ) : D (r4 a) (r4 b) (r4 c) (r4 d) = (d4 a b c d : ℝ) := by
  rw [D_eq]; unfold d4 r4; push_cast; ring

lemma D5_det (v : Fin 5 → V5) : D5 v = (Matrix.of v).det := detRow_eq v

lemma d5_cast (a b c d e : Fin 5 → ℤ) : D5 ![r5 a, r5 b, r5 c, r5 d, r5 e] = (d5 a b c d e : ℝ) := by
  have h : ∀ j : Fin 5, ((Matrix.of ![r5 a, r5 b, r5 c, r5 d, r5 e]).submatrix Fin.succ j.succAbove).det
      = (d4 (cut j b) (cut j c) (cut j d) (cut j e) : ℝ) := by
    intro j
    rw [← d4_cast]
    unfold D
    congr 1
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [D5_det, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [h]
  unfold d5 r5
  simp
  ring

section
variable {n : ℕ} (P : Fin n → Fin 5 → ℤ)

noncomputable def pt (i : Fin n) : V5 := r5 (P i)
noncomputable def XX : Finset V5 := univ.image (pt P)

/-- the five conditions on the corners: different points with first coordinate 1, any five independent -/
def okConf : Prop := (∀ i, P i 0 = 1) ∧ (∀ i j, P i = P j → i = j) ∧
  ∀ a b c d e : Fin n, a < b → b < c → c < d → d < e → d5 (P a) (P b) (P c) (P d) (P e) ≠ 0
instance : Decidable (okConf P) := by unfold okConf; infer_instance

lemma pt_inj (h : okConf P) : Injective (pt P) := fun i j e => h.2.1 i j <| by
  funext k; have := congrFun e k; simp only [pt, r5] at this; exact_mod_cast this

lemma d5_pt (a b c d e : Fin n) : D5 ![pt P a, pt P b, pt P c, pt P d, pt P e] = (d5 (P a) (P b) (P c) (P d) (P e) : ℝ) :=
  d5_cast _ _ _ _ _

/-- names in increasing order for the members of a set of size `k` -/
lemma enum {k : ℕ} {T : Finset (Fin n)} (hT : T.card = k) : ∃ e : Fin k → Fin n, StrictMono e ∧ T = univ.image e :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono, by
    apply coe_injective; rw [coe_image, coe_univ, Set.image_univ]; exact (T.range_orderEmbOfFin hT).symm⟩

lemma config (h : okConf P) (hn : 5 ≤ n) : Config (XX P) := by
  classical
  constructor
  · intro S hS h5
    obtain ⟨T, _, rfl⟩ := Finset.subset_image_iff.mp hS
    rw [card_image_of_injective _ (pt_inj P h)] at h5
    obtain ⟨T5, h1, _, h2⟩ := exists_subsuperset_card_eq (subset_univ T) h5 (by simpa using hn)
    obtain ⟨e, he, rfl⟩ := enum h2
    have hd : (Matrix.of ![pt P (e 0), pt P (e 1), pt P (e 2), pt P (e 3), pt P (e 4)]).det ≠ 0 := by
      have : D5 ![pt P (e 0), pt P (e 1), pt P (e 2), pt P (e 3), pt P (e 4)] ≠ 0 := by
        have k := h.2.2 (e 0) (e 1) (e 2) (e 3) (e 4) (he (by decide)) (he (by decide)) (he (by decide)) (he (by decide))
        rw [d5_pt]; exact_mod_cast k
      rwa [D5_det] at this
    have l1 := Matrix.linearIndependent_rows_of_det_ne_zero hd
    have l2 : LinearIndependent ℝ (fun i : Fin 5 => pt P (e i)) := by
      have : (fun i : Fin 5 => pt P (e i)) = (Matrix.of ![pt P (e 0), pt P (e 1), pt P (e 2), pt P (e 3), pt P (e 4)]).row := by
        funext i; fin_cases i <;> rfl
      rw [this]; exact l1
    have l3 : LinearIndepOn ℝ id (Set.range fun i : Fin 5 => pt P (e i)) := l2.linearIndepOn_id
    refine l3.mono ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (h1 hi)
    exact ⟨j, rfl⟩
  · refine ⟨LinearMap.proj 0, fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simp [pt, r5, h.1 i]

lemma card_XX (h : okConf P) : (XX P).card = n := by
  unfold XX; rw [card_image_of_injective _ (pt_inj P h)]; simp

/-- all other corners lie on the side `s` of the hyperplane through the corners `a, b, c, d` -/
def side (s : ℤ) (a b c d : Fin n) : Prop :=
  ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → 0 < s * d5 (P a) (P b) (P c) (P d) (P i)
instance (s : ℤ) (a b c d : Fin n) : Decidable (side P s a b c d) := by unfold side; infer_instance

lemma im4 (a b c d : Fin n) : ({pt P a, pt P b, pt P c, pt P d} : Finset V5) = ({a, b, c, d} : Finset (Fin n)).image (pt P) := by
  simp only [image_insert, image_singleton]

lemma card4 {a b c d : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d) : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
  rw [card_eq_four]
  exact ⟨a, b, c, d, h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne, h2.ne, (h2.trans h3).ne, h3.ne, rfl⟩

/-- **facets are recognised by determinants**, both directions, from the definition -/
lemma facet_iff (h : okConf P) (hn : 5 ≤ n) {a b c d : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    IsFacet (XX P) {pt P a, pt P b, pt P c, pt P d} ↔ side P 1 a b c d ∨ side P (-1) a b c d := by
  classical
  have hX := config P h hn
  have h5 : 5 ≤ (XX P).card := by rw [card_XX P h]; exact hn
  have inj := pt_inj P h
  constructor
  · intro ht
    have ne := D5_facet_ne hX h5 ht
    have key : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → ∃ y : ℝ, 0 < y ∧
        (d5 (P a) (P b) (P c) (P d) (P i) : ℝ) = D5 ![pt P a, pt P b, pt P c, pt P d, ∑ x ∈ XX P, x] * y := by
      intro i i1 i2 i3 i4
      refine ⟨_, (nf_spec hX h5 ht).2.1 (pt P i) (mem_image_of_mem _ (mem_univ _)) ?_, ?_⟩
      · simp [inj.eq_iff, i1, i2, i3, i4]
      · rw [← D5_facet hX h5 ht, ← d5_cast]; rfl
    rcases lt_or_gt_of_ne ne with neg | pos
    · right
      intro i i1 i2 i3 i4
      obtain ⟨y, y0, e⟩ := key i i1 i2 i3 i4
      have : (0 : ℝ) < ((-1 * d5 (P a) (P b) (P c) (P d) (P i) : ℤ) : ℝ) := by push_cast; rw [e]; nlinarith
      exact_mod_cast this
    · left
      intro i i1 i2 i3 i4
      obtain ⟨y, y0, e⟩ := key i i1 i2 i3 i4
      have : (0 : ℝ) < ((1 * d5 (P a) (P b) (P c) (P d) (P i) : ℤ) : ℝ) := by push_cast; rw [e]; nlinarith
      exact_mod_cast this
  · intro hs
    obtain ⟨s, hs⟩ : ∃ s : ℤ, side P s a b c d := hs.elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩
    refine ⟨?_, ?_, (s : ℝ) • D5lin (pt P a) (pt P b) (pt P c) (pt P d), ?_, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    · rw [im4, card_image_of_injective _ inj, card4 h1 h2 h3]
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [LinearMap.smul_apply, D5lin_apply]
      rcases hx with rfl | rfl | rfl | rfl
      · rw [D5.map_eq_zero_of_eq _ (i := 0) (j := 4) rfl (by decide), smul_zero]
      · rw [D5.map_eq_zero_of_eq _ (i := 1) (j := 4) rfl (by decide), smul_zero]
      · rw [D5.map_eq_zero_of_eq _ (i := 2) (j := 4) rfl (by decide), smul_zero]
      · rw [D5.map_eq_zero_of_eq _ (i := 3) (j := 4) rfl (by decide), smul_zero]
    · intro x hx hx'
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, inj.eq_iff, not_or] at hx'
      rw [LinearMap.smul_apply, D5lin_apply, smul_eq_mul]
      unfold pt; rw [d5_cast]
      exact_mod_cast hs i hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2

abbrev Q4 (n : ℕ) := Fin n × Fin n × Fin n × Fin n
def st4 (q : Q4 n) : Finset (Fin n) := {q.1, q.2.1, q.2.2.1, q.2.2.2}

/-- `T` is the list of all facets, each written in increasing order -/
def okList (T : Finset (Q4 n)) : Prop :=
  (∀ q ∈ T, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) ∧
  (∀ a b c d : Fin n, a < b → b < c → c < d → ((a, b, c, d) ∈ T ↔ (side P 1 a b c d ∨ side P (-1) a b c d))) ∧
  ∀ i, ∃ q ∈ T, i ∈ st4 q
instance (T : Finset (Q4 n)) : Decidable (okList P T) := by
  unfold okList
  have i1 : Decidable (∀ q ∈ T, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) := inferInstance
  have i2 : Decidable (∀ a b c d : Fin n, a < b → b < c → c < d →
    ((a, b, c, d) ∈ T ↔ (side P 1 a b c d ∨ side P (-1) a b c d))) := inferInstance
  have i4 : Decidable (∀ i, ∃ q ∈ T, i ∈ st4 q) := inferInstance
  infer_instance

/-- four corners in increasing order are determined by their set -/
lemma st4_inj {q q' : Q4 n} (h : q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)
    (h' : q'.1 < q'.2.1 ∧ q'.2.1 < q'.2.2.1 ∧ q'.2.2.1 < q'.2.2.2) (e : st4 q = st4 q') : q = q' := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  have mono : ∀ {a b c d : Fin n}, a < b → b < c → c < d → StrictMono ![a, b, c, d] := fun h1 h2 h3 =>
    Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exacts [h1, h2, h3]
  have r : ∀ a b c d : Fin n, Set.range ![a, b, c, d] = ((st4 (a, b, c, d) : Finset (Fin n)) : Set (Fin n)) := by
    intro a b c d; ext x; simp [st4, eq_comm]; tauto
  have k := (StrictMono.range_inj_of_wellFoundedLT (mono h.1 h.2.1 h.2.2) (mono h'.1 h'.2.1 h'.2.2)).mp (by rw [r, r, e])
  have k0 := congrFun k 0
  have k1 := congrFun k 1
  have k2 := congrFun k 2
  have k3 := congrFun k 3
  simp only [Matrix.cons_val] at k0 k1 k2 k3
  change a = a' at k0; change b = b' at k1; change c = c' at k2; change d = d' at k3
  rw [k0, k1, k2, k3]

variable {T : Finset (Q4 n)}

lemma isList (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) : IsList (XX P) (pt P) (T.image st4) := by
  classical
  refine ⟨rfl, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨S, _, rfl⟩ := Finset.subset_image_iff.mp ht.1
    have hS : S.card = 4 := by have := ht.2.1; rwa [card_image_of_injective _ (pt_inj P h)] at this
    obtain ⟨e, he, hSe⟩ := enum hS
    have e4 : S = {e 0, e 1, e 2, e 3} := by rw [hSe]; ext x; simp [Fin.exists_fin_succ, eq_comm]
    rw [e4, ← im4, facet_iff P h hn (he (by decide)) (he (by decide)) (he (by decide)),
      ← hT.2.1 _ _ _ _ (he (by decide)) (he (by decide)) (he (by decide))] at ht
    exact ⟨S, by rw [e4]; exact mem_image_of_mem st4 ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp hs
    obtain ⟨o1, o2, o3⟩ := hT.1 _ hq
    have := (facet_iff P h hn o1 o2 o3).mpr ((hT.2.1 _ _ _ _ o1 o2 o3).mp hq)
    rwa [im4] at this

lemma all_corners (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) (hX : Config (XX P)) (h5 : 5 ≤ (XX P).card) :
    (surf (XX P) hX h5).verts = XX P := by
  refine subset_antisymm verts_subset fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, hi⟩ := hT.2.2 i
  exact Surface.mem_verts.mpr ⟨_, mem_facets.mpr (((isList P h hn hT).2 _).mpr ⟨_, mem_image_of_mem _ hq, rfl⟩),
    mem_image_of_mem _ hi⟩

/-! ### the map -/
variable (M : Fin n → Fin 4 → ℤ) (z : Fin 4 → ℤ)

open Classical in
/-- the vertex map that sends the corner `i` to `M i` -/
noncomputable def CC : V5 → V4 := fun x => if h : ∃ i, pt P i = x then r4 (M h.choose) else 0

lemma CC_pt (h : okConf P) (i : Fin n) : CC P M (pt P i) = r4 (M i) := by
  have hh : ∃ j, pt P j = pt P i := ⟨i, rfl⟩
  unfold CC; rw [dite_eq_left hh, pt_inj P h hh.choose_spec]

/-- any four images are independent, and `z` is on no span of three images -/
def okMap : Prop := ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  d4 (M a) (M b) (M c) (M d) ≠ 0 ∧ d4 z (M b) (M c) (M d) ≠ 0 ∧ d4 (M a) z (M c) (M d) ≠ 0 ∧
  d4 (M a) (M b) z (M d) ≠ 0 ∧ d4 (M a) (M b) (M c) z ≠ 0
instance : Decidable (okMap M z) := by unfold okMap; infer_instance

lemma general (h : okConf P) (hM : okMap M z) : General (XX P) (CC P M) (r4 z) := by
  intro a b c d ht
  have hm : ∀ x ∈ ({a, b, c, d} : Finset V5), ∃ i, pt P i = x := fun x hx => by
    obtain ⟨i, _, e⟩ := mem_image.mp (ht.1 hx); exact ⟨i, e⟩
  obtain ⟨i, rfl⟩ := hm a (by simp)
  obtain ⟨j, rfl⟩ := hm b (by simp)
  obtain ⟨k, rfl⟩ := hm c (by simp)
  obtain ⟨l, rfl⟩ := hm d (by simp)
  have h4 := ht.2.1
  rw [im4, card_image_of_injective _ (pt_inj P h)] at h4
  have key : ∀ x y w : Fin n, ({i, j, k, l} : Finset (Fin n)) ≠ {x, y, w} := fun x y w e => by
    rw [e] at h4; have := card_le_three (a := x) (b := y) (c := w); omega
  obtain ⟨m0, m1, m2, m3, m4⟩ := hM i j k l
    (by rintro rfl; exact key i k l (by ext w; simp only [mem_insert, mem_singleton]; tauto))
    (by rintro rfl; exact key i j l (by ext w; simp only [mem_insert, mem_singleton]; tauto))
    (by rintro rfl; exact key i j k (by ext w; simp only [mem_insert, mem_singleton]; tauto))
    (by rintro rfl; exact key i j l (by ext w; simp only [mem_insert, mem_singleton]; tauto))
    (by rintro rfl; exact key i j k (by ext w; simp only [mem_insert, mem_singleton]; tauto))
    (by rintro rfl; exact key i j k (by ext w; simp only [mem_insert, mem_singleton]; tauto))
  simp only [CC_pt P M h]
  constructor <;> rw [d4_cast] <;> exact_mod_cast (by assumption)

/-- sum of all corner vectors -/
def tot : Fin 5 → ℤ := fun k => ∑ i, P i k

/-- the value of one facet, written with whole numbers -/
def val (q : Q4 n) : ℤ :=
  let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
  let m := d4 (M a) (M b) (M c) (M d)
  (d5 (P a) (P b) (P c) (P d) (tot P)).sign *
    if 0 < d4 z (M b) (M c) (M d) * m ∧ 0 < d4 (M a) z (M c) (M d) * m ∧ 0 < d4 (M a) (M b) z (M d) * m ∧
      0 < d4 (M a) (M b) (M c) z * m then m.sign else 0

lemma sign_cast (x : ℤ) : (SignType.sign (x : ℝ) : ℤ) = x.sign := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg (by exact_mod_cast h), Int.sign_eq_neg_one_of_neg h]; rfl
  · subst h; simp
  · rw [sign_pos (by exact_mod_cast h), Int.sign_eq_one_of_pos h]; rfl

lemma tot_cast (h : okConf P) : ∑ x ∈ XX P, x = r5 (tot P) := by
  unfold XX
  rw [sum_image fun i _ j _ e => pt_inj P h e]
  funext k; simp [pt, r5, tot]

lemma div_mul_pos {x y : ℤ} (hy : y ≠ 0) : 0 < (x : ℝ) / y ↔ 0 < x * y := by
  have hy' : (0 : ℝ) < (y : ℝ) * y := mul_self_pos.mpr (by exact_mod_cast hy)
  have : (x : ℝ) / y * (y * y) = x * y := by field_simp
  rw [← mul_pos_iff_of_pos_right hy', this]; exact_mod_cast Iff.rfl

/-- **The degree is the sum of the values.** -/
theorem degree_val (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) (hM : okMap M z) (hX : Config (XX P)) (h5 : 5 ≤ (XX P).card) :
    shapeDegree (XX P) hX h5 (CC P M) (r4 z) = ∑ q ∈ T, val P M z q := by
  classical
  have inj := pt_inj P h
  have hF : (surf (XX P) hX h5).facets = T.image fun q => (st4 q).image (pt P) := by
    ext t
    rw [mem_facets, (isList P h hn hT).2, mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; obtain ⟨q, hq, rfl⟩ := mem_image.mp hs; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, mem_image_of_mem _ hq, rfl⟩
  unfold shapeDegree Surface.degree
  rw [hF, sum_image fun q hq q' hq' e => st4_inj (hT.1 q hq) (hT.1 q' hq') (image_injective inj e)]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨o1, o2, o3⟩ := hT.1 _ hq
  change a < b at o1; change b < c at o2; change c < d at o3
  have iv : Injective ![pt P a, pt P b, pt P c, pt P d] := by
    have : ![pt P a, pt P b, pt P c, pt P d] = pt P ∘ ![a, b, c, d] := by funext i; fin_cases i <;> rfl
    rw [this]
    refine inj.comp (StrictMono.injective (Fin.strictMono_iff_lt_succ.mpr fun i => ?_))
    fin_cases i; exacts [o1, o2, o3]
  have e1 : (st4 (a, b, c, d)).image (pt P) = Surface.cs ![pt P a, pt P b, pt P c, pt P d] := (im4 P a b c d).symm
  rw [e1, Surface.Qset_eq iv]
  obtain ⟨m0, m1, m2, m3, m4⟩ := hM a b c d o1.ne (o1.trans o2).ne (o1.trans (o2.trans o3)).ne o2.ne (o2.trans o3).ne o3.ne
  have m0' : D (r4 (M a)) (r4 (M b)) (r4 (M c)) (r4 (M d)) ≠ 0 := by rw [d4_cast]; exact_mod_cast m0
  change (orient (XX P) hX h5).sgn (pt P a) (pt P b) (pt P c) (pt P d) *
    cov (CC P M (pt P a)) (CC P M (pt P b)) (CC P M (pt P c)) (CC P M (pt P d)) (r4 z) = _
  rw [orient_val, tot_cast P h]
  unfold pt
  rw [d5_cast, sign_cast]
  simp only [← pt.eq_1, CC_pt P M h]
  unfold cov val
  congr 1
  refine if_congr ?_ ?_ rfl
  · rw [covers_iff m0']; simp only [d4_cast, div_mul_pos m0]
  · rw [d4_cast, sign_cast]

/-- the number of edges whose degree has the property `p`, for the list `T` -/
def cnt (T : Finset (Q4 n)) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  (((univ : Finset (Fin n)).powersetCard 2).filter fun e => (∃ s ∈ T.image st4, e ⊆ s) ∧
    p ((T.image st4).filter fun s => e ⊆ s).card).card

lemma cnt_eq (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) (p : ℕ → Prop) [DecidablePred p] :
    ((shapeEdges (XX P)).filter fun e => p (edgeDeg (XX P) e)).card = cnt T p := by
  refine count_list (pt_inj P h) (isList P h hn hT) (fun s hs => ?_) p
  obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp hs
  obtain ⟨o1, o2, o3⟩ := hT.1 _ hq
  exact card4 o1 o2 o3

lemma missing_eq (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) : cnt T (fun _ => True) + missing (XX P) = n.choose 2 := by
  have := edges_add_missing (XX P)
  rw [card_XX P h] at this
  rw [← cnt_eq P h hn hT, ← this]; simp

/-- **All hypotheses of Theorem 1 together, with the numbers.** -/
theorem all_facts (h : okConf P) (hn : 5 ≤ n) (hT : okList P T) (hM : okMap M z) {m e3 e4 od : ℕ} {g : ℤ}
    (c0 : cnt T (fun _ => True) + m = n.choose 2) (c3 : cnt T (fun k => k = 3) = e3) (c4 : cnt T (fun k => k = 4) = e4)
    (co : cnt T (fun k => Odd k) = od) (cd : ∑ q ∈ T, val P M z q = g) :
    ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧ General X C z ∧
      X.card = n ∧ missing X = m ∧ E3 X = e3 ∧ E4 X = e4 ∧ oddEdges X = od ∧ shapeDegree X hX h5 C z = g := by
  have h5 : 5 ≤ (XX P).card := by rw [card_XX P h]; exact hn
  refine ⟨XX P, config P h hn, h5, CC P M, r4 z, all_corners P h hn hT _ _, general P M z h hM, card_XX P h, ?_, ?_, ?_, ?_, ?_⟩
  · have := missing_eq P h hn hT; omega
  · rw [← c3, ← cnt_eq P h hn hT]; rfl
  · rw [← c4, ← cnt_eq P h hn hT]; rfl
  · rw [← co, ← cnt_eq P h hn hT]; rfl
  · rw [degree_val P M z h hn hT hM, cd]

end
end Shapes.Check
