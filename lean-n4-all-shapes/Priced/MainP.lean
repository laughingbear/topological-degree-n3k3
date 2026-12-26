import Priced.PieceP
import BelowSixth.Main2

/-!
# P881, (H), translation part 4: the induction over the tree of a real star
A tetrahedron is GOOD if its fan triangles are clean and its damage is 0.  A good tetrahedron has a label of the program and reports the pieces
of patterns it completes.  Every other tetrahedron is FREE: any label, no reports, and it costs at least one unit or the weight `OM` of an unclean triangle.
`Cx` collects what is used: the real star, the damages, the finite checks.  `real_bound`: `c0 ≤ weights + damages`, in whole numbers.
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 4000

namespace Shapes.P707.Priced
open Auto (sub sub_iff)

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {V : Finset (Finset V5)}
variable {w : IW} {N K : ℕ} {D : PData} {T : ℕ → Row} {MN Z : List ℕ} {dm : Finset V5 → ℕ} {SP SR : List Shp}

/-- a list of shapes covers a label; the weight of the form is `wNP + e` -/
def Hit (w : IW) (e : ℤ) (SL : List Shp) (L : NL) (b : ℕ) : Prop :=
  ∃ sh ∈ SL, sh.v = vw L ∧ wNP w L + e = (sh.g.wp : ℤ) - sh.g.wm ∧ ∃ i ∈ sh.g.insts, i.1 = b ∧ i.2.map Prod.fst = cbs L

/-- a border face -/
def brF (L : NL) (f : ℕ) : Prop := (vw L).f f = 1 ∨ (vw L).f f = 2

/-- a tetrahedron that is clean and has no damage -/
def Good (X : Finset V5) (C : V5 → V4) (p q : V5) (dm : Finset V5 → ℕ) (S : Finset V5) : Prop := CleanAt X C p q S ∧ dm S = 0

open Classical in
noncomputable def gd (X : Finset V5) (C : V5 → V4) (p q : V5) (dm : Finset V5 → ℕ) (V : Finset (Finset V5)) : Finset (Finset V5) := V.filter (Good X C p q dm)

lemma mem_gd {S : Finset V5} : S ∈ gd X C p q dm V ↔ S ∈ V ∧ Good X C p q dm S := by classical exact mem_filter
lemma gd_sub : gd X C p q dm V ⊆ V := by classical exact filter_subset _ _

/-- weights and damages of a part, in whole numbers -/
noncomputable def Tw (w : IW) (N : ℕ) (X : Finset V5) (C : V5 → V4) (p q : V5) (dm : Finset V5 → ℕ) (V : Finset (Finset V5)) : ℤ :=
  ∑ S ∈ V, (nWtI w X C p q S + N * (dm S : ℤ))

/-- the values of the faces of a free tetrahedron: a border face at least `bvf`, a glued face at least what the table says -/
structure FV (w : IW) (N K : ℕ) (MN : List ℕ) (L : NL) (x : ℕ → ℤ) (e : ℤ) : Prop where
  b : ∀ f < 4, brF L f → bvf w L f ≤ x f
  g : ∀ f < 4, 3 ≤ (vw L).f f → ((nth 0 MN (cbf L f) : ℕ) : ℤ) ≤ x f + K
  e0 : 0 ≤ e
  ex : (N : ℤ) ≤ e ∨ ∃ f < 4, brF L f ∧ x f = w.OM

/-- everything fixed during the induction -/
structure Cx (X : Finset V5) (C : V5 → V4) (p0 q0 : V5) (dm : Finset V5 → ℕ) (w : IW) (N K : ℕ) (D : PData) (T : ℕ → Row) (MN Z : List ℕ) (SP SR : List Shp) : Prop where
  hX : Config X
  h8 : 8 ≤ X.card
  hall : AllEdges X
  gn : Gen4 X C
  hp : p0 ∈ X
  hq : q0 ∈ X
  hpq : p0 ≠ q0
  tr : Tree (ball X p0 q0)
  /-- no listed pattern on a connected part of good tetrahedra -/
  no : ∀ k < D.np, ∀ (ω : ℝ) (φ : ℕ → V5), ω * ω = 1 → (Occ ω X C p0 q0 φ (D.PO k) ∨ Occ ω X C q0 p0 φ (D.PO k)) → Conn (part φ (D.PO k)) →
    part φ (D.PO k) ⊆ gd X C p0 q0 dm (ball X p0 q0) → (part φ (D.PO k)).Nonempty → False
  /-- a good tetrahedron has no excluded label -/
  ty : ∀ (p q a b c d : V5) (ω : ℝ) (tp tq : V5 → V5 → Prop) (L : NL), Role X C p0 q0 p q tp tq → ω * ω = 1 → Fm ω X p q a b c d → Rel X C p q tp tq a b c d L →
    okL L = true → {a, b, c, d} ∈ ball X p0 q0 → Good X C p0 q0 dm {a, b, c, d} → tyOK L = true
  dk : D.Ok
  mn : ∀ b s k, Claim T b s k → ((nth 0 MN b : ℕ) : ℤ) ≤ k
  sp : ∀ s ∈ SP, shpOk D.PO D.RT D.ER s = true ∧ ∀ i ∈ s.g.insts, OkP T (s.g.form i)
  sr : ∀ s ∈ SR, shpOk D.PO D.RT D.ER s = true ∧ ∀ i ∈ s.g.insts, OkR T w.c0.toNat (s.g.form i)
  cp : ∀ L, okL L = true → tyOK L = true → Nrm L → L.f0 = 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → (L.l0 = 1 ∨ L.l0 = 2) →
    Hit w (K - K * ((glu (vw L)).length : ℤ)) SP L (bas L)
  cr : ∀ L, okL L = true → tyOK L = true → Nrm L → L.f0 ≠ 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → (glu (vw L)).length = 1 →
    Hit w (- (K * ((glu (vw L)).length : ℤ))) SR L 0
  /-- free tetrahedron with entry -/
  fp : ∀ L x e, OkW L → (∀ f < 4, (vw L).f f ≤ 4) → L.f0 = 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → (L.l0 = 1 ∨ L.l0 = 2) → FV w N K MN L x e → Claim T (bas L) 0 (x 1 + x 2 + x 3 + e + K)
  /-- free tetrahedron as root -/
  fr : ∀ L x e, OkW L → (∀ f < 4, (vw L).f f ≤ 4) → L.f0 ≠ 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → (glu (vw L)).length = 1 → FV w N K MN L x e → w.c0 ≤ x 0 + x 1 + x 2 + x 3 + e
  /-- a single tetrahedron (degree 4) -/
  f1 : ∀ L, OkW L → (∀ f < 4, brF L f) → w.c0 ≤ bvf w L 0 + bvf w L 1 + bvf w L 2 + bvf w L 3

/-- the claim of the induction for a branch -/
def BrC (X : Finset V5) (C : V5 → V4) (p0 q0 : V5) (dm : Finset V5 → ℕ) (w : IW) (N K : ℕ) (D : PData) (T : ℕ → Row) (n : ℕ) : Prop :=
  ∀ (V : Finset (Finset V5)) (a b c d u p q : V5) (ω : ℝ) (tp tq : V5 → V5 → Prop), V.card < n → ω * ω = 1 → Fm ω X p q a b c d → Role X C p0 q0 p q tp tq → tp a b →
    Br (ball X p0 q0) V {a, b, c, d} → u ≠ d → insert u {a, b, c} ∈ ball X p0 q0 → insert u {a, b, c} ∉ V →
    (∀ N ∈ ball X p0 q0, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ≠ insert u {a, b, c} → N ∈ V) →
    ∃ L s, Rel X C p q tp tq a b c d L ∧ L.f0 = 0 ∧ Claim T (bas L) s (Tw w N X C p0 q0 dm V + K) ∧ EvS D X C p q s (a, b, c) (gd X C p0 q0 dm V)

lemma _root_.Shapes.P707.Role.nWtI (hR : Role X C p0 q0 p q tp tq) (S : Finset V5) : nWtI w X C p q S = nWtI w X C p0 q0 S := by
  rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold Priced.nWtI; exact sum_congr rfl fun a _ => add_comm _ _

section
variable (cx : Cx X C p0 q0 dm w N K D T MN Z SP SR)
include cx

/-- **the branch behind one glued face** -/
lemma face_br (ih : BrC X C p0 q0 dm w N K D T V.card) (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L)
    (br : Br (ball X p0 q0) V {a, b, c, d}) (hin : ∀ N ∈ ball X p0 q0, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ∈ V ∨ L.f0 = 0 ∧ ({a, b, c} : Finset V5) ⊆ N)
    {f : ℕ} (hf : f ∈ glu (vw L)) :
    ∃ s k B, Claim T (cbf L f) s (k + K) ∧ EvS D X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) s (fco a b c d f ((vw L).f f)) (gd X C p0 q0 dm B) ∧ B ⊆ V ∧
      {a, b, c, d} ∉ B ∧ k = Tw w N X C p0 q0 dm B ∧
      ∃ v, v ≠ fw a b c d f ∧ insert v (ft a b c d f) ∈ V ∧ B = beh V {a, b, c, d} (insert v (ft a b c d f)) := by
  obtain ⟨hf4, hk⟩ := glu_mem.mp hf
  have h8 := cx.h8
  obtain ⟨_, _, hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  obtain ⟨_, u, u1, u2, u3, ω', tp', tq', w1, w2, w3, w4, w5⟩ := childP cx.hX h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R hf4 hk
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  have bu := u2; rw [hR.ball] at bu
  obtain ⟨n1, n2⟩ := nb_adj h.card hf4 u1 (b4 _ bu)
  have hNV : insert u (ft a b c d f) ∈ V := by
    refine (hin _ bu n1 n2).resolve_right fun ⟨e0, e1⟩ => ?_
    have hf0 : f ≠ 0 := fun e => by subst e; change 3 ≤ L.f0 at hk; omega
    have m1 : fw a b c d f ∈ insert u (ft a b c d f) := e1 (by
      have : ft a b c d 0 = {a, b, c} := rfl
      rw [← this, ← ft_erase h.card (by omega)]
      exact mem_erase.mpr ⟨fun e => hf0 (fw_inj h.card hf4 (by omega) e), fw_mem hf4⟩)
    rcases mem_insert.mp m1 with e | e
    · exact u1 e.symm
    · rw [← ft_erase h.card hf4] at e; exact (mem_erase.mp e).1 rfl
  obtain ⟨x0, x1, x2, hx⟩ : ∃ x0 x1 x2, fco a b c d f ((vw L).f f) = (x0, x1, x2) := ⟨_, _, _, rfl⟩
  rw [hx] at u3 w2 w4 w5 ⊢
  dsimp only at u3 w2 w4 w5
  have eN : ({x0, x1, x2, u} : Finset V5) = insert u (ft a b c d f) := by rw [← u3]; exact (set_last _ _ _ _).symm
  have br' := beh_br cx.tr subset_rfl br hNV n1 n2
  have eS : insert (fw a b c d f) ({x0, x1, x2} : Finset V5) = {a, b, c, d} := by rw [u3, ft_ins h.card hf4]
  have sb : beh V {a, b, c, d} (insert u (ft a b c d f)) ⊆ V.erase {a, b, c, d} := comp_sub
  obtain ⟨L', s, r1, r2, r3, r4⟩ := ih (beh V {a, b, c, d} (insert u (ft a b c d f))) x0 x1 x2 u (fw a b c d f) _ _ ω' tp' tq' (beh_lt cx.tr br) w1 w2 w3 w4
    (by rw [eN]; exact br') u1.symm (by rw [eS]; exact br.sub br.mem) (by rw [eS]; exact fun m => (mem_erase.mp (sb m)).1 rfl) (by
      rw [eN, eS]
      intro N' a1 a2 a3 a4
      exact comp_closed br'.mem (mem_erase.mpr ⟨a4, br.exit _ hNV n1 _ a1 a3⟩) a3)
  exact ⟨s, _, _, w5 L' r1 r2 ▸ r3, r4, sb.trans (erase_subset _ _), fun m => (mem_erase.mp (sb m)).1 rfl, rfl, u, u1, hNV, rfl⟩

/-- the same neighbour does not lie across two faces -/
lemma two_faces (h : Fm ω X p q a b c d) {f g : ℕ} (f4 : f < 4) (g4 : g < 4) (hne : f ≠ g) {v v' : V5} (v1 : v ≠ fw a b c d f) (hv : insert v (ft a b c d f) ∈ ball X p0 q0)
    (e : insert v (ft a b c d f) = insert v' (ft a b c d g)) : False := by
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  have m1 := (nb_adj h.card f4 v1 (b4 _ hv)).1
  have : ({a, b, c, d} : Finset V5) ⊆ insert v (ft a b c d f) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := fw_all hx
    by_cases hif : i = f
    · rw [e]; refine mem_insert_of_mem ?_
      rw [← ft_erase h.card g4]; exact mem_erase.mpr ⟨fun k => hne (hif ▸ fw_inj h.card hi g4 k), hx⟩
    · refine mem_insert_of_mem ?_
      rw [← ft_erase h.card f4]; exact mem_erase.mpr ⟨fun k => hif (fw_inj h.card hi f4 k), hx⟩
  exact m1 (eq_of_subset_of_card_le this (by rw [h.card, b4 _ hv])).symm

/-- **one tetrahedron with everything behind its glued faces** -/
theorem node_all (ih : BrC X C p0 q0 dm w N K D T V.card) (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L)
    (br : Br (ball X p0 q0) V {a, b, c, d}) (n1 : L.f1 ≠ 0) (n2 : L.f2 ≠ 0) (n3 : L.f3 ≠ 0)
    (hin : ∀ N ∈ ball X p0 q0, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ∈ V ∨ L.f0 = 0 ∧ ({a, b, c} : Finset V5) ⊆ N)
    (h0 : L.f0 = 0 → ∃ v, v ≠ d ∧ insert v {a, b, c} ∈ ball X p0 q0 ∧ insert v {a, b, c} ∉ V) :
    ∃ (s : ℕ → ℕ) (k : ℕ → ℤ) (B : ℕ → Finset (Finset V5)),
      (Good X C p0 q0 dm {a, b, c, d} → Bch D X C p q a b c d L (gd X C p0 q0 dm V) s fun f => gd X C p0 q0 dm (B f)) ∧
      (∀ f ∈ glu (vw L), Claim T (cbf L f) (s f) (k f + K)) ∧
      Tw w N X C p0 q0 dm V = nWtI w X C p q {a, b, c, d} + N * (dm {a, b, c, d} : ℤ) + ((glu (vw L)).map k).sum := by
  classical
  have h8 := cx.h8
  obtain ⟨_, _, hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  have H := fun f hf => face_br cx ih h hR R br hin (f := f) hf
  choose! s k B g1 g2 g3 g4 g5 v v1 v2 v3 using H
  have dis : ∀ f ∈ glu (vw L), ∀ g ∈ glu (vw L), f ≠ g → Disjoint (B f) (B g) := by
    intro f hf g hg hne
    have f4 := (glu_mem.mp hf).1; have g4' := (glu_mem.mp hg).1
    obtain ⟨m1, m2⟩ := nb_adj h.card f4 (v1 f hf) (b4 _ (br.sub (v2 f hf)))
    obtain ⟨l1, l2⟩ := nb_adj h.card g4' (v1 g hg) (b4 _ (br.sub (v2 g hg)))
    rw [v3 f hf, v3 g hg]
    exact beh_disj cx.tr subset_rfl br (v2 f hf) m1 m2 (v2 g hg) l1 l2 fun e => two_faces cx h f4 g4' hne (v1 f hf) (br.sub (v2 f hf)) e
  refine ⟨s, k, B, fun hG => ⟨mem_gd.mpr ⟨br.mem, hG⟩, fun S hS => b4 S (br.sub (gd_sub hS)), fun f hf => ⟨fun S hS => ?_, fun m => g4 f hf (gd_sub m)⟩,
    fun f hf g hg hne => disjoint_of_subset_left gd_sub (disjoint_of_subset_right gd_sub (dis f hf g hg hne)), g2⟩, g1, ?_⟩
  · obtain ⟨m1, m2⟩ := mem_gd.mp hS; exact mem_gd.mpr ⟨g3 f hf m1, m2⟩
  -- the part is the tetrahedron and its branches
  have cov : V = insert {a, b, c, d} ((glu (vw L)).toFinset.biUnion B) := by
    ext A
    simp only [mem_insert, mem_biUnion, List.mem_toFinset]
    constructor
    · intro hA
      rcases beh_cover br A hA with e | ⟨N, m1, m2, m3, m4⟩
      · exact Or.inl e
      right
      have hN := br.sub m1
      obtain ⟨f, hf, u, u1, rfl⟩ := nb_face h.card (b4 _ hN) m3
      have hb := fun k => nb_brd cx.hX h8 cx.hall h hpq R hf k u1 (by rw [hR.ball]; exact hN)
      have hg : f ∈ glu (vw L) := by
        refine glu_mem.mpr ⟨hf, ?_⟩
        by_contra hk
        have : (vw L).f f = 0 := by
          by_contra k0; exact hb (by omega)
        interval_cases f
        · obtain ⟨w, w1, w2, w3⟩ := h0 this
          have := nb_one cx.hX h8 cx.hall h hpq (f := 0) (by omega) u1 (v := w) w1 (by rw [hR.ball]; exact hN) (by rw [hR.ball]; exact w2)
          rw [this] at m1; exact w3 m1
        · exact n1 this
        · exact n2 this
        · exact n3 this
      have eu : v f = u := nb_one cx.hX h8 cx.hall h hpq hf (v1 f hg) u1 (by rw [hR.ball]; exact br.sub (v2 f hg)) (by rw [hR.ball]; exact hN)
      exact ⟨f, hg, by rw [v3 f hg, eu]; exact m4⟩
    · rintro (rfl | ⟨f, hf, hA⟩)
      · exact br.mem
      · exact g3 f hf hA
  rw [← List.sum_toFinset _ (glu_nodup _), hR.nWtI]
  conv_lhs => rw [cov]
  unfold Tw
  rw [sum_insert (by simp only [mem_biUnion, List.mem_toFinset, not_exists, not_and]; exact fun f hf => g4 f hf),
    sum_biUnion (fun f hf g hg hne => dis f (by simpa using hf) g (by simpa using hg) hne)]
  congr 1
  exact sum_congr rfl fun f hf => (g5 f (by simpa using hf)).symm

omit cx in
lemma _root_.Shapes.P707.Rel.le4 (R : Rel X C p q tp tq a b c d L) : ∀ f < 4, (vw L).f f ≤ 4 := fun f hf => by
  interval_cases f
  exacts [R.g0.le4, R.g1.le4, R.g2.le4, R.g3.le4]

/-- values of the faces of a free tetrahedron -/
lemma free_val (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L) (hS : {a, b, c, d} ∈ ball X p0 q0)
    (n1 : L.f1 ≠ 0) (n2 : L.f2 ≠ 0) (n3 : L.f3 ≠ 0)
    (h0 : L.f0 = 0 → ∃ v, v ≠ d ∧ insert v {a, b, c} ∈ ball X p0 q0) (hG : ¬ Good X C p0 q0 dm {a, b, c, d}) {s : ℕ → ℕ} {k : ℕ → ℤ}
    (hk : ∀ f ∈ glu (vw L), Claim T (cbf L f) (s f) (k f + K)) :
    ∃ x e, FV w N K MN L x e ∧ (L.f0 = 0 → x 0 = 0) ∧
      nWtI w X C p q {a, b, c, d} + N * (dm {a, b, c, d} : ℤ) + ((glu (vw L)).map k).sum = x 0 + x 1 + x 2 + x 3 + e := by
  classical
  obtain ⟨v, v1, v2, v3, _, v5⟩ := node_valP w cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R (fun e => by
    obtain ⟨u, u1, u2⟩ := h0 e; exact ⟨u, u1, by rw [hR.ball]; exact u2⟩) n1 n2 n3
  have le4 : ∀ f < 4, (vw L).f f ≤ 4 := fun f hf => by
    interval_cases f
    exacts [R.g0.le4, R.g1.le4, R.g2.le4, R.g3.le4]
  refine ⟨fun f => v f + if f ∈ glu (vw L) then k f else 0, N * (dm {a, b, c, d} : ℤ), ⟨fun f hf hb => ?_, fun f hf hg => ?_, by positivity, ?_⟩, fun e => ?_, ?_⟩
  · have : f ∉ glu (vw L) := fun m => by have := (glu_mem.mp m).2; rcases hb with e | e <;> omega
    simp only [this, if_false, add_zero]; exact v3 f hf hb
  · have m : f ∈ glu (vw L) := glu_mem.mpr ⟨hf, hg⟩
    have := le4 f hf
    simp only [m, if_true]; rw [v2 f hf (by omega), zero_add]; exact cx.mn _ _ _ (hk f m)
  · by_cases hd : dm {a, b, c, d} = 0
    · right
      have nc : ¬ CleanAt X C p q {a, b, c, d} := fun hc => hG ⟨by
        have := hR
        rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact fun a ha => ⟨(hc a ha).2, (hc a ha).1⟩, hd⟩
      obtain ⟨f, hf, hb, e⟩ := v5 nc
      have : f ∉ glu (vw L) := fun m => by have := (glu_mem.mp m).2; rcases hb with e | e <;> omega
      exact ⟨f, hf, hb, by simp only [this, if_false, add_zero]; exact e⟩
    · left
      have : 1 ≤ dm {a, b, c, d} := Nat.one_le_iff_ne_zero.mpr hd
      exact_mod_cast Nat.le_mul_of_pos_right N this
  · have : (0:ℕ) ∉ glu (vw L) := fun m => by have := (glu_mem.mp m).2; change 3 ≤ L.f0 at this; omega
    simp only [this, if_false, add_zero]; exact v2 0 (by omega) (Or.inl e)
  · rw [v1]
    have : ((glu (vw L)).map k).sum = ∑ f ∈ range 4, if f ∈ glu (vw L) then k f else 0 := by
      rw [← List.sum_toFinset _ (glu_nodup _), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext f; simp only [List.mem_toFinset, mem_filter, mem_range]; exact ⟨fun m => ⟨(glu_mem.mp m).1, m⟩, And.right⟩
    rw [this]; simp only [sum_range_succ, sum_range_zero]; ring

omit cx in
/-- the glued faces of a form found in the list -/
lemma form_faces {sh : Shp} (hs : shpOk D.PO D.RT D.ER sh = true) (hv : sh.v = vw L) {i : ℕ × List (ℕ × ℕ)} (hi : i.2.map Prod.fst = cbs L) {s : ℕ → ℕ} {k : ℕ → ℤ}
    (hd : ∀ f ∈ glu (vw L), Claim T (cbf L f) (s f) (k f + K)) :
    FClaim T (sh.g.form i).faces (Sx s 0 (glu (vw L))) (((glu (vw L)).map k).sum + K * ((glu (vw L)).length : ℤ)) := by
  simp only [shpOk, Bool.and_eq_true] at hs
  have := eqL_iff hs.2
  have e : ((glu (vw L)).map fun f => k f + (K : ℤ)).sum = ((glu (vw L)).map k).sum + K * ((glu (vw L)).length : ℤ) := by
    induction glu (vw L) with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  rw [← e]
  show FClaim T (List.zipWith (fun k x => (k, x.1)) sh.g.pos i.2) _ _
  rw [this, hv, glu_pos.1, List.range_eq_range']
  exact fill_list hd hi 0

/-- in a part of the star no forbidden combination holds at a good tetrahedron -/
lemma good_no (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true)
    (hV : V ⊆ ball X p0 q0) (hG : Good X C p0 q0 dm {a, b, c, d}) {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)}
    (bc : Bch D X C p q a b c d L (gd X C p0 q0 dm V) s B) {sh : Shp} (hs : shpOk D.PO D.RT D.ER sh = true) (hv : sh.v = vw L) :
    ∀ n ∈ sh.g.forb, sub n (Sx s 0 (glu (vw L))) = false := by
  obtain ⟨hp', hq', hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  refine (forb_occ cx.dk cx.hX cx.gn hpq cx.h8 cx.hall hp' hq' (gd_sub.trans (by rw [hR.ball]; exact hV)) hw h R ok (hR.clean hG.1) bc hs hv).resolve_right ?_
  rintro ⟨k, kn, ω0, φ0, k1, o, c1, c2, c3⟩
  refine cx.no k kn ω0 φ0 k1 ?_ c1 (c2.trans fun S hS => ?_) c3
  · rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact o
    · exact o.symm
  · obtain ⟨m1, m2⟩ := mem_gd.mp hS; exact mem_gd.mpr ⟨hV m1, m2⟩

/-- **the induction over all branches** -/
theorem branches : ∀ n, BrC X C p0 q0 dm w N K D T n := by
  intro n
  induction n with
  | zero => intro V a b c d u p q ω tp tq hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro V a b c d u p q ω tp tq hn hw h hR ht br hu hNU hNV hex
    have ih' : BrC X C p0 q0 dm w N K D T V.card := fun V' a b c d u p q ω tp tq hn' => ih V' a b c d u p q ω tp tq (by omega)
    obtain ⟨hp', hq', hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
    have hSU := br.sub br.mem
    obtain ⟨L, R, ow, f0, f1, f2, f3, l0, cok⟩ := rel_exists_entryP cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR hw h ht
    obtain ⟨s, k, B, bc, der, tw⟩ := node_all cx ih' h hR R br f1 f2 f3 (fun N a1 a2 a3 => by
      by_cases e : N = insert u {a, b, c}
      · exact Or.inr ⟨f0, by rw [e]; exact subset_insert _ _⟩
      · exact Or.inl (hex N a1 a2 a3 e)) fun _ => ⟨u, hu, hNU, hNV⟩
    by_cases hG : Good X C p0 q0 dm {a, b, c, d}
    · have cl := hR.clean hG.1
      have ok := cok cl
      have bc := bc hG
      have ty := cx.ty p q a b c d ω tp tq L hR hw h R ok hSU hG
      obtain ⟨sh, h1, h2, h3, i, h4, h5, h6⟩ := cx.cp L ok ty R.nrm f0 f1 f2 f3 l0
      obtain ⟨hs, hP⟩ := cx.sp sh h1
      have nf := good_no cx hw h hR R ok br.sub hG bc hs h2
      have D := node_sound (hP i h4) (form_faces hs h2 h6 der) nf
      change Claim T i.1 (evs sh.g.own sh.g.cond _) ((sh.g.wp : ℤ) - sh.g.wm + _) at D
      refine ⟨L, _, R, f0, ?_, evs_ev cx.dk cx.hX cx.gn hpq hw h R ok cl bc hs h2⟩
      have nw : nWtI w X C p q {a, b, c, d} = wNP w L := by
        obtain ⟨_, _, _, _, v4, _⟩ := node_valP w cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R (fun _ => ⟨u, hu, by rw [hR.ball]; exact hNU⟩) f1 f2 f3
        exact v4 cl
      rw [← h5, tw, nw, hG.2]
      rw [← h3] at D
      refine (congrArg (Claim T i.1 _) ?_).mp D
      push_cast; ring
    · obtain ⟨x, e, fv, x0, eq⟩ := free_val cx h hR R hSU f1 f2 f3 (fun _ => ⟨u, hu, hNU⟩) hG der
      refine ⟨L, 0, R, f0, ?_, fun e he => by simp at he⟩
      rw [tw, eq, x0 f0, zero_add]
      exact cx.fp L x e ow R.le4 f0 f1 f2 f3 l0 fv

omit cx in
/-- **a tree has a leaf**: a tetrahedron with at most one neighbour -/
theorem ex_leaf {B : Finset (Finset V5)} (tr : Tree B) (hne : B.Nonempty) :
    ∃ S ∈ B, ∀ N ∈ B, ∀ N' ∈ B, N ≠ S → N' ≠ S → (S ∩ N).card = 3 → (S ∩ N').card = 3 → N = N' := by
  have key : ∀ (n : ℕ) (V : Finset (Finset V5)) (S N : Finset V5), V.card < n → Br B V S →
      (∀ N' ∈ B, N' ≠ S → (S ∩ N').card = 3 → N' ≠ N → N' ∈ V) →
      ∃ S ∈ B, ∀ N ∈ B, ∀ N' ∈ B, N ≠ S → N' ≠ S → (S ∩ N).card = 3 → (S ∩ N').card = 3 → N = N' := by
    intro n
    induction n with
    | zero => intro V S N h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro V S N hn br hex
      by_cases hl : ∃ M ∈ V, M ≠ S ∧ (S ∩ M).card = 3
      · obtain ⟨M, m1, m2, m3⟩ := hl
        have br' := beh_br tr subset_rfl br m1 m2 m3
        refine ih (beh V S M) M S (by have := beh_lt tr (N := M) br; omega) br' fun N' a1 a2 a3 a4 => ?_
        exact comp_closed br'.mem (mem_erase.mpr ⟨a4, br.exit _ m1 m2 _ a1 a3⟩) a3
      · push Not at hl
        refine ⟨S, br.sub br.mem, fun M hM M' hM' h1 h2 h3 h4 => ?_⟩
        have e1 : M = N := by by_contra e; exact hl M (hex M hM h1 h3 e) h1 h3
        have e2 : M' = N := by by_contra e; exact hl M' (hex M' hM' h2 h4 e) h2 h4
        rw [e1, e2]
  obtain ⟨S, hS⟩ := hne
  exact key _ B S S (Nat.lt_succ_self _) ⟨subset_rfl, tr.conn, hS, fun _ _ _ A' hA' _ => hA'⟩ fun N' hN' _ _ _ => hN'

/-- **The bound for a real star, in whole numbers.** -/
theorem real_bound (c0 : 0 ≤ w.c0) (hne : (ball X p0 q0).Nonempty) : w.c0 ≤ Tw w N X C p0 q0 dm (ball X p0 q0) := by
  classical
  obtain ⟨S, hS, lf⟩ := ex_leaf cx.tr hne
  obtain ⟨ω, a, b, c, d, hw, rfl, h⟩ := exists_frame cx.hX cx.h8 cx.hall cx.hpq hS
  have hR : Role X C p0 q0 p0 q0 (TP X C p0 q0) (TQ X p0 q0) := Or.inl ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨L, R, ow, f0, f1, f2, f3, cok⟩ := rel_existsP cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR hw h
  have br : Br (ball X p0 q0) (ball X p0 q0) {a, b, c, d} := ⟨subset_rfl, cx.tr.conn, hS, fun _ _ _ A' hA' _ => hA'⟩
  obtain ⟨s, k, B, bc, der, tw⟩ := node_all cx (branches cx _) h hR R br f1 f2 f3 (fun N a1 _ _ => Or.inl a1) fun e => absurd e f0
  -- at most one glued face
  have le1 : (glu (vw L)).length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup (glu_nodup _), card_le_one]
    intro f hf g hg
    by_contra hne
    rw [List.mem_toFinset] at hf hg
    have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
    obtain ⟨f4, f5⟩ := glu_mem.mp hf; obtain ⟨g4, g5⟩ := glu_mem.mp hg
    obtain ⟨_, u, u1, u2, _⟩ := childP cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R f4 f5
    obtain ⟨_, v, v1, v2, _⟩ := childP cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R g4 g5
    obtain ⟨m1, m2⟩ := nb_adj h.card f4 u1 (b4 _ u2)
    obtain ⟨l1, l2⟩ := nb_adj h.card g4 v1 (b4 _ v2)
    exact two_faces cx h f4 g4 hne u1 u2 (lf _ u2 _ v2 m1 l1 m2 l2)
  obtain ⟨v, v1, v2, v3, v4, _⟩ := node_valP w cx.hX cx.h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R (fun e => absurd e f0) f1 f2 f3
  rcases Nat.lt_or_ge (glu (vw L)).length 1 with h1 | h1
  · -- a single tetrahedron
    have g0 : glu (vw L) = [] := List.length_eq_zero_iff.mp (by omega)
    have hb : ∀ f < 4, brF L f := by
      intro f hf
      have : f ∉ glu (vw L) := by rw [g0]; simp
      have n0 : (vw L).f f ≠ 0 := by interval_cases f; exacts [f0, f1, f2, f3]
      have n3 : ¬ 3 ≤ (vw L).f f := fun k => this (glu_mem.mpr ⟨hf, k⟩)
      unfold brF; omega
    have := cx.f1 L ow hb
    have i0 := v3 0 (by omega) (hb 0 (by omega)); have i1 := v3 1 (by omega) (hb 1 (by omega))
    have i2 := v3 2 (by omega) (hb 2 (by omega)); have i3 := v3 3 (by omega) (hb 3 (by omega))
    rw [tw, v1, g0]
    have : (0:ℤ) ≤ N * (dm {a, b, c, d} : ℤ) := by positivity
    simp only [List.map_nil, List.sum_nil]; linarith
  · have g1 : (glu (vw L)).length = 1 := le_antisymm le1 h1
    by_cases hG : Good X C p0 q0 dm {a, b, c, d}
    · have ok := cok hG.1
      have ty := cx.ty _ _ a b c d ω _ _ L hR hw h R ok hS hG
      obtain ⟨sh, h1, h2, h3, i, h4, _, h6⟩ := cx.cr L ok ty R.nrm f0 f1 f2 f3 g1
      obtain ⟨hs, hP⟩ := cx.sr sh h1
      have nf := good_no cx hw h hR R ok subset_rfl hG (bc hG) hs h2
      have D := root_sound (hP i h4) (form_faces hs h2 h6 der) nf
      change ((w.c0.toNat : ℕ) : ℤ) ≤ (sh.g.wp : ℤ) - sh.g.wm + _ at D
      rw [Int.toNat_of_nonneg c0, ← h3] at D
      rw [tw, v4 hG.1, hG.2]; push_cast; linarith
    · obtain ⟨x, e, fv, _, eq⟩ := free_val cx h hR R hS f1 f2 f3 (fun e => absurd e f0) hG der
      rw [tw, eq]
      exact cx.fr L x e ow R.le4 f0 f1 f2 f3 g1 fv

end
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.real_bound
