import BelowSixth.LabA3
import BelowSixth.Match4
import BelowSixth.Branch

/-!
# P707, section 5 and 6: the four faces of a tetrahedron and what hangs behind them, in one form for all faces
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL}

/-- face number `f` and the corner opposite -/
noncomputable def ft (a b c d : V5) (f : ℕ) : Finset V5 := match f with | 0 => {a, b, c} | 1 => {c, d, a} | 2 => {d, a, b} | _ => {b, c, d}
def fw (a b c d : V5) (f : ℕ) : V5 := match f with | 0 => d | 1 => b | 2 => c | _ => a
def cbf (L : NL) (f : ℕ) : ℕ := match f with | 0 => cb0 L | 1 => cb1 L | 2 => cb2 L | _ => cb3 L

lemma ft_erase (h : ({a, b, c, d} : Finset V5).card = 4) {f : ℕ} (hf : f < 4) : ({a, b, c, d} : Finset V5).erase (fw a b c d f) = ft a b c d f := by
  obtain ⟨e0, e1, e2, e3⟩ := er_d h
  interval_cases f
  exacts [e0, e1, e2, e3]
lemma fw_mem {f : ℕ} (hf : f < 4) : fw a b c d f ∈ ({a, b, c, d} : Finset V5) := by interval_cases f <;> simp [fw]
lemma fw_all {x : V5} (h : x ∈ ({a, b, c, d} : Finset V5)) : ∃ f < 4, x = fw a b c d f := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [⟨3, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨0, by omega, rfl⟩]
lemma fw_inj (h : ({a, b, c, d} : Finset V5).card = 4) {f g : ℕ} (hf : f < 4) (hg : g < 4) (e : fw a b c d f = fw a b c d g) : f = g := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := six_of_card h
  interval_cases f <;> interval_cases g <;> simp only [fw] at e <;> first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)
lemma ft_card (h : ({a, b, c, d} : Finset V5).card = 4) {f : ℕ} (hf : f < 4) : (ft a b c d f).card = 3 := by
  rw [← ft_erase h hf, card_erase_of_mem (fw_mem hf), h]
lemma ft_ins (h : ({a, b, c, d} : Finset V5).card = 4) {f : ℕ} (hf : f < 4) : insert (fw a b c d f) (ft a b c d f) = {a, b, c, d} := by
  rw [← ft_erase h hf, insert_erase (fw_mem hf)]

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X)

lemma not_in (h4 : (insert u τ : Finset V5).card = 4) (h3 : τ.card = 3) : u ∉ τ := fun hm => by rw [insert_eq_of_mem hm, h3] at h4; omega

/-- a neighbour across face `f`, as a set -/
lemma nb_adj (h4 : ({a, b, c, d} : Finset V5).card = 4) {f : ℕ} (hf : f < 4) {u : V5} (hu : u ≠ fw a b c d f) (hN : (insert u (ft a b c d f)).card = 4) :
    insert u (ft a b c d f) ≠ {a, b, c, d} ∧ (({a, b, c, d} : Finset V5) ∩ insert u (ft a b c d f)).card = 3 := by
  have h3 := ft_card h4 hf
  have hu' := not_in hN h3
  have ne : insert u (ft a b c d f) ≠ {a, b, c, d} := by
    intro e
    have : u ∈ ({a, b, c, d} : Finset V5) := e ▸ mem_insert_self _ _
    rw [← ft_erase h4 hf] at hu'
    exact hu' (mem_erase.mpr ⟨hu, this⟩)
  exact ⟨ne, (adj_of h3 h4 hN ((ft_ins h4 hf) ▸ subset_insert _ _) (subset_insert _ _) ne.symm).1⟩

/-- every neighbour lies across a face -/
lemma nb_face (h4 : ({a, b, c, d} : Finset V5).card = 4) {N : Finset V5} (hN : N.card = 4) (h3 : (({a, b, c, d} : Finset V5) ∩ N).card = 3) :
    ∃ f < 4, ∃ u, u ≠ fw a b c d f ∧ N = insert u (ft a b c d f) := by
  obtain ⟨w, w1, w2, w3⟩ := ex_cap h3 h4 inter_subset_left
  obtain ⟨f, hf, rfl⟩ := fw_all w2
  have e : ({a, b, c, d} : Finset V5) ∩ N = ft a b c d f := by rw [← ft_erase h4 hf]; conv_rhs => rw [← w3]
                                                               rw [erase_insert w1]
  obtain ⟨u, u1, u2, u3⟩ := ex_cap h3 hN inter_subset_right
  refine ⟨f, hf, u, fun eu => u1 (mem_inter.mpr ⟨eu ▸ w2, u2⟩), ?_⟩
  rw [← e, u3]

include hX h8 hall in
lemma nb_one (h : Fm ω X p q a b c d) (hpq : p ≠ q) {f : ℕ} (hf : f < 4) {u v : V5} (hu : u ≠ fw a b c d f) (hv : v ≠ fw a b c d f)
    (bu : insert u (ft a b c d f) ∈ ball X p q) (bv : insert v (ft a b c d f) ∈ ball X p q) : u = v := by
  have s := h.six hX hpq
  have h3 := ft_card h.card hf
  have cb := card_ball hX h8 s.hp s.hq hpq hall
  have hk : edgeDeg X p q ≠ 3 := by have := card_pos.mpr ⟨_, h.ball⟩; omega
  have b4 : ∀ S ∈ ball X p q, S.card = 4 := fun S hS => (ball4 hX h8 hall s.hp s.hq hpq hk hS).1
  have nu := not_in (b4 _ bu) h3
  have t := ball_two hX h8 hall s.hp s.hq hpq hk h3 h.ball bu bv ((ft_ins h.card hf) ▸ subset_insert _ _) (subset_insert _ _) (subset_insert _ _)
  rcases t with t | t | t
  · exact absurd t.symm (nb_adj h.card hf hu (b4 _ bu)).1
  · exact absurd t.symm (nb_adj h.card hf hv (b4 _ bv)).1
  · have : u ∈ insert v (ft a b c d f) := t ▸ mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right nu

include hX h8 hall in
/-- behind a fan triangle there is no neighbour -/
lemma nb_brd (h : Fm ω X p q a b c d) (hpq : p ≠ q) (R : Rel X C p q tp tq a b c d L) {f : ℕ} (hf : f < 4) (hb : (vw L).f f = 1 ∨ (vw L).f f = 2)
    {u : V5} (hu : u ≠ fw a b c d f) : insert u (ft a b c d f) ∉ ball X p q := by
  intro bu
  have s := h.six hX hpq
  have h3 := ft_card h.card hf
  have cb := card_ball hX h8 s.hp s.hq hpq hall
  have hk : edgeDeg X p q ≠ 3 := by have := card_pos.mpr ⟨_, h.ball⟩; omega
  have b4 := fun S hS => ball4 hX h8 hall s.hp s.hq hpq hk (S := S) hS
  have hsub : ft a b c d f ⊆ {a, b, c, d} := (ft_ins h.card hf) ▸ subset_insert _ _
  have np : p ∉ ft a b c d f := fun m => (b4 _ h.ball).2.2.1 (hsub m)
  have nq : q ∉ ft a b c d f := fun m => (b4 _ h.ball).2.2.2 (hsub m)
  have key : ∀ {e r : V5} {τ : Finset V5} {w : V5} {n s : ℕ} {f1 f2 : V5 → Prop}, FLab X C p q e r τ w n s f1 f2 → n = 1 ∨ n = 2 → insert r τ ∈ hole X e := by
    intro e r τ w n s f1 f2 F hn
    rcases F with ⟨k, _⟩ | ⟨_, _, k, _⟩ | ⟨_, _, k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
    · omega
    · exact (mem_fan.mp k).1
    · exact (mem_fan.mp k).1
    · omega
    · omega
  have F : FanTri X p q (ft a b c d f) := by
    interval_cases f
    · exact Or.inr ⟨np, key R.g0 hb⟩
    · exact Or.inr ⟨np, key R.g1 hb⟩
    · exact Or.inl ⟨nq, key R.g2 hb⟩
    · exact Or.inl ⟨nq, key R.g3 hb⟩
  exact (nb_adj h.card hf hu (b4 _ bu).1).1 (fan_one hX h8 hall s.hp s.hq hpq hk h3 F bu h.ball (subset_insert _ _) hsub)

variable (gn : Gen4 X C)

lemma f_le {n : ℕ} {s1 s2 g1 g2 : Bool} {t : Bool × Bool × Bool} (h : okF n s1 s2 g1 g2 t = true) : n ≤ 4 := by
  by_contra k; push Not at k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp [okF] at h

include hX h8 hall gn in
/-- **the neighbour behind a glued face**, its frame, its role and its entry state -/
theorem child (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L)
    (ok : okL L = true) {f : ℕ} (hf : f < 4) (hk : 3 ≤ (vw L).f f) :
    ((vw L).f f = 3 ∨ (vw L).f f = 4) ∧ ∃ u, u ≠ fw a b c d f ∧ insert u (ft a b c d f) ∈ ball X p q ∧
      ({(fco a b c d f ((vw L).f f)).1, (fco a b c d f ((vw L).f f)).2.1, (fco a b c d f ((vw L).f f)).2.2} : Finset V5) = ft a b c d f ∧
      ∃ (ω' : ℝ) (tp' tq' : V5 → V5 → Prop), ω' * ω' = 1 ∧ Fm ω' X (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1
        (fco a b c d f ((vw L).f f)).2.2 u ∧ Role X C p0 q0 (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) tp' tq' ∧
        tp' (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1 ∧
        ∀ L', Rel X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) tp' tq' (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1
          (fco a b c d f ((vw L).f f)).2.2 u L' → L'.f0 = 0 → bas L' = cbf L f := by
  simp only [okL, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_, k0⟩, k1⟩, k2⟩, k3⟩ := ok
  have hk4 : (vw L).f f = 3 ∨ (vw L).f f = 4 := by
    have : (vw L).f f ≤ 4 := by interval_cases f; exacts [f_le k0, f_le k1, f_le k2, f_le k3]
    omega
  refine ⟨hk4, ?_⟩
  rcases hk4 with e | e <;> rw [e] <;> interval_cases f
  · obtain ⟨_, u, u1, u2, _⟩ := flab3 R.g0 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child0_3 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab3 R.g1 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child1_3 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab3 R.g2 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child2_3 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab3 R.g3 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child3_3 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab4 R.g0 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child0_4 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab4 R.g1 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child1_4 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab4 R.g2 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child2_4 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩
  · obtain ⟨_, u, u1, u2, _⟩ := flab4 R.g3 e
    obtain ⟨⟨ω', w1, w2⟩, w3, w4, w5⟩ := child3_4 hX h8 hall gn hp hq hpq0 hR h R e u1 u2
    exact ⟨u, u1, u2, by ext z; simp only [fco, ft, mem_insert, mem_singleton]; tauto, ω', _, _, w1, w2, w3, w4, w5⟩

end
end Shapes.P707
#print axioms Shapes.P707.child
#print axioms Shapes.P707.nb_brd
