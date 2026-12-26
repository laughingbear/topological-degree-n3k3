import BelowSixth.Match4

/-!
# P707, section 6: a whole pattern in a part without bad part is impossible
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q P Q : V5} {ω : ℝ} {φ : ℕ → V5} {o : Obj} {r : Rep} {U : Finset (Finset V5)}

lemma nd_ex {α : Type} (d : α) {l : List α} {x : α} (h : x ∈ l) : ∃ i < l.length, nd d l i = x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, e⟩ := ih h; exact ⟨i + 1, by simpa using hi, e⟩

theorem whole_aux (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) (hw : ω * ω = 1)
    (hU : U ⊆ ball X p q) (hb : ∀ A ⊆ U, ¬ BadPart X C p q A) (cl : ClP X C p q ω o r φ U) (wh : whole o r = true) (po : patOk o = true) {k : Cert}
    (hc : certOk (mkCtx o) k [] [] = true) : False := by
  classical
  simp only [patOk, Bool.and_eq_true] at po
  obtain ⟨⟨ok, hn⟩, hs⟩ := po
  have hn : o.n = o.tets.length + 3 := Nat.eq_of_beq_eq_true hn
  have hs : o.sides = [] := List.length_eq_zero_iff.mp (Nat.eq_of_beq_eq_true hs)
  simp only [whole, Bool.and_eq_true, List.all_eq_true, List.mem_range, isIn_iff, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at wh
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := wh
  have w1 : r.cmp.length = o.tets.length := Nat.eq_of_beq_eq_true w1
  -- the tetrahedra of the pattern
  let A : Finset (Finset V5) := o.tets.toFinset.image fun t => im φ t
  have mA : ∀ S, S ∈ A ↔ S ∈ r.cmp.map (imt φ o) := by
    have nc : r.cmp.Nodup := List.Nodup.of_map _ cl.nd
    have pm : (List.range o.tets.length).Perm r.cmp :=
      (List.subperm_of_subset List.nodup_range fun t ht => w2 t (List.mem_range.mp ht)).perm_of_length_le (by simp [w1])
    intro S
    simp only [A, mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨i, hi, e⟩ := nd_ex [] hT
      exact ⟨i, w2 i hi, by unfold imt T1; rw [e]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨T1 o i, nd_mem _ (List.mem_range.mp (pm.mem_iff.mpr hi)), rfl⟩
  have AU : A ⊆ U := fun S hS => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((mA S).mp hS); exact (cl.tet t ht).1
  have cA : A.card = o.tets.length := by
    have : A = (r.cmp.map (imt φ o)).toFinset := by ext S; rw [mA, List.mem_toFinset]
    rw [this, List.toFinset_card_of_nodup cl.nd, List.length_map, w1]
  simp only [okObj, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, isIn_iff, Nat.blt_eq] at ok
  have ok0 : okObj o = true := by
    simp only [okObj, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, isIn_iff, Nat.blt_eq]; exact ok
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, _⟩, k4⟩, _⟩, k6⟩, k7⟩, _⟩ := ok
  have neA : A.Nonempty := card_pos.mp (by rw [cA]; exact k7)
  obtain ⟨S0, hS0⟩ := neA
  have cb := card_ball hX h8 hp hq hpq hall
  have hk : edgeDeg X p q ≠ 3 := by
    have := card_pos.mpr ⟨S0, hU (AU hS0)⟩; omega
  have b4 : ∀ S ∈ ball X p q, S.card = 4 ∧ S ⊆ X ∧ p ∉ S ∧ q ∉ S := fun S hS => ball4 hX h8 hall hp hq hpq hk hS
  have tetA : ∀ T ∈ o.tets, im φ T ∈ A := fun T hT => mem_image.mpr ⟨T, List.mem_toFinset.mpr hT, rfl⟩
  -- counting corners: all names are different corners
  have inj : Set.InjOn φ ((range o.n : Finset ℕ) : Set ℕ) := by
    refine card_image_iff.mp (le_antisymm card_image_le ?_)
    have g := corners_grow (ball_conn hX h8 hall hp hq hpq hk) (fun S hS => (b4 S hS).1) _ A (AU.trans hU) ⟨S0, hS0⟩ rfl
    rw [(ball_corners hX h8 hall hp hq hpq hk).1, card_ring hX h8 hall hp hq hpq hk, card_sdiff_of_subset (AU.trans hU), cA] at g
    have le := card_le_card (AU.trans hU)
    have sub : A.biUnion id ⊆ (range o.n).image φ := by
      intro x hx
      obtain ⟨S, hS, hx⟩ := mem_biUnion.mp hx
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
      exact mem_image_of_mem _ (mem_range.mpr ((inc_spec (k1 T (List.mem_toFinset.mp hT)).1).2 i hi))
    have := card_le_card sub
    rw [card_range]; omega
  have inj' : ∀ i < o.n, ∀ j < o.n, φ i = φ j → i = j := fun i hi j hj e => inj (by simpa using hi) (by simpa using hj) e
  have memX : ∀ i < o.n, φ i ∈ X ∧ φ i ≠ p ∧ φ i ≠ q := by
    intro i hi
    obtain ⟨T, hT, h⟩ := k6 i hi
    obtain ⟨_, c2, c3, c4⟩ := b4 _ (hU (AU (tetA T hT)))
    have m : φ i ∈ im φ T := mem_im.mpr ⟨i, h, rfl⟩
    exact ⟨c2 m, fun e => c3 (e ▸ m), fun e => c4 (e ▸ m)⟩
  have tris : ∀ t ∈ o.tris, TriC X C p q φ t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := nd_ex (true, [], none) ht
    exact cl.tri i (w3 i hi)
  have ring : ∀ e ∈ o.ring, IsFacet X {p, q, φ e.1, φ e.2} := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := nd_ex (0, 0) he
    rcases w5 i hi with h | ⟨⟨t, ht, h1, h2⟩, t', ht', h1', h2'⟩
    · exact cl.rng i h
    · by_contra hF
      have hlt := k4 _ he
      have m1 := memX _ (lt_trans hlt.1 hlt.2)
      have m2 := memX _ hlt.2
      have ne : φ (nd (0, 0) o.ring i).1 ≠ φ (nd (0, 0) o.ring i).2 := fun e => by
        have := inj' _ (lt_trans hlt.1 hlt.2) _ hlt.2 e
        omega
      have f1 := (mem_fan.mp ((tris t ht).1 h1.1)).1
      have f2 := (mem_fan.mp ((tris t' ht').2.1 h1'.1)).1
      refine no_shared_side hX h8 hp hq hpq hall (e := {φ (nd (0, 0) o.ring i).1, φ (nd (0, 0) o.ring i).2}) (card_pair ne) ?_ ?_ ?_ (fun h => hF (mem_tets.mp h))
        ⟨_, f1, insert_subset_insert _ ?_⟩ ⟨_, f2, insert_subset_insert _ ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨m1.2.1.symm, m2.2.1.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨m1.2.2.symm, m2.2.2.symm⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [m1.1, m2.1]
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [mem_im.mpr ⟨_, h1.2, rfl⟩, mem_im.mpr ⟨_, h2, rfl⟩]
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [mem_im.mpr ⟨_, h1'.2, rfl⟩, mem_im.mpr ⟨_, h2', rfl⟩]
  have O : Occ ω X C p q φ o := by
    refine ⟨memX, inj', fun T hT => hU (AU (tetA T hT)), fun T hT => ?_, fun t ht => ⟨(tris t ht).1, (tris t ht).2.1⟩, fun t ht => (tris t ht).2.2, fun t ht => ?_, ring,
      fun e he => by rw [hs] at he; simp at he⟩
    · obtain ⟨i, hi, rfl⟩ := nd_ex [] hT
      exact (cl.tet i (w2 i hi)).2
    · obtain ⟨i, hi, rfl⟩ := nd_ex (true, []) ht
      exact cl.srf i (w4 i hi)
  obtain ⟨e, he, _⟩ := occ_false hX ok0 O hp hq hpq hw (by omega) hall gn hc (cl.cn A mA) (hb A AU)
  simp at he

theorem badPart_swap' {A : Finset (Finset V5)} : BadPart X C p q A ↔ BadPart X C q p A := by
  have key : ∀ p q : V5, BadPart X C p q A → BadPart X C q p A := by
    rintro p q ⟨h1, h2, h3, h4, T, B, ⟨u1, u2, u3, u4⟩, h5⟩
    refine ⟨by rwa [ball_comm], h2, h3, h4, T, B, ⟨u1, by rwa [Finset.insert_comm], u3.symm, fun hB hq hp => ?_⟩, h5⟩
    obtain ⟨S, hS, a, ha, hs, hf⟩ := u4 hB hp hq
    exact ⟨S, hS, a, ha, by rwa [erase_right_comm], hf.symm⟩
  exact ⟨key p q, key q p⟩

/-- the same with the ends of the pattern given by the piece -/
theorem whole_false (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) (hw : ω * ω = 1)
    (hU : U ⊆ ball X p q) (hb : ∀ A ⊆ U, ¬ BadPart X C p q A) (hPQ : (P = p ∧ Q = q) ∨ (P = q ∧ Q = p)) (cl : ClP X C P Q ω o r φ U) (wh : whole o r = true) (po : patOk o = true)
    {k : Cert} (hc : certOk (mkCtx o) k [] [] = true) : False := by
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact whole_aux hX h8 hall gn hp hq hpq hw hU hb cl wh po hc
  · exact whole_aux hX h8 hall gn hq hp hpq.symm hw (by rwa [ball_comm]) (fun A hA h => hb A hA (badPart_swap'.mp h)) cl wh po hc

end Shapes.P707
#print axioms Shapes.P707.whole_false
