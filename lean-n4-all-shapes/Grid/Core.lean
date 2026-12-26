import Grid.Move
import Grid.Seventeen

/-!
# 17 points with eight equal windows and common heights: impossible
-/
open Finset
open TwoPolygons hiding sg
open Shapes.P707 (Sgn sgn_true sgn_false)
set_option maxRecDepth 100000
namespace Shapes.Grid

lemma ph_map {l : List ℕ} (g : ℕ → ℕ) {i : ℕ} (h : i < l.length) : ph (l.map g) i = g (ph l i) := by
  rw [ph_get (by simpa using h), ph_get h, List.getElem_map]

lemma mem17_lt : ∀ t ∈ mem17, ∀ i ∈ t, i < 17 := by decide +kernel
lemma win17_ok : ∀ u ∈ win17, u.Nodup ∧ u.length = 7 ∧ ∀ i ∈ u, i < 17 := by decide +kernel
lemma rules_len : ∀ R ∈ rulesL, R.ms.length = 2 ∨ R.ms.length = 3 := by decide +kernel

lemma nodup_map_ph {ρ : List ℕ} (nd : ρ.Nodup) {l : List ℕ} (h : l.Nodup) (hl : ∀ x ∈ l, x < ρ.length) : (l.map (ph ρ)).Nodup :=
  (List.nodup_map_iff_inj_on h).mpr fun x hx y hy e => ph_inj nd (hl x hx) (hl y hy) e

theorem core17 {Q : ℕ → V4} {N : ℕ} {ρ : List ℕ} (nd : ρ.Nodup) (l17 : ρ.length = 17) (hN : ∀ x ∈ ρ, x < N) (G4 : Gen4 Q N)
    (hH : ∀ m1 ∈ mem17, ∀ m2 ∈ mem17, ∀ m3 ∈ mem17, ∃ h, Heights Q [m1.map (ph ρ), m2.map (ph ρ), m3.map (ph ρ)] h ∧ Gen5 Q h N)
    (hW : ∀ u ∈ win17, ∀ v ∈ win17, ∀ i < 7, ∀ j < 7, ∀ k < 7, ∀ l < 7,
      (0 < D (Q (ph ρ (ph u i))) (Q (ph ρ (ph u j))) (Q (ph ρ (ph u k))) (Q (ph ρ (ph u l))) →
        0 < D (Q (ph ρ (ph v i))) (Q (ph ρ (ph v j))) (Q (ph ρ (ph v k))) (Q (ph ρ (ph v l))))) : False := by
  have lt : ∀ i < 17, ph ρ i < N := fun i hi => hN _ (ph_mem (l17 ▸ hi))
  have G4' : Gen4 (fun i => Q (ph ρ i)) 17 := fun a b c d h1 h2 => G4 _ _ _ _
    (nodup_map_ph nd h1 fun x hx => l17 ▸ h2 x hx) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (show x ∈ [a, b, c, d].map (ph ρ) from hx)
      exact lt y (h2 y hy)
  have H4 := chi4 G4'
  refine Big.sound C17_ok H4 (fun u hu v hv q hq z hs => ?_) fun R hR φ hφ z hr => ?_
  · obtain ⟨q1, q2, q3⟩ := okL_spec hq
    have ne : ∀ u ∈ win17, d4 (fun i => Q (ph ρ i)) (q.map (ph u)) ≠ 0 := fun u hu => by
      obtain ⟨u1, u2, u3⟩ := win17_ok u hu
      refine H4.ne _ (nodup_map_ph u1 q1 fun x hx => u2 ▸ q3 x hx) (by simpa using q2) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact u3 _ (ph_mem (u2 ▸ q3 y hy))
    have nv := ne v hv
    obtain ⟨i, j, k, l, rfl⟩ : ∃ a b c d, q = [a, b, c, d] := by
      rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at q2
      exact ⟨a, b, c, d, rfl⟩
    have a1 := q3 i (by simp)
    have a2 := q3 j (by simp)
    have a3 := q3 k (by simp)
    have a4 := q3 l (by simp)
    cases z with
    | true => exact sgn_true.mpr (hW u hu v hv i a1 j a2 k a3 l a4 (sgn_true.mp hs))
    | false =>
      refine sgn_false.mpr (lt_of_le_of_ne (not_lt.mp fun h => ?_) nv)
      exact absurd (sgn_false.mp hs) (not_lt.mpr (hW v hv u hu i a1 j a2 k a3 l a4 h).le)
  · simp only [rulOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq, List.any_eq_true] at hφ
    obtain ⟨p1, p2, p3, p4, _⟩ := hφ
    have p2 := Nat.eq_of_beq_eq_true p2
    have fin : ∀ m1 ∈ mem17, ∀ m2 ∈ mem17, ∀ m3 ∈ mem17, (∀ t ∈ R.ms, ∃ m ∈ [m1, m2, m3], ∀ x, x ∈ t.map (ph φ) ↔ x ∈ m) → False := by
      intro m1 h1 m2 h2 m3 h3 hm
      obtain ⟨h, hh, G5⟩ := hH m1 h1 m2 h2 m3 h3
      have sm : ∀ t ∈ [m1, m2, m3], t ∈ mem17 := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have H' : Heights (fun i => Q (ph ρ i)) [m1, m2, m3] (fun i => h (ph ρ i)) := fun t ht => by
        obtain ⟨y, y1, y2⟩ := hh (t.map (ph ρ)) (List.mem_map_of_mem (f := List.map (ph ρ)) ht)
        refine ⟨y, fun p hp => y1 _ (List.mem_map_of_mem hp), fun t' ht' p hp hn => y2 _ (List.mem_map_of_mem (f := List.map (ph ρ)) ht') _ (List.mem_map_of_mem hp) fun hh => ?_⟩
        obtain ⟨q, hq, e⟩ := List.mem_map.mp hh
        exact hn (ph_inj nd (l17 ▸ mem17_lt t (sm t ht) q hq) (l17 ▸ mem17_lt t' (sm t' ht') p hp) e ▸ hq)
      have G5' : Gen5 (fun i => Q (ph ρ i)) (fun i => h (ph ρ i)) 17 := fun a b c d e h1 h2 => G5 _ _ _ _ _
        (nodup_map_ph nd h1 fun x hx => l17 ▸ h2 x hx) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (show x ∈ [a, b, c, d, e].map (ph ρ) from hx)
          exact lt y (h2 y hy)
      exact rules_true hR H' G4' G5' p1 p2 p3 hm z hr
    have ex : ∀ t ∈ R.ms, ∃ m ∈ mem17, ∀ x, x ∈ t.map (ph φ) ↔ x ∈ m := fun t ht => by
      obtain ⟨m, hm, e⟩ := p4 t ht
      exact ⟨m, hm, sameL_spec e⟩
    rcases rules_len R hR with h | h
    · obtain ⟨t1, t2, e⟩ := List.length_eq_two.mp h
      rw [e] at ex fin
      obtain ⟨m1, a1, b1⟩ := ex t1 (by simp)
      obtain ⟨m2, a2, b2⟩ := ex t2 (by simp)
      refine fin m1 a1 m2 a2 m2 a2 fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      exacts [⟨m1, by simp, b1⟩, ⟨m2, by simp, b2⟩]
    · obtain ⟨t1, t2, t3, e⟩ := List.length_eq_three.mp h
      rw [e] at ex fin
      obtain ⟨m1, a1, b1⟩ := ex t1 (by simp)
      obtain ⟨m2, a2, b2⟩ := ex t2 (by simp)
      obtain ⟨m3, a3, b3⟩ := ex t3 (by simp)
      refine fin m1 a1 m2 a2 m3 a3 fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      exacts [⟨m1, by simp, b1⟩, ⟨m2, by simp, b2⟩, ⟨m3, by simp, b3⟩]

end Shapes.Grid
#print axioms Shapes.Grid.core17
