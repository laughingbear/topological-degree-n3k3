import BelowSixth.Main3
import BelowSixth.CoverP
import BelowSixth.CoverR
import BelowSixth.PatAll
import BelowSixth.FinalStep

/-!
# P707: the local bound is a theorem, and with it the claim
-/
open Finset TwoPolygons Auto
set_option maxRecDepth 4000

namespace Shapes.P707

/-- **(H1), (H2'), section 10 of P707: the bound for every real part of the ball** -/
theorem localBound : LocalBound := by
  intro X C p q U hX h20 hall gn hp hq hpq hU hne hc hcl hb
  have h8 : 8 ≤ X.card := by omega
  have cb := card_ball hX h8 hp hq hpq hall
  obtain ⟨S, hS⟩ := hne
  have hk : edgeDeg X p q ≠ 3 := by have := card_pos.mpr ⟨S, hU hS⟩; omega
  have cx : Cx X C p q U TPs.flat TRs.flat :=
    { hX := hX, h20 := h20, hall := hall, gn := gn, hp := hp, hq := hq, hpq := hpq, hU := hU, cl := fun S hS a ha => hcl S hS a ha, hb := hb
      tr := ball_tree hX h8 hall hp hq hpq hk
      pc := pat_cert
      sp := fun s hs => (TPs_ok s hs).1
      sr := fun s hs => (TRs_ok s hs).1
      cp := fun L ok ty nr f0 f1 f2 f3 l0 => chk_ok (en := true) (cvP _ _ l0 (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega)) ok ty nr f0 f1 f2 f3
      cr := fun L ok ty nr f0 f1 f2 f3 => chk_ok (en := false) (cvR _ _ (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega) (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega)) ok ty nr f0 f1 f2 f3 }
  have st := real_star cx ⟨S, hS⟩ hc
  have key := table_sound (target := 101) T0_len V1_ok (GP := TPs.flat.map Shp.g) (GR := TRs.flat.map Shp.g)
    (fun g hg => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg; exact (TPs_ok s hs).2)
    (fun g hg => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg; exact (TRs_ok s hs).2) st
  have e : Tw X C p q U U = partWt X C p q U + 200 * (openEnds X p q U : ℤ) := by
    unfold Tw partWt openEnds
    rw [sum_add_distrib]; push_cast; rw [mul_sum]; rfl
  rw [e] at key
  push_cast at key; linarith

/-- **P707 for shapes with all edges present, no assumption left.** -/
theorem allEdgesBound : AllEdgesBound := step2 localBound

end Shapes.P707
#print axioms Shapes.P707.localBound
#print axioms Shapes.P707.allEdgesBound
