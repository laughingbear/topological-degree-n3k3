import BelowSixth.Typ0

/-!
# P707, section 6: a real tetrahedron of the ball is an occurrence of the object of its type
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop}

lemma im3 {P : ℕ → V5} {i j k : ℕ} : im P [i, j, k] = {P i, P j, P k} := by ext y; simp [mem_im, eq_comm]
lemma im4 {P : ℕ → V5} {i j k l : ℕ} : im P [i, j, k, l] = {P i, P j, P k, P l} := by ext y; simp [mem_im, eq_comm]

lemma mem_ps {S : Finset V5} {x : V5} (hx : x ∈ S) : x ∈ posSet C S ↔ Pos C (S.erase x) x := by
  classical
  unfold posSet; rw [mem_filter]; simp [hx]

lemma pull3 (u v x y w : V5) : ({u, v, x, y, w} : Finset V5) = insert x {u, v, y, w} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma pull4 (u v x y w : V5) : ({u, v, x, y, w} : Finset V5) = insert y {u, v, x, w} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma pull5 (u v x y w : V5) : ({u, v, x, y, w} : Finset V5) = insert w {u, v, x, y} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma pl3 (x y w v : V5) : ({x, y, w, v} : Finset V5) = insert w {x, y, v} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma pl4 (x y w v : V5) : ({x, y, w, v} : Finset V5) = insert v {x, y, w} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma cy3 (x y w : V5) : ({x, y, w} : Finset V5) = {w, x, y} := by ext t; simp only [mem_insert, mem_singleton]; tauto

/-- signs of the five faces, in the order of `kindL` -/
lemma kind_ok {isP : Bool} {φ : ℕ → V5} {i j k : ℕ} (h5 : ({p, q, φ i, φ j, φ k} : Finset V5).card = 5) {n0 n1 n2 : Bool}
    (hP : isP = true → Clean X C p {q, φ i, φ j, φ k}) (hQ : isP = false → Clean X C q {p, φ i, φ j, φ k})
    (h0 : Pos C {p, q, φ j, φ k} (φ i) ↔ n0 = false) (h1 : Pos C {p, q, φ i, φ k} (φ j) ↔ n1 = false) (h2 : Pos C {p, q, φ i, φ j} (φ k) ↔ n2 = false)
    (hm : b2n n0 + (b2n n1 + b2n n2) ≠ 1) :
    ∀ m < 5, Pos C (im (nam p q φ) (dropAt (0 :: 1 :: sh [i, j, k]) m)) (nam p q φ (nt (0 :: 1 :: sh [i, j, k]) m)) ↔ nb (kindL isP n0 n1 n2) m = true := by
  have nd : [p, q, φ i, φ j, φ k].Nodup := by
    have e5 : ({p, q, φ i, φ j, φ k} : Finset V5) = [p, q, φ i, φ j, φ k].toFinset := by simp
    rw [e5] at h5
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp h5
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at nd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10, _⟩ := nd
  set S : Finset V5 := {p, q, φ i, φ j, φ k} with hS
  have er : ∀ (x : V5) (T : Finset V5), x ∉ T → S = insert x T → S.erase x = T := fun x T hx e => by rw [e, erase_insert hx]
  have r0 : S.erase p = {q, φ i, φ j, φ k} := er _ _ (by simp [a1, a2, a3, a4]) rfl
  have r1 : S.erase q = {p, φ i, φ j, φ k} := er _ _ (by simp [Ne.symm a1, a5, a6, a7]) (by rw [hS, insert_comm])
  have r2 : S.erase (φ i) = {p, q, φ j, φ k} := er _ _ (by simp [Ne.symm a2, Ne.symm a5, a8, a9]) (pull3 _ _ _ _ _)
  have r3 : S.erase (φ j) = {p, q, φ i, φ k} := er _ _ (by simp [Ne.symm a3, Ne.symm a6, Ne.symm a8, a10]) (pull4 _ _ _ _ _)
  have r4 : S.erase (φ k) = {p, q, φ i, φ j} := er _ _ (by simp [Ne.symm a4, Ne.symm a7, Ne.symm a9, Ne.symm a10]) (pull5 _ _ _ _ _)
  have m2 : φ i ∈ posSet C S ↔ n0 = false := by rw [mem_ps (by simp [hS]), r2]; exact h0
  have m3 : φ j ∈ posSet C S ↔ n1 = false := by rw [mem_ps (by simp [hS]), r3]; exact h1
  have m4 : φ k ∈ posSet C S ↔ n2 = false := by rw [mem_ps (by simp [hS]), r4]; exact h2
  have ends : (Pos C {q, φ i, φ j, φ k} p ↔ nb (kindL isP n0 n1 n2) 0 = true) ∧ (Pos C {p, φ i, φ j, φ k} q ↔ nb (kindL isP n0 n1 n2) 1 = true) := by
    rw [← r0, ← r1, ← mem_ps (by simp [hS]), ← mem_ps (by simp [hS])]
    cases isP with
    | true => exact clean_signs (hP rfl) h5 m2 m3 m4 hm
    | false =>
      have e : S = {q, p, φ i, φ j, φ k} := by rw [hS, insert_comm]
      rw [e] at m2 m3 m4 h5 ⊢
      exact (clean_signs (hQ rfl) h5 m2 m3 m4 hm).symm
  have nt' : ∀ {n : Bool}, n = false ↔ (!n) = true := by intro n; cases n <;> simp
  intro m hm5
  interval_cases m
  · show Pos C (im (nam p q φ) [1, i + 2, j + 2, k + 2]) p ↔ _
    rw [im4]; exact ends.1
  · show Pos C (im (nam p q φ) [0, i + 2, j + 2, k + 2]) q ↔ _
    rw [im4]; exact ends.2
  · show Pos C (im (nam p q φ) [0, 1, j + 2, k + 2]) (φ i) ↔ (!n0) = true
    rw [im4, ← nt']; exact h0
  · show Pos C (im (nam p q φ) [0, 1, i + 2, k + 2]) (φ j) ↔ (!n1) = true
    rw [im4, ← nt']; exact h1
  · show Pos C (im (nam p q φ) [0, 1, i + 2, j + 2]) (φ k) ↔ (!n2) = true
    rw [im4, ← nt']; exact h2

lemma mem_cond1 {α : Type} {b : Bool} {x y : α} : x ∈ cond b [] [y] ↔ b = false ∧ x = y := by cases b <;> simp
lemma mem_cond2 {α : Type} {b : Bool} {x y : α} : x ∈ cond b [y] [] ↔ b = true ∧ x = y := by cases b <;> simp

/-- meaning of the type number of a side -/
lemma elab_code {x y z' : V5} {n : ℕ} (h : ELab X C p q tp tq x y z' n) : n ≤ 4 ∧ (is1 (tcd n) = false ↔ Pos C {p, q, x, y} z') ∧
    (z (tcd n) = true → IsFacet X {p, q, x, y}) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h2⟩
  · exact ⟨by norm_num, by simp [h2, is1, tcd] <;> rfl, fun _ => h1⟩
  · exact ⟨by norm_num, by simp [h2, is1, tcd] <;> rfl, fun h => by simp [z, tcd] at h⟩
  · exact ⟨by norm_num, by simp [h2, is1, tcd] <;> rfl, fun h => by simp [z, tcd] at h⟩
  · exact ⟨by norm_num, by simp [h2, is1, tcd] <;> rfl, fun h => by simp [z, tcd] at h⟩
  · exact ⟨by norm_num, by simp [h2, is1, tcd] <;> rfl, fun h => by simp [z, tcd] at h⟩

lemma neQ_code {l : ℕ} (h : l ≤ 4) (s : sq l = true) : neQ l = is1 (tcd l) := by interval_cases l <;> revert s <;> decide
lemma neP_code {l : ℕ} (h : l ≤ 4) (s : sp l = true) : neP l = is1 (tcd l) := by interval_cases l <;> revert s <;> decide

/-- a border face: fan triangle, and surface bit -/
lemma flab_border {e r : V5} {τ : Finset V5} {w : V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) (hn : z (tcf n) = false) :
    insert r τ ∈ fan X e r ∧ (n = 1 ∨ n = 2) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp [z, tcf] at hn
  · exact ⟨h, Or.inl rfl⟩
  · exact ⟨h, Or.inr rfl⟩
  · simp [z, tcf] at hn
  · simp [z, tcf] at hn
lemma flab_surf {e r : V5} {τ : Finset V5} {w : V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) (hn : Nat.beq (tcf n) 2 = true) :
    IsFacet X (insert e τ) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp [tcf] at hn
  · simp [tcf] at hn
  · exact h
  · simp [tcf] at hn
  · simp [tcf] at hn
/-- a face that is no fan triangle has a sign number; a fan triangle has the number 0 -/
lemma flab_word {e r : V5} {τ : Finset V5} {w : V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) :
    (z (tcf n) = true → SLab C p q τ s) ∧ (z (tcf n) = false → s = 0) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
  · exact ⟨fun _ => h, fun k => by simp [z, tcf] at k⟩
  · exact ⟨fun k => by simp [z, tcf] at k, fun _ => h⟩
  · exact ⟨fun k => by simp [z, tcf] at k, fun _ => h⟩
  · exact ⟨fun _ => h, fun k => by simp [z, tcf] at k⟩
  · exact ⟨fun _ => h, fun k => by simp [z, tcf] at k⟩

/-- a border condition gives its two parts -/
lemma okF_border {n : ℕ} {s1 s2 g1 g2 : Bool} {t : Bool × Bool × Bool} (h : okF n s1 s2 g1 g2 t = true) (hn : n = 1 ∨ n = 2) :
    s1 = true ∧ s2 = true ∧ b2n t.1 + (b2n t.2.1 + b2n t.2.2) ≠ 1 := by
  have : (s1 && s2 && !Nat.beq (nn3 t) 1) = true := by
    rcases hn with rfl | rfl <;> · simp only [okF, okB, Bool.and_eq_true] at h ⊢; exact h.1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨this.1.1, this.1.2, fun e => ?_⟩
  have e : nn3 t = 1 := e
  rw [e] at this; simp at this

set_option maxHeartbeats 2000000 in
theorem ty_occ (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q) (hw : ω * ω = 1) (hF : Fm ω X p q a b c d) {L : NL} (R : Rel X C p q tp tq a b c d L)
    (hL : okL L = true) (hc : CleanAt X C p q {a, b, c, d}) : Occ ω X C p q (phi a b c d) (tyObj (tkOf L)) := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX hF.ball hF.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne hF.card
  have F := phi_fr hX hpq hF
  obtain ⟨⟨u1, u1'⟩, ⟨u2, u2'⟩, ⟨u3, u3'⟩, ⟨u4, u4'⟩, ⟨u5, u5'⟩, ⟨u6, u6'⟩⟩ := side_signs (C := C) hX hpq hw hF
  have da : ({p, q, d, a} : Finset V5) = {p, q, a, d} := by rw [pair_comm d a]
  obtain ⟨l0, c0, r0⟩ := elab_code R.e0
  obtain ⟨l1, c1, r1⟩ := elab_code R.e1
  obtain ⟨l2, c2, r2⟩ := elab_code R.e2
  obtain ⟨l3, c3, r3⟩ := elab_code R.e3
  rw [da] at c3 r3
  simp only [okL, Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨_, k0⟩, k1⟩, k2⟩, k3⟩ := hL
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  have c5 : ∀ {x y v : V5}, x ∈ ({a, b, c, d} : Finset V5) → y ∈ ({a, b, c, d} : Finset V5) → v ∈ ({a, b, c, d} : Finset V5) → x ≠ y → x ≠ v → y ≠ v →
      ({p, q, x, y, v} : Finset V5).card = 5 := by
    intro x y v hx hy hv h1 h2 h3
    have pn : ∀ {t}, t ∈ ({a, b, c, d} : Finset V5) → p ≠ t := fun ht e => (ball_vals hX hF.ball hF.card).2.2.1 (e ▸ ht)
    have qn : ∀ {t}, t ∈ ({a, b, c, d} : Finset V5) → q ≠ t := fun ht e => (ball_vals hX hF.ball hF.card).2.2.2.1 (e ▸ ht)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h3
    · simp [h1, h2]
    · simp [qn hx, qn hy, qn hv]
    · simp [hpq, pn hx, pn hy, pn hv]
  have era : ({a, b, c, d} : Finset V5).erase a = {b, c, d} := erase_insert (by simp [n1, n2, n3])
  have erb : ({a, b, c, d} : Finset V5).erase b = {a, c, d} := by
    rw [show ({a, b, c, d} : Finset V5) = insert b {a, c, d} by rw [insert_comm]]; exact erase_insert (by simp [Ne.symm n1, n4, n5])
  have erc : ({a, b, c, d} : Finset V5).erase c = {a, b, d} := by
    rw [show ({a, b, c, d} : Finset V5) = insert c {a, b, d} from pl3 a b c d]; exact erase_insert (by simp [Ne.symm n2, Ne.symm n4, n6])
  have erd : ({a, b, c, d} : Finset V5).erase d = {a, b, c} := by
    rw [show ({a, b, c, d} : Finset V5) = insert d {a, b, c} from pl4 a b c d]; exact erase_insert (by simp [Ne.symm n3, Ne.symm n5, Ne.symm n6])
  have s1 : ({c, d, a} : Finset V5) = {a, c, d} := cy3 c d a
  have s2 : ({d, a, b} : Finset V5) = {a, b, d} := (cy3 a b d).symm
  have g0 := R.g0; have g1 := R.g1; have g2 := R.g2; have g3 := R.g3
  rw [s1] at g1; rw [s2] at g2
  have cl0 := (hc d (by simp)).2; rw [erd] at cl0
  have cl1 := (hc b (by simp)).2; rw [erb] at cl1
  have cl2 := (hc c (by simp)).1; rw [erc] at cl2
  have cl3 := (hc a (by simp)).1; rw [era] at cl3
  have acn : ∀ {A : Prop} {b : Bool}, (b = true ↔ A) → ((!b) = false ↔ A) := fun {A b} h => by rw [← h]; cases b <;> simp
  have hac := acn R.ac
  have hbd := acn R.bd
  have dn : ∀ {x y : V5}, x ∈ X → y ∈ X → p ≠ x → p ≠ y → q ≠ x → q ≠ y → x ≠ y → ω * D (C p) (C q) (C x) (C y) ≠ 0 := fun hx hy h1 h2 h3 h4 h5 =>
    mul_ne_zero (ne0 hw) (gn p hp q hq _ hx _ hy hpq h1 h2 h3 h4 h5)
  have Xa := sX (show a ∈ _ by simp); have Xb := sX (show b ∈ _ by simp); have Xc := sX (show c ∈ _ by simp); have Xd := sX (show d ∈ _ by simp)
  have flip : ∀ {A : Prop} {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ A) → (A ↔ r < 0) → (b = false ↔ 0 < r) := fun {A b r} h0 h1 h2 => by
    rw [← Bool.not_eq_true, h1, h2, not_lt]; exact ⟨fun h => lt_of_le_of_ne h (Ne.symm h0), le_of_lt⟩
  have flip' : ∀ {A : Prop} {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ A) → (A ↔ 0 < r) → (b = false ↔ r < 0) := fun {A b r} h0 h1 h2 => by
    rw [← Bool.not_eq_true, h1, h2, not_lt]; exact ⟨fun h => lt_of_le_of_ne h h0, le_of_lt⟩
  have dac := dn Xa Xc hpS.1 hpS.2.2.1 hqS.1 hqS.2.2.1 n2
  have dbd := dn Xb Xd hpS.2.1 hpS.2.2.2 hqS.2.1 hqS.2.2.2 n5
  have hac' : L.ac = false ↔ Pos C {p, q, a, c} d := (flip dac R.ac u5).trans u5'.symm
  have hbd' : L.bd = false ↔ Pos C {p, q, b, d} c := (flip' dbd R.bd u6).trans u6'.symm
  have ma : a ∈ ({a, b, c, d} : Finset V5) := by simp
  have mb : b ∈ ({a, b, c, d} : Finset V5) := by simp
  have mc : c ∈ ({a, b, c, d} : Finset V5) := by simp
  have md : d ∈ ({a, b, c, d} : Finset V5) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi : i < 4 := hi
    interval_cases i
    exacts [⟨Xa, Ne.symm hpS.1, Ne.symm hqS.1⟩, ⟨Xb, Ne.symm hpS.2.1, Ne.symm hqS.2.1⟩, ⟨Xc, Ne.symm hpS.2.2.1, Ne.symm hqS.2.2.1⟩, ⟨Xd, Ne.symm hpS.2.2.2, Ne.symm hqS.2.2.2⟩]
  · intro i hi j hj e
    have hi : i < 4 := hi
    have hj : j < 4 := hj
    have := F.inj (i + 2) (by omega) (j + 2) (by omega) e; omega
  · intro t ht
    rw [List.mem_singleton.mp ht, im4]; exact hF.ball
  · intro t ht x y v hm
    rw [List.mem_singleton.mp ht] at hm
    simp only [trip, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [hF.bcd, hF.acd, hF.abd, hF.abc]
  · intro t ht
    simp only [tyObj, List.mem_append, mem_cond1] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨fun h => by simp at h, fun _ => by rw [im3]; exact (flab_border g0 h).1⟩
    · exact ⟨fun h => by simp at h, fun _ => by rw [im3]; exact (flab_border g1 h).1⟩
    · exact ⟨fun _ => by rw [im3]; exact (flab_border g2 h).1, fun h => by simp at h⟩
    · exact ⟨fun _ => by rw [im3]; exact (flab_border g3 h).1, fun h => by simp at h⟩
  · intro t ht l hl
    simp only [tyObj, List.mem_append, mem_cond1] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [← Option.some.inj hl]
    · obtain ⟨b1, b2⟩ := flab_border g0 h
      obtain ⟨o1, o2, o3⟩ := okF_border k0 b2
      simp only [ng0, neQ_code l0 o1, neQ_code l1 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 1) (k := 2) (c5 ma mb mc n1 n2 n4) (fun h => by simp at h) (fun _ => cl0 b1)
        (c1.trans (u2.trans u2'.symm)).symm hac.symm c0.symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g1 h
      obtain ⟨o1, o2, o3⟩ := okF_border k1 b2
      simp only [ng1, neQ_code l2 o1, neQ_code l3 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 2) (k := 3) (c5 ma mc md n2 n3 n6) (fun h => by simp at h) (fun _ => cl1 b1)
        c2.symm (c3.trans (u4.trans u4'.symm)).symm hac'.symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g2 h
      obtain ⟨o1, o2, o3⟩ := okF_border k2 b2
      simp only [ng2, neP_code l3 o1, neP_code l0 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 1) (k := 3) (c5 ma mb md n1 n3 n5) (fun _ => cl2 b1) (fun h => by simp at h)
        hbd.symm c3.symm (c0.trans (u1.trans u1'.symm)).symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g3 h
      obtain ⟨o1, o2, o3⟩ := okF_border k3 b2
      simp only [ng3, neP_code l1 o1, neP_code l2 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 1) (j := 2) (k := 3) (c5 mb mc md n4 n5 n6) (fun _ => cl3 b1) (fun h => by simp at h)
        (c2.trans (u3.trans u3'.symm)).symm hbd'.symm c1.symm (by simp only [tkOf]; omega)
  · intro t ht
    simp only [tyObj, List.mem_append, mem_cond2] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [im3]
    exacts [flab_surf g0 h, flab_surf g1 h, flab_surf g2 h, flab_surf g3 h]
  · intro e he
    simp only [tyObj, List.mem_append, mem_cond2] at he
    rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [r0 h, r3 h, r1 h, r2 h]
  · have v4 : ∀ i j, vl ω C (nam p q (phi a b c d)) [0, 1, i + 2, j + 2] = - (ω * D (C p) (C q) (C (phi a b c d i)) (C (phi a b c d j))) := fun _ _ => rfl
    have dab := dn Xa Xb hpS.1 hpS.2.1 hqS.1 hqS.2.1 n1
    have dbc := dn Xb Xc hpS.2.1 hpS.2.2.1 hqS.2.1 hqS.2.2.1 n4
    have dcd := dn Xc Xd hpS.2.2.1 hpS.2.2.2 hqS.2.2.1 hqS.2.2.2 n6
    have dad := dn Xa Xd hpS.1 hpS.2.2.2 hqS.1 hqS.2.2.2 n3
    have f1 : ∀ {b : Bool} {r : ℝ}, r ≠ 0 → (b = false ↔ 0 < r) → Sgn (-r) b := fun {b r} h0 h => by
      cases b with
      | true => rw [sgn_true]; have : ¬ 0 < r := fun k => by simpa using h.mpr k
                have := lt_of_le_of_ne (not_lt.mp this) h0; linarith
      | false => rw [sgn_false]; have := h.mp rfl; linarith
    have f2 : ∀ {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ r < 0) → Sgn (-r) b := fun {b r} h0 h => by
      cases b with
      | true => rw [sgn_true]; have := h.mp rfl; linarith
      | false => rw [sgn_false]; have : ¬ r < 0 := fun k => by simpa using h.mpr k
                 have := lt_of_le_of_ne (not_lt.mp this) (Ne.symm h0); linarith
    have nt' : ∀ {n : Bool}, n = false ↔ (!n) = true := by intro n; cases n <;> simp
    intro e he
    simp only [tyObj, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [v4]
    · exact f1 dab (c0.trans u1)
    · exact f1 dbc (c1.trans u2)
    · exact f1 dcd (c2.trans u3)
    · exact f2 dad (nt'.symm.trans (c3.trans u4))
    · exact f2 dac (R.ac.trans u5)
    · exact f1 dbd ((by cases L.bd <;> simp : (!L.bd) = false ↔ L.bd = true).trans (R.bd.trans u6))

end Shapes.P707
