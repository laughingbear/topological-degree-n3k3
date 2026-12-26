import BelowSixth.Match3

/-!
# P707, section 6: a piece is found at a tetrahedron if its own demands hold there and its sub-pieces are found behind the faces
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {PO : ℕ → Obj} {RT : ℕ → Rep}

/-- what `repOk` and `oriOk` say, unpacked -/
structure RepS (PO : ℕ → Obj) (RT : ℕ → Rep) (r : Rep) : Prop where
  tl : r.t < (PO r.k).tets.length
  dih : dih (T1 (PO r.k) r.t) r.rf r.nam = true
  kk : ∀ x ∈ r.ch, (RT x.2.2).k = r.k
  sw : ∀ x ∈ r.ch, (RT x.2.2).sw = xor r.sw (Nat.blt x.1 2)
  rf : ∀ x ∈ r.ch, (RT x.2.2).rf = xor r.rf (Nat.beq x.2.1 3)
  f4 : ∀ x ∈ r.ch, x.1 < 4
  c34 : ∀ x ∈ r.ch, x.2.1 = 3 ∨ x.2.1 = 4
  fn : ∀ x ∈ r.ch, [(RT x.2.2).n0, (RT x.2.2).n1, (RT x.2.2).n2] = fnm r x.1 x.2.1
  ov : ∀ x ∈ r.ch, ∀ y ∈ (RT x.2.2).nms, y ∈ r.nam → y ∈ fnm r x.1 x.2.1
  pr : ∀ x ∈ r.ch, ∀ x' ∈ r.ch, x ≠ x' → ∀ y ∈ (RT x.2.2).nms, y ∈ (RT x'.2.2).nms → y ∈ r.nam
  inj : r.ch.Pairwise fun x x' => x.1 ≠ x'.1
  cmp : r.cmp = r.t :: r.ch.flatMap fun x => (RT x.2.2).cmp
  trs : r.trs = r.ltr ++ r.ch.flatMap fun x => (RT x.2.2).trs
  sfs : r.sfs = r.lsf ++ r.ch.flatMap fun x => (RT x.2.2).sfs
  rgs : r.rgs = r.lrg ++ r.ch.flatMap fun x => (RT x.2.2).rgs
  nms : r.nms = r.nam ++ r.ch.flatMap fun x => (RT x.2.2).nms

lemma sepL_iff {N A B : List ℕ} : sepL N A B = true ↔ ∀ y ∈ A, y ∈ B → y ∈ N := by
  unfold sepL
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', isIn_iff, isIn_false]
  exact forall₂_congr fun y _ => ⟨fun h hb => h.resolve_left (not_not.mpr hb), fun h => by by_cases hb : y ∈ B; exacts [Or.inr (h hb), Or.inl hb]⟩

lemma pairOk_iff {N : List ℕ} {l : List (List ℕ)} (h : pairOk N l = true) : l.Pairwise fun A B => ∀ y ∈ A, y ∈ B → y ∈ N := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons A l ih =>
    simp only [pairOk, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun B hB => sepL_iff.mp (h.1 B hB), ih h.2⟩

lemma pw_all {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise fun x y => R x y ∧ R y x) : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) hne
    · rw [ex]; exact (h1 y hy').1
    · rw [ey]; exact (h1 x hx').2
    · exact ih h2 x hx' y hy' hne

theorem repS_of {r : Rep} (h1 : repOk PO RT r = true) (h2 : oriOk RT r = true) : RepS PO RT r := by
  simp only [repOk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, _⟩, _⟩, _⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h1
  simp only [oriOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at h2
  obtain ⟨g1, g2⟩ := h2
  have inj : r.ch.Pairwise fun x x' => x.1 ≠ x'.1 := by
    have := (inc_spec g1).1
    rw [List.pairwise_map] at this
    exact this.imp fun h => ne_of_lt h
  refine ⟨h1, h3, fun x hx => Nat.eq_of_beq_eq_true (h4 x hx).1.1.1.1, fun x hx => (h4 x hx).1.1.1.2, fun x hx => (g2 x hx).1, fun x hx => (h4 x hx).1.1.2,
    fun x hx => (g2 x hx).2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true, fun x hx => eqL_iff (h4 x hx).1.2, fun x hx y hy hn => ?_, ?_, inj, eqL_iff h6, eqL_iff h7, eqL_iff h8, eqL_iff h9, eqL_iff h10⟩
  · have := (h4 x hx).2 y hy
    rw [Bool.or_eq_true, Bool.not_eq_true', isIn_false, isIn_iff] at this
    exact this.resolve_left (not_not.mpr hn)
  · have := pairOk_iff h5
    rw [List.pairwise_map] at this
    intro x hx x' hx' hne y hy hy'
    exact pw_all (R := fun x x' => ∀ y ∈ (RT x.2.2).nms, y ∈ (RT x'.2.2).nms → y ∈ r.nam) (this.imp fun h => ⟨h, fun y a b => h y b a⟩) x hx x' hx' hne y hy hy'

/-! ## The own demands -/

section
variable (hX : Config X) (h : Fm ω X p q a b c d) (hpq : p ≠ q) (gn : Gen4 X C) (R : Rel X C p q tp tq a b c d L)
  (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d}) {r : Rep} {φ : ℕ → V5} (h0 : φ r.n0 = a) (h1 : φ r.n1 = b) (h2 : φ r.n2 = c) (h3 : φ r.n3 = d)
include hX h hpq gn R ok cl h0 h1 h2 h3

/-- all four faces in one statement -/
lemma face_any {f : ℕ} (hf : f ∈ [0, 1, 2, 3]) (hb : brd ((vw L).f f) = true) :
    FT X C (cond (Nat.ble 2 f) p q) (cond (Nat.ble 2 f) q p) (φ (fcr r f).1) (φ (fcr r f).2.1) (φ (fcr r f).2.2) ((vw L).g f) ∧
    (Nat.beq ((vw L).f f) 2 = true ↔ IsFacet X (insert (cond (Nat.ble 2 f) p q) {φ (fcr r f).1, φ (fcr r f).2.1, φ (fcr r f).2.2})) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have hb : brd L.f0 = true := hb
    have e : (vw L).g 0 = ng0 L := by show cond (brd L.f0) _ _ = _; rw [hb]; rfl
    rw [e]; show FT X C q p (φ r.n1) (φ r.n2) (φ r.n0) _ ∧ (Nat.beq L.f0 2 = true ↔ IsFacet X (insert q {φ r.n1, φ r.n2, φ r.n0}))
    rw [h0, h1, h2]; exact face0_ft hX h hpq gn R ok cl hb
  · have hb : brd L.f1 = true := hb
    have e : (vw L).g 1 = ng1 L := by show cond (brd L.f1) _ _ = _; rw [hb]; rfl
    rw [e]; show FT X C q p (φ r.n3) (φ r.n0) (φ r.n2) _ ∧ (Nat.beq L.f1 2 = true ↔ IsFacet X (insert q {φ r.n3, φ r.n0, φ r.n2}))
    rw [h0, h2, h3]; exact face1_ft hX h hpq gn R ok cl hb
  · have hb : brd L.f2 = true := hb
    have e : (vw L).g 2 = ng2 L := by show cond (brd L.f2) _ _ = _; rw [hb]; rfl
    rw [e]; show FT X C p q (φ r.n0) (φ r.n1) (φ r.n3) _ ∧ (Nat.beq L.f2 2 = true ↔ IsFacet X (insert p {φ r.n0, φ r.n1, φ r.n3}))
    rw [h0, h1, h3]; exact face2_ft hX h hpq gn R ok cl hb
  · have hb : brd L.f3 = true := hb
    have e : (vw L).g 3 = ng3 L := by show cond (brd L.f3) _ _ = _; rw [hb]; rfl
    rw [e]; show FT X C p q (φ r.n2) (φ r.n3) (φ r.n1) _ ∧ (Nat.beq L.f3 2 = true ↔ IsFacet X (insert p {φ r.n2, φ r.n3, φ r.n1}))
    rw [h1, h2, h3]; exact face3_ft hX h hpq gn R ok cl hb

/-- triangles, surface triangles and ring sides asked for at the tetrahedron -/
lemma own_real {o : Obj} (P Q : V5) (hP : P = cond r.sw q p) (hQ : Q = cond r.sw p q) :
    (∀ i, triAt o (vw L) r i = true → TriC X C P Q φ (fan1 o i)) ∧
    (∀ i, srfAt o (vw L) r i = true → IsFacet X (insert (cond (srf1 o i).1 P Q) (im φ (srf1 o i).2))) ∧
    (∀ i, rngAt o (vw L) r i = true → IsFacet X {P, Q, φ (rng1 o i).1, φ (rng1 o i).2}) := by
  have nd3 : ∀ {e r' x y z : V5} {g}, FT X C e r' x y z g → [x, y, z].Nodup := fun F => F.nd.sublist (by simp)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold triAt at hi
    obtain ⟨f, hf, hi⟩ := List.any_eq_true.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hi
    obtain ⟨F, _⟩ := face_any hX h hpq gn R ok cl h0 h1 h2 h3 hf b1
    refine tri_real F b2 ?_ ?_ fun l hl => ?_
    · rw [hP, b3]; cases r.sw <;> cases Nat.ble 2 f <;> rfl
    · rw [hQ, b3]; cases r.sw <;> cases Nat.ble 2 f <;> rfl
    · rw [hl] at b4; exact b4
  · unfold srfAt at hi
    obtain ⟨f, hf, hi⟩ := List.any_eq_true.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨b1, b2⟩, b3⟩ := hi
    obtain ⟨F, G⟩ := face_any hX h hpq gn R ok cl h0 h1 h2 h3 hf (by unfold brd; rw [b1, Bool.or_true])
    obtain ⟨_, e, _⟩ := isF_im b2 (nd3 F)
    rw [e]
    have := G.mp b1
    rwa [show cond (srf1 o i).1 P Q = cond (Nat.ble 2 f) p q by rw [hP, hQ, b3]; cases r.sw <;> cases Nat.ble 2 f <;> rfl]
  · have rg : ∀ {x y z : V5} {n : ℕ}, ELab X C p q tp tq x y z n → Nat.beq n 0 = true → IsFacet X {p, q, x, y} := by
      intro x y z n e hn
      have := Nat.eq_of_beq_eq_true hn; subst this
      rcases e with ⟨_, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e
      all_goals simp at e
    have en : ∀ {x y : ℕ}, IsFacet X {p, q, φ x, φ y} → eq2 (rng1 o i) x y = true → IsFacet X {P, Q, φ (rng1 o i).1, φ (rng1 o i).2} := by
      intro x y k e
      have k' : IsFacet X {P, Q, φ x, φ y} := by rw [hP, hQ]; cases r.sw; exacts [k, by rw [cond_true, cond_true, swap2]; exact k]
      simp only [eq2, Bool.or_eq_true, Bool.and_eq_true] at e
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]
      · exact k'
      · rw [swap3]; exact k'
    simp only [rngAt, Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with ((⟨z, e⟩ | ⟨z, e⟩) | ⟨z, e⟩) | ⟨z, e⟩
    · exact en (by rw [h0, h1]; exact rg R.e0 z) e
    · exact en (by rw [h1, h2]; exact rg R.e1 z) e
    · exact en (by rw [h2, h3]; exact rg R.e2 z) e
    · exact en (by rw [h3, h0]; exact rg R.e3 z) e

end

/-! ## Gluing -/

lemma conn_iUnion {S : Finset V5} (l : List (Finset (Finset V5))) (h : ∀ A ∈ l, Conn A ∧ ∃ N ∈ A, (S ∩ N).card = 3) :
    ∀ U : Finset (Finset V5), (∀ T, T ∈ U ↔ T = S ∨ ∃ A ∈ l, T ∈ A) → Conn U := by
  classical
  induction l with
  | nil =>
    intro U hU
    have : U = {S} := by ext T; rw [hU]; simp
    rw [this]; exact conn_single S
  | cons A l ih =>
    intro U hU
    let W : Finset (Finset V5) := U.filter fun T => T = S ∨ ∃ A ∈ l, T ∈ A
    have hW : Conn W := ih (fun A hA => h A (List.mem_cons_of_mem _ hA)) W fun T => by
      simp only [W, mem_filter, hU, List.mem_cons, or_and_right, exists_or, exists_eq_left]; tauto
    have e : U = W ∪ A := by
      ext T; simp only [W, mem_union, mem_filter, hU, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      generalize (∃ a ∈ l, T ∈ a) = P; tauto
    obtain ⟨cA, N, hN, h3⟩ := h A (by simp)
    rw [e]
    exact conn_union hW cA ⟨S, by simp [W, hU], N, hN, Or.inr h3⟩

/-- the corners behind a face are the corners of the names -/
lemma fco_names {r : Rep} {φ : ℕ → V5} (h0 : φ r.n0 = a) (h1 : φ r.n1 = b) (h2 : φ r.n2 = c) (h3 : φ r.n3 = d) {f k : ℕ} (hf : f < 4) (hk : k = 3 ∨ k = 4) :
    ∃ m0 m1 m2, fnm r f k = [m0, m1, m2] ∧ m0 ∈ r.nam ∧ m1 ∈ r.nam ∧ m2 ∈ r.nam ∧ fco a b c d f k = (φ m0, φ m1, φ m2) := by
  subst h0 h1 h2 h3
  rcases hk with rfl | rfl <;> interval_cases f <;> exact ⟨_, _, _, rfl, by simp [Rep.nam], by simp [Rep.nam], by simp [Rep.nam], rfl⟩

lemma dih_mem {T : List ℕ} {rf : Bool} {n : List ℕ} (hd : dih T rf n = true) : ∀ i ∈ n, i ∈ T := by
  match T, hd with
  | [a, b, c, d], hd =>
    cases rf <;> simp only [dih, cond_true, cond_false, Bool.or_eq_true] at hd <;>
      rcases hd with ((hh | hh) | hh) | hh <;> rw [eqL_iff hh] <;> intro i hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢ <;> tauto

lemma six_of_card (h : ({a, b, c, d} : Finset V5).card = 4) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h' : (↑[a, b, c, d] : Multiset V5).toFinset.card = Multiset.card (↑[a, b, c, d] : Multiset V5) := by
    show _ = 4
    rw [show (↑[a, b, c, d] : Multiset V5).toFinset = {a, b, c, d} by ext v; simp, h]
  have := Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp h')
  simpa [List.nodup_cons, and_assoc, not_or] using this

lemma share3 {S N : Finset V5} (hS : S.card = 4) (hN : N.card = 4) (hne : N ≠ S) {x y z : V5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : x ∈ S ∧ x ∈ N) (h2 : y ∈ S ∧ y ∈ N) (h3 : z ∈ S ∧ z ∈ N) : (S ∩ N).card = 3 := by
  have h : ({x, y, z} : Finset V5) ⊆ S ∩ N := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact mem_inter.mpr (by assumption)
  have c3 := card_le_card h
  rw [card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at c3
  have c4 : (S ∩ N).card ≤ 4 := hS ▸ card_le_card inter_subset_left
  by_contra hh
  have e1 : S ∩ N = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  have e2 : S ∩ N = N := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (e2.symm.trans e1)

/-- **A piece is found at a tetrahedron** if its own demands hold there and its sub-pieces are found behind the faces, in disjoint parts `W f`. -/
theorem node_ev (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q) (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true)
    (cl : CleanAt X C p q {a, b, c, d}) {r : Rep} (rs : RepS PO RT r) (rc : ∀ x ∈ r.ch, RepS PO RT (RT x.2.2)) (nT : (T1 (PO r.k) r.t).Pairwise (· < ·)) (hn : nodeOk PO (vw L) r = true)
    {V : Finset (Finset V5)} (hS : {a, b, c, d} ∈ V) (V4' : ∀ S ∈ V, S.card = 4) (W : ℕ → Finset (Finset V5)) (hW : ∀ x ∈ r.ch, W x.1 ⊆ V ∧ {a, b, c, d} ∉ W x.1)
    (hd : ∀ x ∈ r.ch, ∀ y ∈ r.ch, x.1 ≠ y.1 → Disjoint (W x.1) (W y.1))
    (hc : ∀ x ∈ r.ch, Ev X C PO (cond (Nat.blt x.1 2) q p) (cond (Nat.blt x.1 2) p q) (RT x.2.2) (fco a b c d x.1 x.2.1).1 (fco a b c d x.1 x.2.1).2.1
      (fco a b c d x.1 x.2.1).2.2 (W x.1)) :
    ∃ (φ0 : ℕ → V5) (ω0 : ℝ), ω0 * ω0 = 1 ∧ φ0 r.n0 = a ∧ φ0 r.n1 = b ∧ φ0 r.n2 = c ∧ φ0 r.n3 = d ∧ 0 < ω0 * (sg (r.rf == r.sw) * d5 p q a b c) ∧
      ∀ φ, (∀ i ∈ r.nms, φ i = φ0 i) → ClP X C (cond r.sw q p) (cond r.sw p q) ω0 (PO r.k) r φ V := by
  classical
  have s := h.six hX hpq
  have sq : ∀ b : Bool, sg b * sg b = 1 := fun b => by cases b <;> simp [sg]
  -- the names of the tetrahedron are different
  have ndn : r.nam.Nodup := by
    have hh := rs.dih
    obtain ⟨t0, t1, t2, t3, e⟩ : ∃ t0 t1 t2 t3, T1 (PO r.k) r.t = [t0, t1, t2, t3] := by
      match T1 (PO r.k) r.t, hh with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    rw [e] at hh nT
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at nT
    obtain ⟨⟨u1, u2, u3⟩, ⟨u4, u5⟩, u6, _⟩ := nT
    cases erf : r.rf <;> rw [erf] at hh <;> simp only [dih, cond_true, cond_false, Bool.or_eq_true] at hh <;>
      rcases hh with ((hh | hh) | hh) | hh <;> rw [eqL_iff hh] <;> simp <;> omega
  simp only [Rep.nam, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at ndn
  obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, m6, _⟩ := ndn
  choose! g η H1 H2 H3 H4 H5 H6 using hc
  let nv : ℕ → V5 := fun i => if i = r.n0 then a else if i = r.n1 then b else if i = r.n2 then c else d
  let φ0 : ℕ → V5 := fun i => if i ∈ r.nam then nv i else match r.ch.find? (fun x => isIn (RT x.2.2).nms i) with | some x => g x i | none => a
  have p0 : φ0 r.n0 = a := by simp [φ0, nv, Rep.nam]
  have p1 : φ0 r.n1 = b := by simp [φ0, nv, Rep.nam, Ne.symm m1]
  have p2 : φ0 r.n2 = c := by simp [φ0, nv, Rep.nam, Ne.symm m2, Ne.symm m4]
  have p3 : φ0 r.n3 = d := by simp [φ0, nv, Rep.nam, Ne.symm m3, Ne.symm m5, Ne.symm m6]
  -- `φ0` extends the corners found behind the faces
  have ext : ∀ x ∈ r.ch, ∀ i ∈ (RT x.2.2).nms, φ0 i = g x i := by
    intro x hx i hi
    by_cases hin : i ∈ r.nam
    · obtain ⟨k0, k1, k2, e1, _, _, _, e2⟩ := fco_names (a := a) (b := b) (c := c) (d := d) (φ := φ0) p0 p1 p2 p3 (rs.f4 x hx) (rs.c34 x hx)
      have hj := rs.ov x hx i hi hin
      have hf := rs.fn x hx
      rw [e1] at hj hf
      have a0 := H2 x hx; have a1 := H3 x hx; have a2 := H4 x hx
      rw [e2] at a0 a1 a2
      simp only [List.cons.injEq, and_true] at hf
      obtain ⟨f0, f1, f2⟩ := hf
      rw [f0] at a0; rw [f1] at a1; rw [f2] at a2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      exacts [a0.symm, a1.symm, a2.symm]
    · show (if i ∈ r.nam then nv i else _) = _
      rw [ite_eq_right hin]
      cases e : r.ch.find? (fun x => isIn (RT x.2.2).nms i) with
      | none =>
        have := List.find?_eq_none.mp e x hx
        exact absurd (isIn_iff.mpr hi) this
      | some y =>
        have y1 := List.mem_of_find?_eq_some e
        have y2 := List.find?_some e
        by_cases hxy : x = y
        · rw [hxy]
        · exact absurd (rs.pr x hx y y1 hxy i hi (isIn_iff.mp y2)) hin
  -- the sense of rotation
  let ω0 : ℝ := ω * sg (r.rf == r.sw)
  have w0 : ω0 * ω0 = 1 := by show (ω * _) * (ω * _) = 1; linear_combination hw * (sg (r.rf == r.sw)) ^ 2 + sq (r.rf == r.sw)
  have same : ∀ x ∈ r.ch, η x = ω0 := by
    intro x hx
    have k := fco_ori h (rs.f4 x hx) (rs.c34 x hx) r.rf r.sw
    have k' := H5 x hx
    rw [rs.rf x hx, rs.sw x hx] at k'
    exact same_sense (H1 x hx) w0 k' k
  have ends : ∀ x ∈ r.ch, cond (RT x.2.2).sw (cond (Nat.blt x.1 2) p q) (cond (Nat.blt x.1 2) q p) = cond r.sw q p ∧
      cond (RT x.2.2).sw (cond (Nat.blt x.1 2) q p) (cond (Nat.blt x.1 2) p q) = cond r.sw p q := by
    intro x hx; rw [rs.sw x hx]; cases r.sw <;> cases Nat.blt x.1 2 <;> exact ⟨rfl, rfl⟩
  refine ⟨φ0, ω0, w0, p0, p1, p2, p3, ?_, fun φ hφ => ?_⟩
  · show 0 < (ω * _) * (_ * _)
    have : (ω * sg (r.rf == r.sw)) * (sg (r.rf == r.sw) * d5 p q a b c) = ω * d5 p q a b c := by linear_combination (ω * d5 p q a b c) * sq (r.rf == r.sw)
    rw [this]; exact h.abc
  rw [rs.nms] at hφ
  have q0 : φ r.n0 = a := by rw [hφ _ (by simp [Rep.nam]), p0]
  have q1 : φ r.n1 = b := by rw [hφ _ (by simp [Rep.nam]), p1]
  have q2 : φ r.n2 = c := by rw [hφ _ (by simp [Rep.nam]), p2]
  have q3 : φ r.n3 = d := by rw [hφ _ (by simp [Rep.nam]), p3]
  -- the claims behind the faces
  have K : ∀ x ∈ r.ch, ClP X C (cond r.sw q p) (cond r.sw p q) ω0 (PO r.k) (RT x.2.2) φ (W x.1) := by
    intro x hx
    have := H6 x hx φ fun i hi => by
      rw [hφ i (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hx, hi⟩))), ext x hx i hi]
    rwa [(ends x hx).1, (ends x hx).2, same x hx, rs.kk x hx] at this
  obtain ⟨d1, d2⟩ := dih_real h rs.dih q0 q1 q2 q3
  obtain ⟨o1, o2, o3⟩ := own_real hX h hpq gn R ok cl q0 q1 q2 q3 (o := PO r.k) (cond r.sw q p) (cond r.sw p q) rfl rfl
  simp only [nodeOk, Bool.and_eq_true, List.all_eq_true] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have inW : ∀ x ∈ r.ch, ∀ S ∈ (RT x.2.2).cmp.map (imt φ (PO r.k)), S ∈ W x.1 := by
    intro x hx S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
    exact ((K x hx).tet t ht).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [rs.cmp] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨by show im φ _ ∈ V; rw [d1]; exact hS, fun x y z hxyz => ?_⟩
      have := d2 x y z hxyz
      show 0 < (ω * sg (r.rf == r.sw)) * _
      cases e : r.sw <;> cases e' : r.rf <;> rw [e'] at this <;> simp only [cond_true, cond_false] <;> simp [sg] at this ⊢
      · exact this
      · exact this
      · rw [d5_sw1]; linarith
      · rw [d5_sw1]; linarith
    · obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨k1, k2⟩ := (K x hx).tet t ht
      exact ⟨(hW x hx).1 k1, k2⟩
  · rw [rs.cmp, List.map_cons, List.nodup_cons, List.map_flatMap]
    refine ⟨fun hm => ?_, List.nodup_flatMap.mpr ⟨fun x hx => (K x hx).nd, ?_⟩⟩
    · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
      have := inW x hx _ hm
      rw [show imt φ (PO r.k) r.t = {a, b, c, d} from d1] at this
      exact (hW x hx).2 this
    · refine List.Pairwise.imp_of_mem ?_ rs.inj
      intro x y hx hy hne S hS hS'
      exact disjoint_left.mp (hd x hx y hy hne) (inW x hx S hS) (inW y hy S hS')
  · intro U hU
    refine conn_iUnion (S := {a, b, c, d}) (r.ch.map fun x => ((RT x.2.2).cmp.map (imt φ (PO r.k))).toFinset) ?_ U fun T => ?_
    · intro A hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
      refine ⟨(K x hx).cn _ fun S => List.mem_toFinset, ?_⟩
      have k0 : (RT x.2.2).t ∈ (RT x.2.2).cmp := by rw [(rc x hx).cmp]; exact List.mem_cons_self ..
      have k1 := inW x hx _ (List.mem_map_of_mem k0)
      refine ⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem k0), ?_⟩
      have hm := dih_mem (rc x hx).dih
      rw [rs.kk x hx] at hm
      obtain ⟨i0, i1, i2, e1, j0, j1, j2, -⟩ := fco_names (a := a) (b := b) (c := c) (d := d) (φ := φ) q0 q1 q2 q3 (rs.f4 x hx) (rs.c34 x hx)
      have hf := rs.fn x hx
      rw [e1] at hf
      simp only [List.cons.injEq, and_true] at hf
      obtain ⟨f0, f1, f2⟩ := hf
      have hS4 := V4' _ hS
      -- the names behind a face are three different names
      have mS : ∀ i ∈ r.nam, φ i ∈ ({a, b, c, d} : Finset V5) := by
        intro i hi; simp only [Rep.nam, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [q0]; simp
        · rw [q1]; simp
        · rw [q2]; simp
        · rw [q3]; simp
      have nd4 := h.six hX hpq
      have dN : φ i0 ≠ φ i1 ∧ φ i0 ≠ φ i2 ∧ φ i1 ≠ φ i2 := by
        have hx4 := rs.f4 x hx
        obtain ⟨ab, ac, ad, bc, bd, cd⟩ := six_of_card hS4
        generalize x.1 = f at e1 hx4
        rcases rs.c34 x hx with e | e <;> rw [e] at e1 <;> interval_cases f <;> simp only [fnm, List.cons.injEq, and_true] at e1 <;>
          obtain ⟨rfl, rfl, rfl⟩ := e1 <;> simp only [q0, q1, q2, q3] <;> refine ⟨?_, ?_, ?_⟩ <;> first | assumption | (apply Ne.symm; assumption)
      refine share3 hS4 (V4' _ ((hW x hx).1 k1)) (fun e => (hW x hx).2 (e ▸ k1)) dN.1 dN.2.1 dN.2.2 ⟨mS _ j0, ?_⟩ ⟨mS _ j1, ?_⟩ ⟨mS _ j2, ?_⟩
      · exact mem_im.mpr ⟨i0, hm _ (by rw [← f0]; simp [Rep.nam]), rfl⟩
      · exact mem_im.mpr ⟨i1, hm _ (by rw [← f1]; simp [Rep.nam]), rfl⟩
      · exact mem_im.mpr ⟨i2, hm _ (by rw [← f2]; simp [Rep.nam]), rfl⟩
    · rw [hU, rs.cmp, List.map_cons, List.mem_cons, show imt φ (PO r.k) r.t = {a, b, c, d} from d1, List.map_flatMap, List.mem_flatMap]
      simp only [List.mem_map, exists_exists_and_eq_and, List.mem_toFinset]
  · intro i hi
    rw [rs.trs] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact o1 i (n1 i hi)
    · obtain ⟨x, hx, hi⟩ := List.mem_flatMap.mp hi; exact (K x hx).tri i hi
  · intro i hi
    rw [rs.sfs] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact o2 i (n2 i hi)
    · obtain ⟨x, hx, hi⟩ := List.mem_flatMap.mp hi; exact (K x hx).srf i hi
  · intro i hi
    rw [rs.rgs] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact o3 i (n3 i hi)
    · obtain ⟨x, hx, hi⟩ := List.mem_flatMap.mp hi; exact (K x hx).rng i hi

end Shapes.P707
