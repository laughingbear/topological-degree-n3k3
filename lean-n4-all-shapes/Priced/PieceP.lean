import Priced.LabP2
import Priced.OccP
import BelowSixth.Main1

/-!
# P881, (H), translation part 3: pieces of patterns in a real star, patterns as data
Copies of parts of `RepD`, `Shape1`, `PieceOk`, `Match5`, `Main1` of P707.  Changes: patterns, pieces and events are a parameter `PData`; a complete
pattern is no contradiction by itself but an occurrence (`Occ`) of the pattern on a connected part.
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 4000

namespace Shapes.P707.Priced
open Auto (sub sub_iff)

/-- patterns, pieces, events -/
structure PData where
  PO : ℕ → Obj
  RT : ℕ → Rep
  ER : ℕ → List ℕ
  np : ℕ

/-- the pieces are put together correctly -/
structure PData.Ok (D : PData) : Prop where
  ne : ∀ {e j : ℕ}, j ∈ D.ER e → neR (D.RT j) = true
  all : ∀ {j : ℕ}, neR (D.RT j) = true → RepS D.PO D.RT (D.RT j) ∧ (∀ x ∈ (D.RT j).ch, RepS D.PO D.RT (D.RT x.2.2)) ∧
    (T1 (D.PO (D.RT j).k) (D.RT j).t).Pairwise (· < ·) ∧ patOk (D.PO (D.RT j).k) = true ∧ (D.RT j).k < D.np
  or : ∀ j, neR (D.RT j) = true ∨ D.RT j = rep0
  w0 : whole (D.PO 0) rep0 = false

def obj00 : Obj := ⟨0,[],[],[],[],[]⟩

/-- data written as trees, and the finite checks -/
def dat (POt : Tr Obj) (RTt : Tr Rep) (ERt : Tr (List ℕ)) (np : ℕ) : PData :=
  ⟨fun k => POt.get obj00 (Nat.succ k), fun j => RTt.get rep0 j, fun e => ERt.get [] (Nat.succ e), np⟩

theorem dat_ok {POt : Tr Obj} {RTt : Tr Rep} {ERt : Tr (List ℕ)} {np : ℕ} (h1 : POt.all patOk = true)
    (h2 : RTt.all (repOk (dat POt RTt ERt np).PO (dat POt RTt ERt np).RT) = true)
    (h3 : RTt.all (fun r => oriOk (dat POt RTt ERt np).RT r && Nat.blt r.k np && r.ch.all fun x => neR ((dat POt RTt ERt np).RT x.2.2)) = true)
    (h4 : ERt.all (fun l => l.all fun j => neR ((dat POt RTt ERt np).RT j)) = true)
    (h5 : whole ((dat POt RTt ERt np).PO 0) rep0 = false) : (dat POt RTt ERt np).Ok := by
  have hs : ∀ {j : ℕ}, neR ((dat POt RTt ERt np).RT j) = true → RepS (dat POt RTt ERt np).PO (dat POt RTt ERt np).RT ((dat POt RTt ERt np).RT j) ∧
      (∀ x ∈ ((dat POt RTt ERt np).RT j).ch, neR ((dat POt RTt ERt np).RT x.2.2) = true) ∧ ((dat POt RTt ERt np).RT j).k < np := by
    intro j h
    have nz : RTt.get rep0 j ≠ rep0 := fun e => by change neR (RTt.get rep0 j) = true at h; rw [e] at h; exact absurd h (by decide)
    have k1 := (Tr.get_or (d := rep0) h2 j).resolve_right nz
    have k2 := (Tr.get_or (d := rep0) h3 j).resolve_right nz
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at k2
    exact ⟨repS_of k1 k2.1.1, k2.2, k2.1.2⟩
  have po : ∀ {k : ℕ}, 0 < ((dat POt RTt ERt np).PO k).tets.length → patOk ((dat POt RTt ERt np).PO k) = true := fun {k} h =>
    (Tr.get_or (d := obj00) h1 (Nat.succ k)).resolve_right fun e => by change 0 < (POt.get obj00 (Nat.succ k)).tets.length at h; rw [e] at h; exact absurd h (by decide)
  refine ⟨fun {e j} h => List.all_eq_true.mp (Tr.get_spec (d := []) (f := fun l => l.all fun j => neR ((dat POt RTt ERt np).RT j)) h4 rfl (Nat.succ e)) j h, ?_, ?_, h5⟩
  · intro j h
    obtain ⟨k1, k2, k3⟩ := hs h
    have po := po (lt_of_le_of_lt (Nat.zero_le _) k1.tl)
    refine ⟨k1, fun x hx => (hs (k2 x hx)).1, ?_, po, k3⟩
    simp only [patOk, okObj, Bool.and_eq_true, List.all_eq_true] at po
    exact (inc_spec (po.1.1.1.1.1.1.1.1.1 _ (nd_mem [] k1.tl)).1).1
  · intro j
    rcases Tr.get_or (d := rep0) h2 j with h | h
    · left
      simp only [repOk, Bool.and_eq_true] at h
      have := eqL_iff h.1.1.1.1.2
      change neR (RTt.get rep0 j) = true
      unfold neR; rw [this]; rfl
    · exact Or.inr h

/-! ## Forms with evidence -/

structure Shp where
  v : Vw
  own : List ℕ
  cond : List (List ℕ × List (ℕ × ℕ))
  forb : List (ℕ × List (ℕ × ℕ))
  g : Group

def mkN (v : Vw) (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun x a => Nat.lor (Nat.shiftLeft (Nat.pow 2 x.2) (Nat.mul AutoP.W (gps v x.1))) a) 0

/-- events `es` hold if the events `nd` hold behind the faces -/
def evOk (PO : ℕ → Obj) (RT : ℕ → Rep) (ER : ℕ → List ℕ) (v : Vw) (nd : List (ℕ × ℕ)) (es : List ℕ) : Bool :=
  es.all fun e => (ER e).all fun j => nodeOk PO v (RT j) && chOk ER v nd (RT j)

/-- all conditions of the group are justified by the patterns -/
def shpOk (PO : ℕ → Obj) (RT : ℕ → Rep) (ER : ℕ → List ℕ) (s : Shp) : Bool :=
  evOk PO RT ER s.v [] s.own && s.own.all (fun e => Nat.blt e AutoP.W) &&
  (s.cond.all fun c => evOk PO RT ER s.v c.2 c.1 && ndOk AutoP.W s.v c.2 && c.1.all fun e => Nat.blt e AutoP.W) &&
  (s.forb.all fun c => nodeOk PO s.v (RT c.1) && chOk ER s.v c.2 (RT c.1) && ndOk AutoP.W s.v c.2 && whole (PO (RT c.1).k) (RT c.1)) &&
  Nat.beq s.g.own (mkE s.own) && eqP s.g.cond (s.cond.map fun c => (mkE c.1, mkN s.v c.2)) && eqL s.g.forb (s.forb.map fun c => mkN s.v c.2) &&
  eqL s.g.pos (List.range (gps s.v 4))

lemma mkN_bit {v : Vw} {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ l) : (mkN v l).testBit (W * gps v x.1 + x.2) = true := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show (Nat.lor (Nat.shiftLeft (Nat.pow 2 y.2) (Nat.mul AutoP.W (gps v y.1))) (mkN v l)).testBit _ = true
    rw [tb_lor]
    rcases List.mem_cons.mp h with rfl | h
    · left; rw [tb_shift]; show W * gps v x.1 ≤ _ ∧ _
      refine ⟨by omega, ?_⟩
      rw [tb_pow]; show x.2 = W * gps v x.1 + x.2 - W * gps v x.1; omega
    · exact Or.inr (ih h)

/-- where the events of a tetrahedron come from -/
lemma evs_bit {own S i : ℕ} {cond : List (ℕ × ℕ)} (h : (evs own cond S).testBit i = true) :
    own.testBit i = true ∨ ∃ c ∈ cond, sub c.2 S = true ∧ c.1.testBit i = true := by
  induction cond with
  | nil => exact Or.inl h
  | cons c r ih =>
    change (Bool.rec (evs own r S) (Nat.lor c.1 (evs own r S)) (sub c.2 S) : ℕ).testBit i = true at h
    cases hc : sub c.2 S with
    | false => rw [hc] at h; exact (ih h).imp id fun ⟨x, h1, h2⟩ => ⟨x, List.mem_cons_of_mem _ h1, h2⟩
    | true =>
      rw [hc] at h
      rcases tb_lor.mp h with h | h
      · exact Or.inr ⟨c, List.mem_cons_self .., hc, h⟩
      · exact (ih h).imp id fun ⟨x, h1, h2⟩ => ⟨x, List.mem_cons_of_mem _ h1, h2⟩

/-- events behind the glued faces `gl`, in blocks -/
def Sx (s : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, f :: r => Nat.lor (Nat.shiftLeft (s f) (W * m)) (Sx s (m + 1) r)

lemma Sx_low {s : ℕ → ℕ} {gl : List ℕ} {m i : ℕ} (h : (Sx s m gl).testBit i = true) : W * m ≤ i := by
  induction gl generalizing m with
  | nil => simp [Sx] at h
  | cons f r ih =>
    rcases tb_lor.mp h with h | h
    · exact (tb_shift.mp h).1
    · have := ih h; rw [Nat.mul_add] at this; omega

lemma Sx_bit {s : ℕ → ℕ} {gl : List ℕ} (hs : ∀ f ∈ gl, ∀ e, (s f).testBit e = true → e < W) {m i e f : ℕ} (he : e < W) (hi : gl[i]? = some f)
    (h : (Sx s m gl).testBit (W * (m + i) + e) = true) : (s f).testBit e = true := by
  induction gl generalizing m i with
  | nil => simp at hi
  | cons g r ih =>
    rcases tb_lor.mp h with h | h
    · obtain ⟨_, h2⟩ := tb_shift.mp h
      have e2 : W * (m + i) + e - W * m = W * i + e := by rw [Nat.mul_add]; omega
      rw [e2] at h2
      have := hs g (List.mem_cons_self ..) _ h2
      cases i with
      | zero => simp at hi; subst hi; simpa using h2
      | succ i => rw [Nat.mul_add] at this; omega
    · cases i with
      | zero => have := Sx_low h; rw [Nat.mul_add, Nat.add_zero] at this; omega
      | succ i =>
        refine ih (fun f hf => hs f (List.mem_cons_of_mem _ hf)) (m := m + 1) (i := i) (by simpa using hi) ?_
        rwa [show m + 1 + i = m + (i + 1) by omega]

/-- trees behind all glued faces -/
lemma fill_list {T : ℕ → Row} {cb s : ℕ → ℕ} {c : ℕ → ℤ} {gl : List ℕ} (h : ∀ f ∈ gl, Claim T (cb f) (s f) (c f)) {l : List (ℕ × ℕ)}
    (hl : l.map Prod.fst = gl.map cb) (m : ℕ) : FClaim T (List.zipWith (fun k x => (k, x.1)) (List.range' m gl.length) l) (Sx s m gl) ((gl.map c).sum) := by
  induction gl generalizing l m with
  | nil =>
    have : l = [] := by simpa using hl
    subst this; exact FClaim.nil
  | cons f r ih =>
    cases l with
    | nil => simp at hl
    | cons x l =>
      simp only [List.map_cons, List.cons.injEq] at hl
      have := FClaim.cons m x.1 _ (s f) _ (c f) _ (hl.1 ▸ h f (List.mem_cons_self ..)) (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) hl.2 (m + 1))
      simpa [List.range'_succ, Sx] using this

/-- a needed event behind a face is there -/
lemma need_ok {v : Vw} {s : ℕ → ℕ} (hs : ∀ f ∈ glu v, ∀ e, (s f).testBit e = true → e < W) {l : List (ℕ × ℕ)} (h1 : ndOk W v l = true)
    (h2 : sub (mkN v l) (Sx s 0 (glu v)) = true) : ∀ x ∈ l, x.1 < 4 ∧ 3 ≤ v.f x.1 ∧ (s x.1).testBit x.2 = true := by
  intro x hx
  have := List.all_eq_true.mp h1 x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this
  refine ⟨a2, a1, Sx_bit hs (m := 0) a3 (glu_pos.2 _ a2 a1) ?_⟩
  rw [Nat.zero_add]; exact sub_iff.mp h2 _ (mkN_bit hx)


variable {X : Finset V5} {C : V5 → V4} {p q P Q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {U V : Finset (Finset V5)} {φ : ℕ → V5} {o : Obj} {r : Rep}

/-- **a whole pattern in a part of the star is an occurrence** on a connected part -/
theorem whole_occ (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
    (hU : U ⊆ ball X p q) (cl : P707.ClP X C p q ω o r φ U) (wh : whole o r = true) (po : patOk o = true) :
    Occ ω X C p q φ o ∧ Conn (part φ o) ∧ part φ o ⊆ U ∧ (part φ o).Nonempty := by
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
  have eA : part φ o = A := by unfold part; ext S; simp only [A, mem_image]
  rw [eA]
  exact ⟨O, cl.cn A mA, AU, ⟨S0, hS0⟩⟩

/-- all events of `s` hold in the branch `V` seen through the triangle `x` -/
def EvS (D : PData) (X : Finset V5) (C : V5 → V4) (P Q : V5) (s : ℕ) (x : V5 × V5 × V5) (V : Finset (Finset V5)) : Prop :=
  ∀ e, s.testBit e = true → e < W ∧ ∀ j ∈ D.ER e, Ev X C D.PO P Q (D.RT j) x.1 x.2.1 x.2.2 V

/-- the branches behind the glued faces of a tetrahedron -/
structure Bch (D : PData) (X : Finset V5) (C : V5 → V4) (p q a b c d : V5) (L : NL) (V : Finset (Finset V5)) (s : ℕ → ℕ) (B : ℕ → Finset (Finset V5)) : Prop where
  mS : {a, b, c, d} ∈ V
  c4 : ∀ S ∈ V, S.card = 4
  sub : ∀ f ∈ glu (vw L), B f ⊆ V ∧ {a, b, c, d} ∉ B f
  dis : ∀ f ∈ glu (vw L), ∀ g ∈ glu (vw L), f ≠ g → Disjoint (B f) (B g)
  ev : ∀ f ∈ glu (vw L), EvS D X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (s f) (fco a b c d f ((vw L).f f)) (B f)

section
variable {D : PData} (dk : D.Ok) (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q)
include dk hX gn hpq

/-- a piece asked for by a form is there -/
lemma piece_ev (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch D X C p q a b c d L V s B) {nd : List (ℕ × ℕ)}
    (hnd : ∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) {j : ℕ} (hj : neR (D.RT j) = true) (h1 : nodeOk D.PO (vw L) (D.RT j) = true)
    (h2 : chOk D.ER (vw L) nd (D.RT j) = true) :
    ∃ (φ0 : ℕ → V5) (ω0 : ℝ), ω0 * ω0 = 1 ∧ φ0 (D.RT j).n0 = a ∧ φ0 (D.RT j).n1 = b ∧ φ0 (D.RT j).n2 = c ∧ φ0 (D.RT j).n3 = d ∧
      0 < ω0 * (sg ((D.RT j).rf == (D.RT j).sw) * d5 p q a b c) ∧
      ∀ φ, (∀ i ∈ (D.RT j).nms, φ i = φ0 i) → P707.ClP X C (cond (D.RT j).sw q p) (cond (D.RT j).sw p q) ω0 (D.PO (D.RT j).k) (D.RT j) φ V := by
  obtain ⟨r1, r2, r3, _⟩ := dk.all hj
  have hc : ∀ x ∈ (D.RT j).ch, x.1 ∈ glu (vw L) ∧ (vw L).f x.1 = x.2.1 ∧ ∃ e, (s x.1).testBit e = true ∧ x.2.2 ∈ D.ER e := by
    intro x hx
    have := List.all_eq_true.mp h2 x hx
    simp only [Bool.and_eq_true, List.any_eq_true, isIn_iff] at this
    obtain ⟨⟨a1, a2⟩, y, hy, a3, a4⟩ := this
    have a3 : y.1 = x.1 := Nat.eq_of_beq_eq_true a3
    obtain ⟨b1, b2, b3⟩ := hnd y hy
    rw [a3] at b1 b2 b3
    exact ⟨glu_mem.mpr ⟨b1, b2⟩, Nat.eq_of_beq_eq_true a1, y.2, b3, a4⟩
  refine node_ev hX gn hpq hw h R ok cl r1 r2 r3 h1 bc.mS bc.c4 B (fun x hx => bc.sub _ (hc x hx).1) (fun x hx y hy hne => bc.dis _ (hc x hx).1 _ (hc y hy).1 hne) fun x hx => ?_
  obtain ⟨g1, g2, e, g3, g4⟩ := hc x hx
  have := (bc.ev _ g1 e g3).2 _ g4
  rwa [g2] at this

/-- all events that the form claims hold -/
lemma evs_ev (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch D X C p q a b c d L V s B) {sh : Shp} (hs : shpOk D.PO D.RT D.ER sh = true) (hv : sh.v = vw L) :
    EvS D X C p q (evs sh.g.own sh.g.cond (Sx s 0 (glu (vw L)))) (a, b, c) V := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  simp only [shpOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, _⟩, s5⟩, s6⟩, _⟩, _⟩ := hs
  have s5 : sh.g.own = mkE sh.own := Nat.eq_of_beq_eq_true s5
  have s6 := eqP_iff s6
  rw [hv] at s1 s3 s6
  have get : ∀ {nd : List (ℕ × ℕ)} {es : List ℕ}, evOk D.PO D.RT D.ER (vw L) nd es = true → (∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) →
      ∀ e ∈ es, ∀ j ∈ D.ER e, Ev X C D.PO p q (D.RT j) a b c V := by
    intro nd es h1 h2 e he j hj
    have := List.all_eq_true.mp (List.all_eq_true.mp h1 e he) j hj
    rw [Bool.and_eq_true] at this
    obtain ⟨φ0, ω0, k1, k2, k3, k4, _, k6, k7⟩ := piece_ev dk hX gn hpq hw h R ok cl bc h2 (dk.ne hj) this.1 this.2
    exact ⟨φ0, ω0, k1, k2, k3, k4, k6, k7⟩
  intro e he
  rcases evs_bit he with he | ⟨x, hx, h1, h2⟩
  · rw [s5, mkE_bit] at he
    exact ⟨Nat.blt_eq.mp (List.all_eq_true.mp s2 e he), get s1 (by simp) e he⟩
  · rw [s6] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := List.all_eq_true.mp s3 y hy
    simp only [Bool.and_eq_true] at this
    rw [mkE_bit] at h2
    exact ⟨Nat.blt_eq.mp (List.all_eq_true.mp this.2 e h2), get this.1.1 (need_ok hlt this.1.2 h1) e h2⟩

variable (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X)
include h8 hall hp hq

/-- if a forbidden combination holds, a listed pattern occurs on a connected part of `V` -/
lemma forb_occ (hV : V ⊆ ball X p q)
    (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch D X C p q a b c d L V s B) {sh : Shp} (hs : shpOk D.PO D.RT D.ER sh = true) (hv : sh.v = vw L) :
    (∀ n ∈ sh.g.forb, sub n (Sx s 0 (glu (vw L))) = false) ∨ ∃ k < D.np, ∃ (ω0 : ℝ) (φ0 : ℕ → V5), ω0 * ω0 = 1 ∧
      (Occ ω0 X C p q φ0 (D.PO k) ∨ Occ ω0 X C q p φ0 (D.PO k)) ∧ Conn (part φ0 (D.PO k)) ∧ part φ0 (D.PO k) ⊆ V ∧ (part φ0 (D.PO k)).Nonempty := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hcon, no⟩ := hcon
  apply hcon
  simp only [shpOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨_, s4⟩, _⟩, _⟩, s7⟩, _⟩ := hs
  have s7 := eqL_iff s7
  rw [hv] at s4 s7
  intro n hn
  rw [s7] at hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  by_contra hsub
  rw [Bool.not_eq_false] at hsub
  have := List.all_eq_true.mp s4 x hx
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := this
  have hj : neR (D.RT x.1) = true := by
    refine (dk.or x.1).resolve_right fun e => ?_
    rw [e] at g4
    exact absurd g4 (by rw [show rep0.k = 0 from rfl, dk.w0]; decide)
  obtain ⟨φ0, ω0, k1, _, _, _, _, _, k7⟩ := piece_ev dk hX gn hpq hw h R ok cl bc (need_ok hlt g3 hsub) hj g1 g2
  obtain ⟨_, _, _, po, kn⟩ := dk.all hj
  have cp := k7 φ0 fun _ _ => rfl
  apply no
  refine ⟨_, kn, ω0, φ0, k1, ?_⟩
  cases e : (D.RT x.1).sw
  · rw [e] at cp
    obtain ⟨o1, o2, o3, o4⟩ := whole_occ hX h8 hall hp hq hpq hV cp g4 po
    exact ⟨Or.inl o1, o2, o3, o4⟩
  · rw [e] at cp
    obtain ⟨o1, o2, o3, o4⟩ := whole_occ hX h8 hall hq hp hpq.symm (by rwa [ball_comm]) cp g4 po
    exact ⟨Or.inr o1, o2, o3, o4⟩

end

/-! ## The neighbour behind a glued face, also of an unclean tetrahedron -/

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)

include hX h8 hall gn in
/-- **the neighbour behind a glued face**, its frame, its role and its entry state -/
theorem childP (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L)
    {f : ℕ} (hf : f < 4) (hk : 3 ≤ (vw L).f f) :
    ((vw L).f f = 3 ∨ (vw L).f f = 4) ∧ ∃ u, u ≠ fw a b c d f ∧ insert u (ft a b c d f) ∈ ball X p q ∧
      ({(fco a b c d f ((vw L).f f)).1, (fco a b c d f ((vw L).f f)).2.1, (fco a b c d f ((vw L).f f)).2.2} : Finset V5) = ft a b c d f ∧
      ∃ (ω' : ℝ) (tp' tq' : V5 → V5 → Prop), ω' * ω' = 1 ∧ Fm ω' X (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1
        (fco a b c d f ((vw L).f f)).2.2 u ∧ Role X C p0 q0 (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) tp' tq' ∧
        tp' (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1 ∧
        ∀ L', Rel X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) tp' tq' (fco a b c d f ((vw L).f f)).1 (fco a b c d f ((vw L).f f)).2.1
          (fco a b c d f ((vw L).f f)).2.2 u L' → L'.f0 = 0 → bas L' = cbf L f := by
  have hk4 : (vw L).f f = 3 ∨ (vw L).f f = 4 := by
    have : (vw L).f f ≤ 4 := by interval_cases f; exacts [R.g0.le4, R.g1.le4, R.g2.le4, R.g3.le4]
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
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.dat_ok
#print axioms Shapes.P707.Priced.evs_ev
#print axioms Shapes.P707.Priced.forb_occ
#print axioms Shapes.P707.Priced.childP
