import Grid.RuleC

/-!
# Every sign rule holds for real triangles with common heights
-/
open Finset
open TwoPolygons hiding sg
open Shapes.P707 (sg sg_not Sgn sgn_mul srtS srtS_all insS)

set_option maxRecDepth 100000
namespace Shapes.Grid

/-- sign of the 4 x 4 determinant of four points -/
noncomputable def d4 (P : ℕ → V4) : List ℕ → ℝ
  | [a, b, c, d] => D (P a) (P b) (P c) (P d)
  | _ => 0
noncomputable def d5 (L : ℕ → V5) : List ℕ → ℝ
  | [a, b, c, d, e] => E5 (L a) (L b) (L c) (L d) (L e)
  | _ => 0

def Gen4 (P : ℕ → V4) (N : ℕ) : Prop := ∀ a b c d, [a, b, c, d].Nodup → (∀ x ∈ [a, b, c, d], x < N) → D (P a) (P b) (P c) (P d) ≠ 0
def Gen5 (P : ℕ → V4) (h : ℕ → ℝ) (N : ℕ) : Prop := ∀ a b c d e, [a, b, c, d, e].Nodup → (∀ x ∈ [a, b, c, d, e], x < N) →
  E5 (lift (P a) (h a)) (lift (P b) (h b)) (lift (P c) (h c)) (lift (P d) (h d)) (lift (P e) (h e)) ≠ 0

/-- the members `ms` (lists of points) have the common heights `h` -/
def Heights (P : ℕ → V4) (ms : List (List ℕ)) (h : ℕ → ℝ) : Prop :=
  ∀ t ∈ ms, ∃ y : V4, (∀ p ∈ t, ∑ i, y i * P p i = h p) ∧ ∀ t' ∈ ms, ∀ p ∈ t', p ∉ t → ∑ i, y i * P p i < h p

lemma Heights.sub {P : ℕ → V4} {ms ms' : List (List ℕ)} {h : ℕ → ℝ} (H : Heights P ms h) (hs : ∀ t ∈ ms', t ∈ ms) : Heights P ms' h :=
  fun t ht => let ⟨y, h1, h2⟩ := H t (hs t ht); ⟨y, h1, fun t' ht' => h2 t' (hs t' ht')⟩

lemma d4_swap (P : ℕ → V4) (pre post : List ℕ) (a b : ℕ) : d4 P (pre ++ a :: b :: post) = - d4 P (pre ++ b :: a :: post) := by
  rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, pre⟩⟩⟩
  · rcases post with _ | ⟨u, _ | ⟨v, _ | ⟨w, post⟩⟩⟩ <;> simp [d4, D_swap12 (P b) (P a)]
  · rcases post with _ | ⟨u, _ | ⟨v, post⟩⟩ <;> simp [d4, D_swap23 _ (P b) (P a)]
  · rcases post with _ | ⟨u, post⟩ <;> simp [d4, D_swap34 _ _ (P b) (P a)]
  · cases pre <;> simp [d4]

lemma d5_swap (P : ℕ → V5) (pre post : List ℕ) (a b : ℕ) : d5 P (pre ++ a :: b :: post) = - d5 P (pre ++ b :: a :: post) := by
  rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, pre⟩⟩⟩⟩
  · rcases post with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨w', post⟩⟩⟩⟩ <;> simp [d5, E5_sw1 (P b) (P a)]
  · rcases post with _ | ⟨u, _ | ⟨v, _ | ⟨w, post⟩⟩⟩ <;> simp [d5, E5_sw2 _ (P b) (P a)]
  · rcases post with _ | ⟨u, _ | ⟨v, post⟩⟩ <;> simp [d5, E5_sw3 _ _ (P b) (P a)]
  · rcases post with _ | ⟨u, post⟩ <;> simp [d5, E5_sw4 _ _ _ (P b) (P a)]
  · cases pre <;> simp [d5]

lemma ins_sw {f : List ℕ → ℝ} (sw : ∀ pre post a b, f (pre ++ a :: b :: post) = - f (pre ++ b :: a :: post)) (a : ℕ) (l pre : List ℕ) :
    f (pre ++ a :: l) = sg (insS a l).2 * f (pre ++ (insS a l).1) := by
  induction l generalizing pre with
  | nil => simp [insS, sg]
  | cons b l ih =>
    unfold insS
    cases Nat.blt b a with
    | false => simp [sg]
    | true =>
      have := ih (pre ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [sg_not]
      rw [sw, this]; ring

lemma srt_sw {f : List ℕ → ℝ} (sw : ∀ pre post a b, f (pre ++ a :: b :: post) = - f (pre ++ b :: a :: post)) (l pre : List ℕ) :
    f (pre ++ l) = sg (srtS l).2 * f (pre ++ (srtS l).1) := by
  induction l generalizing pre with
  | nil => simp [srtS, sg]
  | cons a l ih =>
    have h1 := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at h1
    unfold srtS
    simp only []
    rw [h1, ins_sw sw, Shapes.P707.sg_beq]; ring

/-- it is enough to know "not 0" for increasing lists -/
lemma Chi.mk' {f : List ℕ → ℝ} {r N : ℕ} (sw : ∀ pre post a b, f (pre ++ a :: b :: post) = - f (pre ++ b :: a :: post))
    (ne : ∀ l : List ℕ, l.Pairwise (· < ·) → l.length = r → (∀ x ∈ l, x < N) → f l ≠ 0)
    (gp : ∀ (A : List ℕ) a b c d, A.length + 2 = r →
      f (A ++ [a, b]) * f (A ++ [c, d]) - f (A ++ [a, c]) * f (A ++ [b, d]) + f (A ++ [a, d]) * f (A ++ [b, c]) = 0) : Chi f r N where
  swap := sw
  gp := gp
  ne l h1 h2 h3 := by
    obtain ⟨s1, s2, s3⟩ := srtS_all h1
    have e := srt_sw sw l []
    simp only [List.nil_append] at e
    rw [e]
    exact mul_ne_zero (by cases (srtS l).2 <;> simp [sg]) (ne _ s1 (s3.trans h2) fun x hx => h3 x ((s2 x).mp hx))

lemma chi4 {P : ℕ → V4} {N : ℕ} (G : Gen4 P N) : Chi (d4 P) 4 N where
  swap pre post a b := d4_swap P pre post a b
  ne l h1 h2 h3 := by
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, l = [a, b, c, d] := by
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h2
      exact ⟨a, b, c, d, rfl⟩
    exact G a b c d h1 h3
  gp A a b c d h := by
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp (by omega : A.length = 2)
    exact GP (P u) (P v) (P a) (P b) (P c) (P d)

lemma ph_get {l : List ℕ} {i : ℕ} (h : i < l.length) : ph l i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih (i := i) (by simpa using h)

lemma ph_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : ph l i ∈ l := by rw [ph_get h]; exact List.getElem_mem _
lemma ph_inj {l : List ℕ} (n : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (e : ph l i = ph l j) : i = j := by
  rw [ph_get hi, ph_get hj] at e; exact (List.Nodup.getElem_inj_iff n).mp e

/-- the entries of a rule are in order -/
def Rule.wf (R : Rule) : Bool := R.ms.all (fun t => t.all fun i => Nat.blt i R.n) && ((List.range R.n).all fun i => R.ms.any fun t => decide (i ∈ t)) &&
  R.row.all fun q => Nat.beq q.1.length 4 && q.1.all fun i => Nat.blt i R.n

lemma sgsq (z : Bool) : sg z * sg z = 1 := by cases z <;> simp [sg]

/-- **A sign rule holds for real triangles.** `φ` = the points put for the corner names of the rule. If the members of the rule have common heights
and everything is in general position, the signs of the row are not all as in the rule (`z = true`) and not all reversed (`z = false`). -/
theorem rule_true {R : Rule} {k : Cert RTag} (hk : k.ok (.u [] true) (rgen R) (rok R) = true) (hw : R.wf = true)
    {P : ℕ → V4} {N : ℕ} {ms : List (List ℕ)} {h : ℕ → ℝ} (H : Heights P ms h) (G4 : Gen4 P N) (G5 : Gen5 P h N)
    {φ : List ℕ} (nd : φ.Nodup) (hl : φ.length = R.n) (hN : ∀ x ∈ φ, x < N)
    (hm : ∀ t ∈ R.ms, ∃ m ∈ ms, ∀ x, x ∈ t.map (ph φ) ↔ x ∈ m) (z : Bool)
    (hr : ∀ q ∈ R.row, Sgn (d4 P (q.1.map (ph φ))) (q.2 == z)) : False := by
  simp only [Rule.wf, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, List.any_eq_true, decide_eq_true_eq, List.mem_range] at hw
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  set L : ℕ → V5 := fun i => if i < R.n then lift (P (ph φ i)) (h (ph φ i)) else eV with hL
  have Ln : L R.n = eV := by simp [hL]
  have Li : ∀ i < R.n, L i = lift (P (ph φ i)) (h (ph φ i)) := fun i hi => by simp [hL, hi]
  have lt : ∀ i < R.n, ph φ i < N := fun i hi => hN _ (ph_mem (hl ▸ hi))
  have inj : ∀ i < R.n, ∀ j < R.n, i ≠ j → ph φ i ≠ ph φ j := fun i hi j hj hn e => hn (ph_inj nd (hl ▸ hi) (hl ▸ hj) e)
  have H5 : Chi (fun l => sg z * d5 L l) 5 (R.n + 1) := by
    refine Chi.mk' (fun pre post a b => ?_) (fun l h1 h2 h3 => ?_) fun A a b c d hA => ?_
    · show sg z * d5 L _ = - (sg z * d5 L _)
      rw [d5_swap]; ring
    · obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, l = [a, b, c, d, e] := by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, l⟩⟩⟩⟩⟩⟩ <;> simp at h2
        exact ⟨a, b, c, d, e, rfl⟩
      refine mul_ne_zero (by cases z <;> simp [sg]) ?_
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at h1 h3
      obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h1
      have hd : d < R.n := by omega
      have ha : a < R.n := by omega
      have hb : b < R.n := by omega
      have hc : c < R.n := by omega
      show E5 (L a) (L b) (L c) (L d) (L e) ≠ 0
      rw [Li a ha, Li b hb, Li c hc, Li d hd]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h3.2.2.2.2 with he | he
      · rw [Li e he]
        refine G5 _ _ _ _ _ ?_ (by simp; exact ⟨lt a ha, lt b hb, lt c hc, lt d hd, lt e he⟩)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨inj a ha b hb ab.ne, inj a ha c hc ac.ne, inj a ha d hd ad.ne, inj a ha e he ae.ne⟩, ⟨inj b hb c hc bc.ne, inj b hb d hd bd.ne, inj b hb e he be.ne⟩,
          ⟨inj c hc d hd cd.ne, inj c hc e he ce.ne⟩, inj d hd e he de.ne⟩
      · rw [he, Ln, E5_eV]
        refine G4 _ _ _ _ ?_ (by simp; exact ⟨lt a ha, lt b hb, lt c hc, lt d hd⟩)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨inj a ha b hb ab.ne, inj a ha c hc ac.ne, inj a ha d hd ad.ne⟩, ⟨inj b hb c hc bc.ne, inj b hb d hd bd.ne⟩, inj c hc d hd cd.ne⟩
    · obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp (by omega : A.length = 3)
      have := GP5 (L u) (L v) (L w) (L a) (L b) (L c) (L d)
      show sg z * E5 _ _ _ _ _ * (sg z * E5 _ _ _ _ _) - sg z * E5 _ _ _ _ _ * (sg z * E5 _ _ _ _ _) + sg z * E5 _ _ _ _ _ * (sg z * E5 _ _ _ _ _) = 0
      linear_combination sg z ^ 2 * this
  refine Rule.sound hk H5 (fun t ht x y w s hx s1 s2 s3 => ?_) fun q b hq => ?_
  · -- the half-space condition
    have t3 : t.length = 3 := by
      by_contra hn
      have : d5 L (t ++ [x, y]) = 0 := by
        rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> first | (exfalso; exact hn rfl) | rfl | (rcases t with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl)
      simp [Sgn, this] at s1
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp t3
    obtain ⟨m, hm1, hm2⟩ := hm _ ht
    obtain ⟨Y, y1, y2⟩ := H m hm1
    have wt := w1 _ ht
    let F : V5 := ![- Y 0, - Y 1, - Y 2, - Y 3, 1]
    have Fl : ∀ p s, ∑ i, F i * lift p s i = s - ∑ i, Y i * p i := fun p s => by
      simp [F, lift, Fin.sum_univ_five, Fin.sum_univ_four]; ring
    have Fe : ∑ i, F i * eV i = 1 := by simp [F, eV, Fin.sum_univ_five]
    have on : ∀ i ∈ [a, b, c], ∑ j, F j * L i j = 0 := fun i hi => by
      rw [Li i (wt i hi), Fl, y1 _ ((hm2 _).mp (List.mem_map_of_mem hi)), sub_self]
    have off : ∀ i ∈ [x, y, w], 0 < ∑ j, F j * L i j := fun i hi => by
      obtain ⟨i1, i2⟩ := hx i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp i1 with i1 | rfl
      · rw [Li i i1, Fl, sub_pos]
        obtain ⟨t', ht', hi'⟩ := w2 i i1
        obtain ⟨m', hm1', hm2'⟩ := hm _ ht'
        refine y2 m' hm1' _ ((hm2' _).mp (List.mem_map_of_mem hi')) fun hh => ?_
        obtain ⟨j, hj, e⟩ := List.mem_map.mp ((hm2 _).mpr hh)
        have := ph_inj nd (hl ▸ wt j hj) (hl ▸ i1) e
        exact i2 (this ▸ hj)
      · rw [Ln, Fe]; norm_num
    refine side F (on a (by simp)) (on b (by simp)) (on c (by simp)) (off x (by simp)) (off y (by simp)) (off w (by simp)) (s := sg s * sg z) ?_ ?_ ?_
    · have : 0 < sg s * (sg z * E5 (L a) (L b) (L c) (L x) (L y)) := s1
      linarith
    · have : 0 < sg s * (sg z * E5 (L a) (L b) (L c) (L y) (L w)) := s2
      linarith
    · have : 0 < sg s * (sg z * E5 (L a) (L b) (L c) (L w) (L x)) := s3
      linarith
  · -- the row
    obtain ⟨q4, qn⟩ := w3 _ hq
    have q4 := Nat.eq_of_beq_eq_true q4
    have h1 := hr _ hq
    dsimp only at h1 q4 qn
    obtain ⟨a, b', c, d, rfl⟩ : ∃ a b c d, q = [a, b, c, d] := by
      rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at q4
      exact ⟨a, b, c, d, rfl⟩
    have e : d5 L ([a, b', c, d] ++ [R.n]) = d4 P ([a, b', c, d].map (ph φ)) := by
      show E5 (L a) (L b') (L c) (L d) (L R.n) = D _ _ _ _
      rw [Ln, Li a (qn a (by simp)), Li b' (qn b' (by simp)), Li c (qn c (by simp)), Li d (qn d (by simp)), E5_eV]
    show Sgn (sg z * d5 L ([a, b', c, d] ++ [R.n])) b
    rw [e, sgn_mul]
    rwa [Bool.beq_comm] at h1

/-- all sixteen rules hold for real triangles -/
theorem rules_true {R : Rule} (hR : R ∈ rulesL) {P : ℕ → V4} {N : ℕ} {ms : List (List ℕ)} {h : ℕ → ℝ} (H : Heights P ms h) (G4 : Gen4 P N) (G5 : Gen5 P h N)
    {φ : List ℕ} (nd : φ.Nodup) (hl : φ.length = R.n) (hN : ∀ x ∈ φ, x < N)
    (hm : ∀ t ∈ R.ms, ∃ m ∈ ms, ∀ x, x ∈ t.map (ph φ) ↔ x ∈ m) (z : Bool)
    (hr : ∀ q ∈ R.row, Sgn (d4 P (q.1.map (ph φ))) (q.2 == z)) : False := by
  simp only [rulesL, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rule_true C0_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C1_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C2_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C3_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C4_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C5_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C6_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C7_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C8_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C9_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C10_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C11_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C12_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C13_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr,
    rule_true C14_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr, rule_true C15_ok (by decide +kernel) H G4 G5 nd hl hN hm z hr]

end Shapes.Grid
#print axioms Shapes.Grid.rules_true
