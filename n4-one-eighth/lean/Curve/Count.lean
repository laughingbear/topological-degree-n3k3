import Curve.Runs

/-!
# Theorem 4 for a configuration in general position
-/
open Finset
namespace Shapes.Curve
variable {P Q X R : Type} [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype R] [Nonempty R] {K : Conf P Q X}

/-- `i` alone is smallest at `v` -/
def Alone (p : R → Aff) (i : R) (v : ℝ × ℝ) : Prop := ∀ k, k ≠ i → ev (p i) v < ev (p k) v

lemma Alone.le {p : R → Aff} {i : R} {v : ℝ × ℝ} (h : Alone p i v) (k : R) : ev (p i) v ≤ ev (p k) v := by
  by_cases hk : k = i
  · rw [hk]
  · exact (h k hk).le

lemma ev_cont (p : Aff) : Continuous (ev p) := by unfold ev; fun_prop

/-- **a change of the smallest function along a path passes a wall** (no three of them smallest on the path) -/
lemma cross {p : R → Aff} (inj : Function.Injective fun i => (p i).1) {c : ℝ → ℝ × ℝ} (hc : Continuous c)
    (h3 : ∀ s, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ (ev (p i) (c s) = fm p (c s) ∧ ev (p j) (c s) = fm p (c s) ∧ ev (p k) (c s) = fm p (c s)))
    {i j : R} (hij : i ≠ j) {r u : ℝ} (hru : r < u) (hi : Alone p i (c r)) (hj : Alone p j (c u)) :
    ∃ s w, r < s ∧ s < u ∧ Wall p w ∧ Tie p w (c s) := by
  have cont : ∀ k, Continuous fun s => ev (p k) (c s) := fun k => (ev_cont (p k)).comp hc
  let A : Set ℝ := Set.Icc r u ∩ ⋂ l, {s | ev (p i) (c s) ≤ ev (p l) (c s)}
  have cA : IsCompact A := isCompact_Icc.inter_right (isClosed_iInter fun l => isClosed_le (cont i) (cont l))
  have mA : ∀ s, s ∈ A ↔ (r ≤ s ∧ s ≤ u) ∧ ∀ l, ev (p i) (c s) ≤ ev (p l) (c s) := fun s => by simp [A]
  obtain ⟨s, hs, hmax⟩ := cA.exists_isGreatest ⟨r, (mA r).mpr ⟨⟨le_rfl, hru.le⟩, hi.le⟩⟩
  obtain ⟨⟨s1, s2⟩, s3⟩ := (mA s).mp hs
  have su : s < u := lt_of_le_of_ne s2 fun h => by have := s3 j; rw [h] at this; exact absurd (hj i hij) (not_lt.mpr this)
  have ex : ∃ k, k ≠ i ∧ ev (p i) (c s) = ev (p k) (c s) := by
    by_contra hn
    push Not at hn
    have st : ∀ l, l ≠ i → ev (p i) (c s) < ev (p l) (c s) := fun l hl => lt_of_le_of_ne (s3 l) (hn l hl)
    have ev1 : ∀ᶠ y in nhds s, ∀ l, l ≠ i → ev (p i) (c y) < ev (p l) (c y) := by
      rw [Filter.eventually_all]
      intro l
      by_cases hl : l = i
      · exact Filter.Eventually.of_forall fun _ h => absurd hl h
      · exact ((cont i).continuousAt.eventually_lt (cont l).continuousAt (st l hl)).mono fun _ h _ => h
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.mp ev1
    have m0 : 0 < min (e / 2) (u - s) := lt_min (by linarith) (by linarith)
    have m1 := min_le_left (e / 2) (u - s)
    have m2 := min_le_right (e / 2) (u - s)
    have := hb (y := s + min (e / 2) (u - s)) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos m0]; linarith)
    have : s + min (e / 2) (u - s) ∈ A := (mA _).mpr ⟨⟨by linarith, by linarith⟩, Alone.le (i := i) this⟩
    have := hmax this
    linarith
  obtain ⟨k, ki, ek⟩ := ex
  have f1 : ev (p i) (c s) = fm p (c s) := fm_eq s3
  have f2 : ev (p k) (c s) = fm p (c s) := ek ▸ f1
  have sr : r < s := lt_of_le_of_ne s1 fun h => by have := hi k ki; rw [h, ek] at this; exact lt_irrefl _ this
  have st : ∀ l, l ≠ i → l ≠ k → fm p (c s) < ev (p l) (c s) := fun l li lk =>
    lt_of_le_of_ne (fm_le p _ l) fun h => h3 s i k l ki.symm li.symm lk.symm ⟨f1, f2, h.symm⟩
  rcases lt_or_gt_of_ne (fun h => ki (inj h) : (p k).1 ≠ (p i).1) with l | l
  · exact ⟨s, (k, i), sr, su, ⟨l, c s, ek.symm, fun m a b => by rw [f2]; exact st m b a⟩, f2, f1⟩
  · exact ⟨s, (i, k), sr, su, ⟨l, c s, ek, fun m a b => by rw [f1]; exact st m a b⟩, f1, f2⟩

lemma FF_strict (S : Sg K) (x : X) {a b s : ℝ} (h : a < b) : FF K x (a, s) < FF K x (b, s) := by
  obtain ⟨w, hw⟩ := FF_ex K x (b, s)
  have h1 := FF_le K x (a, s) w
  have h2 := mul_lt_mul_of_pos_left h (S.p1 w.1)
  have h3 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (S.q1 w.2)) (K.tpos x)
  rw [hw]
  simp only [ev] at *
  linarith

lemma FF_conc (K : Conf P Q X) (x : X) (α β : ℝ) {r s u : ℝ} (h1 : r ≤ s) (h2 : s ≤ u) :
    (u - s) * FF K x (pt α β r) + (s - r) * FF K x (pt α β u) ≤ (u - r) * FF K x (pt α β s) := by
  have a := fm_conc K.p α β h1 h2
  have b := mul_le_mul_of_nonneg_left (fm_conc K.q α β h1 h2) (K.tpos x).le
  unfold FF
  nlinarith

/-- an arc of one hub meets a wall at most twice, if one function alone is smallest in between -/
lemma twice (S : Sg K) {x : X} {p : R → Aff} {w : R × R} (hw : (p w.1).1 < (p w.2).1) {i : R} {a b c d : ℝ} (o1 : a < b) (o2 : b < c) (o3 : c < d)
    (Sa : Str K x a) (Sb : Str K x b) (Sc : Str K x c) (Sd : Str K x d) (A : Tie p w (GG K a)) (C : Tie p w (GG K c)) (D : Tie p w (GG K d))
    (hi : Alone p i (GG K b)) : False := by
  obtain ⟨α, β, l⟩ := line_of hw
  have L : ∀ {a}, Tie p w (GG K a) → GG K a = pt α β a := fun h => l _ (h.1.trans h.2.symm)
  have za := Sa.1; have zc := Sc.1; have zd := Sd.1
  rw [L A] at za; rw [L C] at zc; rw [L D] at zd
  have e1 := FF_conc K x α β o1.le o2.le
  have e2 := FF_conc K x α β o2.le o3.le
  rw [za, zc] at e1
  rw [zc, zd] at e2
  have z : FF K x (pt α β b) = 0 := by
    apply le_antisymm
    · by_contra hh; push Not at hh
      have := mul_pos (sub_pos.mpr o3) hh; linarith
    · by_contra hh; push Not at hh
      have := mul_neg_of_pos_of_neg (sub_pos.mpr (o1.trans o2)) hh; linarith
  have g : GG K b = pt α β b := by
    have zb := Sb.1
    refine Prod.ext ?_ rfl
    show gam K b = α * b + β
    rcases lt_trichotomy (gam K b) (α * b + β) with h | h | h
    · have := FF_strict S x (s := b) h
      unfold GG at zb; unfold pt at z; linarith
    · exact h
    · have := FF_strict S x (s := b) h
      unfold GG at zb; unfold pt at z; linarith
  have T : ∀ k, ev (p k) (GG K a) = fm p (GG K a) → ev (p k) (GG K c) = fm p (GG K c) → ev (p k) (GG K b) = fm p (GG K b) := fun k h1 h2 => by
    refine le_antisymm ?_ (fm_le p _ k)
    have := fm_conc p α β o1.le o2.le
    rw [L A] at h1; rw [L C] at h2; rw [g]
    rw [← h1, ← h2] at this
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr (o1.trans o2))
    refine le_trans (le_of_eq ?_) this
    simp only [ev_pt]; ring
  have t1 := T w.1 A.1 C.1
  have t2 := T w.2 A.2 C.2
  have U : ∀ k, ev (p k) (GG K b) = fm p (GG K b) → k = i := fun k h => by
    by_contra hk
    have := hi k hk
    have := fm_le p (GG K b) i
    linarith
  have := (U _ t1).trans (U _ t2).symm
  rw [this] at hw; exact lt_irrefl _ hw

/-- **the walls crossed on a stretch with `k + 1` different smallest functions: at least `k/2`** -/
lemma walls_on (S : Sg K) {x : X} {p : R → Aff} (inj : Function.Injective fun i => (p i).1)
    (h3 : ∀ s, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ (ev (p i) (GG K s) = fm p (GG K s) ∧ ev (p j) (GG K s) = fm p (GG K s) ∧ ev (p k) (GG K s) = fm p (GG K s)))
    (k : ℕ) (H : ℕ → ℝ) (l : ℕ → R) (hH : ∀ n < k, H n < H (n + 1)) (hl : ∀ n < k, l n ≠ l (n + 1)) (hA : ∀ n ≤ k, Alone p (l n) (GG K (H n)))
    (hS : ∀ n ≤ k, Str K x (H n)) :
    ∃ F : Finset (R × R), k ≤ 2 * F.card ∧ ∀ w ∈ F, Wall p w ∧ ∃ a, H 0 < a ∧ a < H k ∧ Tie p w (GG K a) := by
  classical
  have hw := fun n (hn : n < k) => cross inj (GG_cont K) h3 (hl n hn) (hH n hn) (hA n hn.le) (hA (n + 1) hn)
  have mono' : ∀ m n, m ≤ n → n ≤ k → H m ≤ H n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih => exact fun h => (ih (by omega)).trans (hH n (by omega)).le
  choose! s w s1 s2 s3 s4 using hw
  have sS : ∀ n < k, Str K x (s n) := fun n hn => (hS n hn.le).between S (hS (n + 1) hn) (s1 n hn).le (s2 n hn).le
  refine ⟨(range k).image w, ?_, ?_⟩
  · have := card_le_mul_card_image (f := w) (range k) 2 fun v _ => by
      by_contra hc
      push Not at hc
      obtain ⟨T, hT, c3⟩ := exists_subset_card_eq (show 3 ≤ _ from hc)
      let r := T.orderEmbOfFin c3
      have hr : ∀ n, r n < k ∧ w (r n) = v := fun n => by
        have := mem_filter.mp (hT (orderEmbOfFin_mem T c3 n)); exact ⟨mem_range.mp this.1, this.2⟩
      have l01 : r 0 < r 1 := r.strictMono (by decide)
      have l12 : r 1 < r 2 := r.strictMono (by decide)
      obtain ⟨a0, b0⟩ := hr 0
      obtain ⟨a1, b1⟩ := hr 1
      obtain ⟨a2, b2⟩ := hr 2
      have q1 := s4 _ a0; have q2 := s4 _ a1; have q3 := s4 _ a2
      rw [b0] at q1; rw [b1] at q2; rw [b2] at q3
      exact twice S (b0 ▸ (s3 _ a0).1) (s2 _ a0) ((mono' (r 0 + 1) (r 1) l01 a1.le).trans_lt (s1 _ a1))
        ((s2 _ a1).trans ((mono' (r 1 + 1) (r 2) l12 a2.le).trans_lt (s1 _ a2)))
        (sS _ a0) (hS _ a0) (sS _ a1) (sS _ a2) q1 q2 q3 (hA _ a0)
    rwa [card_range] at this
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    have hn := mem_range.mp hn
    exact ⟨s3 n hn, s n, (mono' 0 n (by omega) hn.le).trans_lt (s1 n hn), (s2 n hn).trans_le (mono' (n + 1) k hn le_rfl), s4 n hn⟩

/-- general position -/
structure Gen (K : Conf P Q X) : Prop where
  ip : Function.Injective fun i => (K.p i).1
  iq : Function.Injective fun i => (K.q i).1
  fp : NoFour K.p
  fq : NoFour K.q
  cp : ∀ s, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ (ev (K.p i) (GG K s) = fm K.p (GG K s) ∧ ev (K.p j) (GG K s) = fm K.p (GG K s) ∧ ev (K.p k) (GG K s) = fm K.p (GG K s))
  cq : ∀ s, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ (ev (K.q i) (GG K s) = fm K.q (GG K s) ∧ ev (K.q j) (GG K s) = fm K.q (GG K s) ∧ ev (K.q k) (GG K s) = fm K.q (GG K s))

open Classical in
/-- **one hub**: with `m` members there are `k ≥ (m-2)/2` and two lists of walls, the first crossed before the second -/
lemma hub (S : Sg K) (G : Gen K) (M : Finset (P × Q × X)) (hM : Family K M) (x : X) :
    ∃ (k : ℕ) (F : Finset (P × P)) (E : Finset (Q × Q)), (M.filter fun m : P × Q × X => m.2.2 = x).card ≤ 2 * k + 2 ∧ k ≤ 2 * F.card ∧ k ≤ 2 * E.card ∧
      (∀ w ∈ F, Wall K.p w) ∧ (∀ z ∈ E, Wall K.q z) ∧
      ∀ w ∈ F, ∀ z ∈ E, ∃ a b, a < b ∧ Tie K.p w (GG K a) ∧ Tie K.q z (GG K b) ∧ Str K x a ∧ Str K x b := by
  classical
  set N := M.filter fun m => m.2.2 = x with hN
  have hv : ∀ m ∈ N, ∃ s, Alone K.p m.1 (GG K s) ∧ Alone K.q m.2.1 (GG K s) ∧ Str K x s := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hm
    obtain ⟨v, a, b, c, d⟩ := hM.1 m h1
    obtain ⟨e1, e2⟩ := mem_str S (Alone.le a) (Alone.le b) c d
    refine ⟨v.2, ?_, ?_, h2 ▸ e2⟩
    · rw [← e1]; exact a
    · rw [← e1]; exact b
  choose! s sp sq ss using hv
  have single : ∀ {R : Type} [Fintype R] {p : R → Aff} {i j : R} {v}, Alone p i v → Alone p j v → i = j := fun {R _ p i j v} h h' => by
    by_contra hn
    exact lt_asymm (h j (Ne.symm hn)) (h' i hn)
  have dif : ∀ m ∈ N, ∀ m' ∈ N, m ≠ m' → m.1 ≠ m'.1 ∧ m.2.1 ≠ m'.2.1 := fun m hm m' hm' hne => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hm
    obtain ⟨h1', h2'⟩ := mem_filter.mp hm'
    obtain ⟨_, b, c⟩ := hM.2 m h1 m' h1' hne
    exact ⟨fun h => b ⟨h, h2.trans h2'.symm⟩, fun h => c ⟨h, h2.trans h2'.symm⟩⟩
  have inj : Set.InjOn s N := fun m hm m' hm' e => by
    by_contra hne
    exact (dif m hm m' hm' hne).1 (single (sp m hm) (e ▸ sp m' hm'))
  rcases N.eq_empty_or_nonempty with h0 | ⟨m0, hm0⟩
  · exact ⟨0, ∅, ∅, by rw [h0]; simp, by simp, by simp, by simp, by simp, by simp⟩
  have ci : (N.image s).card = N.card := card_image_of_injOn inj
  let r := (N.image s).orderEmbOfFin ci
  have hr : ∀ n, ∃ m ∈ N, s m = r n := fun n => mem_image.mp (orderEmbOfFin_mem _ ci n)
  choose μ μN μr using hr
  -- the members in the order of height, as a sequence
  let σ : ℕ → P × Q × X := fun n => if h : n < N.card then μ ⟨n, h⟩ else m0
  have σN : ∀ n, σ n ∈ N := fun n => by simp only [σ]; split_ifs; exacts [μN _, hm0]
  have σlt : ∀ n, n + 1 < N.card → s (σ n) < s (σ (n + 1)) := fun n h => by
    simp only [σ, dif_pos h, dif_pos (show n < N.card by omega)]
    rw [μr, μr]
    exact r.strictMono (by simp [Fin.lt_def])
  have σne : ∀ n, n + 1 < N.card → σ n ≠ σ (n + 1) := fun n h e => by have := σlt n h; rw [e] at this; exact lt_irrefl _ this
  let k := (N.card - 1) / 2
  have hk : 2 * k + 1 ≤ N.card := by have : 0 < N.card := card_pos.mpr ⟨m0, hm0⟩; simp only [k]; omega
  obtain ⟨F, F1, F2⟩ := walls_on S (x := x) G.ip G.cp k (fun n => s (σ n)) (fun n => (σ n).1) (fun n hn => σlt n (by omega))
    (fun n hn => (dif _ (σN _) _ (σN _) (σne n (by omega))).1) (fun n _ => sp _ (σN n)) (fun n _ => ss _ (σN n))
  obtain ⟨E, E1, E2⟩ := walls_on S (x := x) G.iq G.cq k (fun n => s (σ (k + n))) (fun n => (σ (k + n)).2.1) (fun n hn => σlt (k + n) (by omega))
    (fun n hn => (dif _ (σN _) _ (σN _) (σne (k + n) (by omega))).2) (fun n _ => sq _ (σN _)) (fun n _ => ss _ (σN _))
  refine ⟨k, F, E, by simp only [k]; omega, F1, E1, fun w hw => (F2 w hw).1, fun z hz => (E2 z hz).1, fun w hw z hz => ?_⟩
  obtain ⟨_, a, a1, a2, a3⟩ := F2 w hw
  obtain ⟨_, b, b1, b2, b3⟩ := E2 z hz
  exact ⟨a, b, a2.trans b1, a3, b3, (ss _ (σN 0)).between S (ss _ (σN k)) a1.le a2.le, (ss _ (σN (k + 0))).between S (ss _ (σN (k + k))) b1.le b2.le⟩

/-- **Theorem 4 in general position** -/
theorem main_gen (S : Sg K) (G : Gen K) (M : Finset (P × Q × X)) (hM : Family K M) :
    (M.card : ℝ) ≤ 2 * Fintype.card X + 27 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X) := by
  classical
  choose k F E h1 h2 h3 h4 h5 h6 using hub S G M hM
  let WP : Finset (P × P) := univ.filter fun w => Wall K.p w
  let WQ : Finset (Q × Q) := univ.filter fun w => Wall K.q w
  have cP : WP.card ≤ 3 * Fintype.card P := card_walls G.fp G.ip _ fun w hw => (mem_filter.mp hw).2
  have cQ : WQ.card ≤ 3 * Fintype.card Q := card_walls G.fq G.iq _ fun w hw => (mem_filter.mp hw).2
  -- pairs of walls against hubs
  have dc : ∑ x, (F x).card * (E x).card ≤ 45 * (Fintype.card P * Fintype.card Q) := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset X)) (t := WP ×ˢ WQ) (fun x e => e ∈ F x ×ˢ E x)
    have a : ∀ x, (F x).card * (E x).card ≤ ((WP ×ˢ WQ).bipartiteAbove (fun x e => e ∈ F x ×ˢ E x) x).card := fun x => by
      rw [← card_product]
      refine card_le_card fun e he => mem_filter.mpr ⟨?_, he⟩
      obtain ⟨q1, q2⟩ := mem_product.mp he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4 x _ q1⟩, mem_filter.mpr ⟨mem_univ _, h5 x _ q2⟩⟩
    have b : ∀ e ∈ WP ×ˢ WQ, ((univ : Finset X).bipartiteBelow (fun x e => e ∈ F x ×ˢ E x) e).card ≤ 5 := fun e he => by
      obtain ⟨q1, q2⟩ := mem_product.mp he
      refine five S (mem_filter.mp q1).2.1 (mem_filter.mp q2).2.1 _ fun x hx => ?_
      obtain ⟨r1, r2⟩ := mem_product.mp (mem_filter.mp hx).2
      exact h6 x _ r1 _ r2
    calc ∑ x, (F x).card * (E x).card ≤ _ := sum_le_sum fun x _ => a x
      _ = _ := e
      _ ≤ (WP ×ˢ WQ).card • 5 := sum_le_card_nsmul _ _ _ b
      _ ≤ 45 * (Fintype.card P * Fintype.card Q) := by
        rw [card_product, smul_eq_mul]
        have := Nat.mul_le_mul cP cQ
        nlinarith
  have sq : ∑ x, (k x : ℝ) ^ 2 ≤ 180 * (Fintype.card P * Fintype.card Q) := by
    have : ∑ x, k x ^ 2 ≤ 4 * ∑ x, (F x).card * (E x).card := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have := Nat.mul_le_mul (h2 x) (h3 x)
      nlinarith
    have : ∑ x, k x ^ 2 ≤ 180 * (Fintype.card P * Fintype.card Q) := by omega
    exact_mod_cast this
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X)) (f := fun x => (k x : ℝ))
  rw [card_univ] at cs
  set A : ℝ := Fintype.card P * Fintype.card Q * Fintype.card X with hA
  have A0 : 0 ≤ A := by positivity
  have c2 : (∑ x, (k x : ℝ)) ^ 2 ≤ 180 * A := by
    refine cs.trans ((mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _)).trans (le_of_eq ?_))
    rw [hA]; ring
  have c3 : 2 * ∑ x, (k x : ℝ) ≤ 27 * Real.sqrt A := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt A0]
    nlinarith
  have c1 : M.card ≤ ∑ x, (2 * k x + 2) := by
    rw [card_eq_sum_card_fiberwise (f := fun m => m.2.2) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
    exact sum_le_sum fun x _ => h1 x
  have c1' : (M.card : ℝ) ≤ ∑ x, (2 * (k x : ℝ) + 2) := by exact_mod_cast c1
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at c1'
  linarith

end Shapes.Curve
#print axioms Shapes.Curve.main_gen
