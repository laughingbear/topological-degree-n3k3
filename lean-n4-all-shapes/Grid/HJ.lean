import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic

/-!
# Lemma H of P926 from the Hales-Jewett theorem
-/
namespace Shapes.Grid

/-- put `t i` for the symbol `i` -/
def sub {α ι σ : Type} (W : ι → α ⊕ σ) (t : σ → Option α) : ι → Option α := fun x => Sum.elim some t (W x)

/-- T blocks: the colour depends only on which block keeps its symbol `L` (`none`), or that none does -/
lemma blocks (α : Type) [Finite α] [Nonempty α] (T : ℕ) : ∀ (κ : Type) [Finite κ], ∃ (ι : Type) (_ : Fintype ι), ∀ C : (ι → Option α) → κ,
    ∃ W : ι → α ⊕ Fin T, (∀ i, ∃ x, W x = Sum.inr i) ∧ (∀ t t' : Fin T → α, C (sub W (some ∘ t)) = C (sub W (some ∘ t'))) ∧
      ∀ i, ∀ t t' : Fin T → α, C (sub W (Function.update (some ∘ t) i none)) = C (sub W (Function.update (some ∘ t') i none)) := by
  classical
  induction T with
  | zero =>
    intro κ _
    refine ⟨Empty, inferInstance, fun C => ⟨fun x => x.elim, fun i => i.elim0, fun t t' => ?_, fun i => i.elim0⟩⟩
    congr 1; funext x; exact x.elim
  | succ T ih =>
    intro κ _
    obtain ⟨ι, _, h1⟩ := ih (κ × κ)
    haveI : Finite ((ι → Option α) → κ) := inferInstance
    obtain ⟨η, _, h2⟩ := Combinatorics.Line.exists_mono_in_high_dimension α ((ι → Option α) → κ)
    refine ⟨ι ⊕ η, inferInstance, fun C => ?_⟩
    obtain ⟨l, c', hl⟩ := h2 fun u p => C (Sum.elim p (some ∘ u))
    have hl' : ∀ p s, C (Sum.elim p (some ∘ l s)) = c' p := fun p s => congrFun (hl s) p
    obtain ⟨W, w1, w2, w3⟩ := h1 fun p => (c' p, C (Sum.elim p l.idxFun))
    let V : ι ⊕ η → α ⊕ Fin (T + 1) := Sum.elim (fun x => Sum.map id Fin.castSucc (W x)) fun x => (l.idxFun x).elim (Sum.inr (Fin.last T)) Sum.inl
    have ev : ∀ t : Fin (T + 1) → Option α, sub V t = Sum.elim (sub W (t ∘ Fin.castSucc)) fun x => (l.idxFun x).elim (t (Fin.last T)) some := by
      intro t; funext x
      rcases x with x | x
      · simp only [sub, V, Sum.elim_inl]
        cases W x <;> simp
      · simp only [sub, V, Sum.elim_inr]
        cases l.idxFun x <;> simp
    have e1 : ∀ s, (fun x => (l.idxFun x).elim (some s) some) = some ∘ l s := fun s => by
      funext x; simp only [Combinatorics.Line.apply_def, Function.comp]
      cases l.idxFun x <;> simp
    have e2 : (fun x => (l.idxFun x).elim none some) = l.idxFun := by funext x; cases l.idxFun x <;> rfl
    refine ⟨V, fun i => ?_, fun t t' => ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · obtain ⟨x, hx⟩ := l.proper
        exact ⟨Sum.inr x, by simp [V, hx]⟩
      · obtain ⟨x, hx⟩ := w1 j
        exact ⟨Sum.inl x, by simp [V, hx]⟩
    · rw [ev, ev]
      show C (Sum.elim _ fun x => (l.idxFun x).elim (some (t (Fin.last T))) some) = C (Sum.elim _ fun x => (l.idxFun x).elim (some (t' (Fin.last T))) some)
      rw [e1, e1, hl', hl']
      exact congrArg Prod.fst (w2 (t ∘ Fin.castSucc) (t' ∘ Fin.castSucc))
    · refine Fin.lastCases (fun t t' => ?_) (fun j t t' => ?_) i
      · rw [ev, ev, Function.update_self, Function.update_self, e2]
        have k : ∀ t : Fin (T + 1) → α, Function.update (some ∘ t) (Fin.last T) none ∘ Fin.castSucc = some ∘ (t ∘ Fin.castSucc) := fun t => by
          funext x; simp [Function.update_of_ne (Fin.castSucc_lt_last x).ne]
        rw [k, k]
        exact congrArg Prod.snd (w2 (t ∘ Fin.castSucc) (t' ∘ Fin.castSucc))
      · have k : ∀ t : Fin (T + 1) → α, Function.update (some ∘ t) j.castSucc none ∘ Fin.castSucc = Function.update (some ∘ (t ∘ Fin.castSucc)) j none := fun t => by
          funext x
          by_cases hx : x = j
          · subst hx; simp
          · simp [Function.update_of_ne hx, Function.update_of_ne (fun h => hx (Fin.castSucc_injective _ h) : x.castSucc ≠ j.castSucc)]
        rw [ev, ev, k, k, Function.update_of_ne (Fin.castSucc_lt_last j).ne', Function.update_of_ne (Fin.castSucc_lt_last j).ne']
        show C (Sum.elim _ fun x => (l.idxFun x).elim (some (t (Fin.last T))) some) = C (Sum.elim _ fun x => (l.idxFun x).elim (some (t' (Fin.last T))) some)
        rw [e1, e1, hl', hl']
        exact congrArg Prod.fst (w3 j (t ∘ Fin.castSucc) (t' ∘ Fin.castSucc))

/-- put `u` for `L1` (`false`) and `v` for `L2` (`true`) -/
def two {α : Type} (u v : Option α) : Bool → Option α := fun b => cond b v u

/-- **Lemma H.** For finitely many colours there is a word length `ι` such that every colouring of the words over `S ∪ {L}` has a word `W` in `L1`, `L2`
(both occur) for which all words `W(L,s)`, `W(s,L)` have one colour. -/
theorem lemmaH (α : Type) [Finite α] [Nonempty α] (κ : Type) [Finite κ] : ∃ (ι : Type) (_ : Fintype ι), ∀ C : (ι → Option α) → κ,
    ∃ W : ι → α ⊕ Bool, (∀ b, ∃ x, W x = Sum.inr b) ∧ ∃ c, ∀ s : α, C (sub W (two none (some s))) = c ∧ C (sub W (two (some s) none)) = c := by
  classical
  haveI := Fintype.ofFinite κ
  obtain ⟨ι, i1, h⟩ := blocks α (Fintype.card κ + 1) κ
  refine ⟨ι, i1, fun C => ?_⟩
  obtain ⟨W, w1, _, w3⟩ := h C
  obtain ⟨a0⟩ := ‹Nonempty α›
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => C (sub W (Function.update (some ∘ fun _ => a0) i none))) (by simp)
  let g : Fin (Fintype.card κ + 1) → α ⊕ Bool := fun k => if k = i then Sum.inr false else if k = j then Sum.inr true else Sum.inl a0
  have ev : ∀ t : Bool → Option α, sub (fun x => Sum.elim Sum.inl g (W x)) t = sub W fun k => Sum.elim some t (g k) := fun t => by
    funext x; simp only [sub]; cases W x <;> rfl
  refine ⟨fun x => Sum.elim Sum.inl g (W x), fun b => ?_, C (sub W (Function.update (some ∘ fun _ => a0) i none)), fun s => ⟨?_, ?_⟩⟩
  · cases b with
    | false => obtain ⟨x, hx⟩ := w1 i; exact ⟨x, by simp [hx, g]⟩
    | true => obtain ⟨x, hx⟩ := w1 j; exact ⟨x, by simp [hx, g, hij.symm]⟩
  · rw [ev, ← w3 i (Function.update (fun _ => a0) j s) fun _ => a0]
    congr 2; funext k
    by_cases h1 : k = i
    · subst h1; simp [g, two]
    · by_cases h2 : k = j
      · subst h2; simp [g, two, h1]
      · simp [g, h1, h2]
  · refine Eq.trans ?_ e.symm
    rw [ev]; rw [← w3 j (Function.update (fun _ => a0) i s) fun _ => a0]
    congr 2; funext k
    by_cases h1 : k = i
    · subst h1; simp [g, two, hij]
    · by_cases h2 : k = j
      · subst h2; simp [g, two, h1]
      · simp [g, h1, h2]

end Shapes.Grid
#print axioms Shapes.Grid.lemmaH
