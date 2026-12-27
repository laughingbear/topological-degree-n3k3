import BelowSixth.Sign4

/-!
# P707, section 6: the sign model, part 5: clauses with tags, and a checker for refutations
A certificate gives for each clause its origin (`Tag`); Lean writes the clause itself, so no clause can be used that
is not one of (V), (G1), (G2), (G3), a listed fact, a listed kind, or rules (i) to (iii).
`refute`: a certificate that passes the check contradicts the real shape.
-/
open Finset TwoPolygons
set_option maxRecDepth 8000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N n : ℕ} {E : ℕ → Prop} {ω : ℝ}

def ts6 : List (List ℕ × ℕ × ℕ × ℕ × ℕ) := [([0, 1],2,3,4,5),([0, 2],1,3,4,5),([0, 3],1,2,4,5),([0, 4],1,2,3,5),([0, 5],1,2,3,4),([1, 2],0,3,4,5),([1, 3],0,2,4,5),([1, 4],0,2,3,5),([1, 5],0,2,3,4),([2, 3],0,1,4,5),([2, 4],0,1,3,5),([2, 5],0,1,3,4),([3, 4],0,1,2,5),([3, 5],0,1,2,4),([4, 5],0,1,2,3)]
def ts7 : List (List ℕ × ℕ × ℕ × ℕ × ℕ) := [([0, 1, 2],3,4,5,6),([0, 1, 3],2,4,5,6),([0, 1, 4],2,3,5,6),([0, 1, 5],2,3,4,6),([0, 1, 6],2,3,4,5),([0, 2, 3],1,4,5,6),([0, 2, 4],1,3,5,6),([0, 2, 5],1,3,4,6),([0, 2, 6],1,3,4,5),([0, 3, 4],1,2,5,6),([0, 3, 5],1,2,4,6),([0, 3, 6],1,2,4,5),([0, 4, 5],1,2,3,6),([0, 4, 6],1,2,3,5),([0, 5, 6],1,2,3,4),([1, 2, 3],0,4,5,6),([1, 2, 4],0,3,5,6),([1, 2, 5],0,3,4,6),([1, 2, 6],0,3,4,5),([1, 3, 4],0,2,5,6),([1, 3, 5],0,2,4,6),([1, 3, 6],0,2,4,5),([1, 4, 5],0,2,3,6),([1, 4, 6],0,2,3,5),([1, 5, 6],0,2,3,4),([2, 3, 4],0,1,5,6),([2, 3, 5],0,1,4,6),([2, 3, 6],0,1,4,5),([2, 4, 5],0,1,3,6),([2, 4, 6],0,1,3,5),([2, 5, 6],0,1,3,4),([3, 4, 5],0,1,2,6),([3, 4, 6],0,1,2,5),([3, 5, 6],0,1,2,4),([4, 5, 6],0,1,2,3)]
/-- the tables of the three-term relations, written out -/
def tab6 : List (List (List ℕ × Bool)) := [[([0, 1, 2, 3],true),([0, 1, 4, 5],true),([0, 1, 2, 4],true),([0, 1, 3, 5],true),([0, 1, 2, 5],true),([0, 1, 3, 4],true)],
 [([0, 1, 2, 3],false),([0, 2, 4, 5],true),([0, 1, 2, 4],false),([0, 2, 3, 5],true),([0, 1, 2, 5],false),([0, 2, 3, 4],true)],
 [([0, 1, 2, 3],true),([0, 3, 4, 5],true),([0, 1, 3, 4],false),([0, 2, 3, 5],false),([0, 1, 3, 5],false),([0, 2, 3, 4],false)],
 [([0, 1, 2, 4],true),([0, 3, 4, 5],false),([0, 1, 3, 4],true),([0, 2, 4, 5],false),([0, 1, 4, 5],false),([0, 2, 3, 4],true)],
 [([0, 1, 2, 5],true),([0, 3, 4, 5],true),([0, 1, 3, 5],true),([0, 2, 4, 5],true),([0, 1, 4, 5],true),([0, 2, 3, 5],true)],
 [([0, 1, 2, 3],true),([1, 2, 4, 5],true),([0, 1, 2, 4],true),([1, 2, 3, 5],true),([0, 1, 2, 5],true),([1, 2, 3, 4],true)],
 [([0, 1, 2, 3],false),([1, 3, 4, 5],true),([0, 1, 3, 4],true),([1, 2, 3, 5],false),([0, 1, 3, 5],true),([1, 2, 3, 4],false)],
 [([0, 1, 2, 4],false),([1, 3, 4, 5],false),([0, 1, 3, 4],false),([1, 2, 4, 5],false),([0, 1, 4, 5],true),([1, 2, 3, 4],true)],
 [([0, 1, 2, 5],false),([1, 3, 4, 5],true),([0, 1, 3, 5],false),([1, 2, 4, 5],true),([0, 1, 4, 5],false),([1, 2, 3, 5],true)],
 [([0, 1, 2, 3],true),([2, 3, 4, 5],true),([0, 2, 3, 4],true),([1, 2, 3, 5],true),([0, 2, 3, 5],true),([1, 2, 3, 4],true)],
 [([0, 1, 2, 4],true),([2, 3, 4, 5],false),([0, 2, 3, 4],false),([1, 2, 4, 5],true),([0, 2, 4, 5],true),([1, 2, 3, 4],false)],
 [([0, 1, 2, 5],true),([2, 3, 4, 5],true),([0, 2, 3, 5],false),([1, 2, 4, 5],false),([0, 2, 4, 5],false),([1, 2, 3, 5],false)],
 [([0, 1, 3, 4],true),([2, 3, 4, 5],true),([0, 2, 3, 4],true),([1, 3, 4, 5],true),([0, 3, 4, 5],true),([1, 2, 3, 4],true)],
 [([0, 1, 3, 5],true),([2, 3, 4, 5],false),([0, 2, 3, 5],true),([1, 3, 4, 5],false),([0, 3, 4, 5],false),([1, 2, 3, 5],true)],
 [([0, 1, 4, 5],true),([2, 3, 4, 5],true),([0, 2, 4, 5],true),([1, 3, 4, 5],true),([0, 3, 4, 5],true),([1, 2, 4, 5],true)]]
def tab7 : List (List (List ℕ × Bool)) := [[([0, 1, 2, 3, 4],true),([0, 1, 2, 5, 6],true),([0, 1, 2, 3, 5],true),([0, 1, 2, 4, 6],true),([0, 1, 2, 3, 6],true),([0, 1, 2, 4, 5],true)],
 [([0, 1, 2, 3, 4],false),([0, 1, 3, 5, 6],true),([0, 1, 2, 3, 5],false),([0, 1, 3, 4, 6],true),([0, 1, 2, 3, 6],false),([0, 1, 3, 4, 5],true)],
 [([0, 1, 2, 3, 4],true),([0, 1, 4, 5, 6],true),([0, 1, 2, 4, 5],false),([0, 1, 3, 4, 6],false),([0, 1, 2, 4, 6],false),([0, 1, 3, 4, 5],false)],
 [([0, 1, 2, 3, 5],true),([0, 1, 4, 5, 6],false),([0, 1, 2, 4, 5],true),([0, 1, 3, 5, 6],false),([0, 1, 2, 5, 6],false),([0, 1, 3, 4, 5],true)],
 [([0, 1, 2, 3, 6],true),([0, 1, 4, 5, 6],true),([0, 1, 2, 4, 6],true),([0, 1, 3, 5, 6],true),([0, 1, 2, 5, 6],true),([0, 1, 3, 4, 6],true)],
 [([0, 1, 2, 3, 4],true),([0, 2, 3, 5, 6],true),([0, 1, 2, 3, 5],true),([0, 2, 3, 4, 6],true),([0, 1, 2, 3, 6],true),([0, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 4],false),([0, 2, 4, 5, 6],true),([0, 1, 2, 4, 5],true),([0, 2, 3, 4, 6],false),([0, 1, 2, 4, 6],true),([0, 2, 3, 4, 5],false)],
 [([0, 1, 2, 3, 5],false),([0, 2, 4, 5, 6],false),([0, 1, 2, 4, 5],false),([0, 2, 3, 5, 6],false),([0, 1, 2, 5, 6],true),([0, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 6],false),([0, 2, 4, 5, 6],true),([0, 1, 2, 4, 6],false),([0, 2, 3, 5, 6],true),([0, 1, 2, 5, 6],false),([0, 2, 3, 4, 6],true)],
 [([0, 1, 2, 3, 4],true),([0, 3, 4, 5, 6],true),([0, 1, 3, 4, 5],true),([0, 2, 3, 4, 6],true),([0, 1, 3, 4, 6],true),([0, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 5],true),([0, 3, 4, 5, 6],false),([0, 1, 3, 4, 5],false),([0, 2, 3, 5, 6],true),([0, 1, 3, 5, 6],true),([0, 2, 3, 4, 5],false)],
 [([0, 1, 2, 3, 6],true),([0, 3, 4, 5, 6],true),([0, 1, 3, 4, 6],false),([0, 2, 3, 5, 6],false),([0, 1, 3, 5, 6],false),([0, 2, 3, 4, 6],false)],
 [([0, 1, 2, 4, 5],true),([0, 3, 4, 5, 6],true),([0, 1, 3, 4, 5],true),([0, 2, 4, 5, 6],true),([0, 1, 4, 5, 6],true),([0, 2, 3, 4, 5],true)],
 [([0, 1, 2, 4, 6],true),([0, 3, 4, 5, 6],false),([0, 1, 3, 4, 6],true),([0, 2, 4, 5, 6],false),([0, 1, 4, 5, 6],false),([0, 2, 3, 4, 6],true)],
 [([0, 1, 2, 5, 6],true),([0, 3, 4, 5, 6],true),([0, 1, 3, 5, 6],true),([0, 2, 4, 5, 6],true),([0, 1, 4, 5, 6],true),([0, 2, 3, 5, 6],true)],
 [([0, 1, 2, 3, 4],false),([1, 2, 3, 5, 6],true),([0, 1, 2, 3, 5],false),([1, 2, 3, 4, 6],true),([0, 1, 2, 3, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 4],true),([1, 2, 4, 5, 6],true),([0, 1, 2, 4, 5],false),([1, 2, 3, 4, 6],false),([0, 1, 2, 4, 6],false),([1, 2, 3, 4, 5],false)],
 [([0, 1, 2, 3, 5],true),([1, 2, 4, 5, 6],false),([0, 1, 2, 4, 5],true),([1, 2, 3, 5, 6],false),([0, 1, 2, 5, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 6],true),([1, 2, 4, 5, 6],true),([0, 1, 2, 4, 6],true),([1, 2, 3, 5, 6],true),([0, 1, 2, 5, 6],true),([1, 2, 3, 4, 6],true)],
 [([0, 1, 2, 3, 4],false),([1, 3, 4, 5, 6],true),([0, 1, 3, 4, 5],false),([1, 2, 3, 4, 6],true),([0, 1, 3, 4, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 5],false),([1, 3, 4, 5, 6],false),([0, 1, 3, 4, 5],true),([1, 2, 3, 5, 6],true),([0, 1, 3, 5, 6],false),([1, 2, 3, 4, 5],false)],
 [([0, 1, 2, 3, 6],false),([1, 3, 4, 5, 6],true),([0, 1, 3, 4, 6],true),([1, 2, 3, 5, 6],false),([0, 1, 3, 5, 6],true),([1, 2, 3, 4, 6],false)],
 [([0, 1, 2, 4, 5],false),([1, 3, 4, 5, 6],true),([0, 1, 3, 4, 5],false),([1, 2, 4, 5, 6],true),([0, 1, 4, 5, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 2, 4, 6],false),([1, 3, 4, 5, 6],false),([0, 1, 3, 4, 6],false),([1, 2, 4, 5, 6],false),([0, 1, 4, 5, 6],true),([1, 2, 3, 4, 6],true)],
 [([0, 1, 2, 5, 6],false),([1, 3, 4, 5, 6],true),([0, 1, 3, 5, 6],false),([1, 2, 4, 5, 6],true),([0, 1, 4, 5, 6],false),([1, 2, 3, 5, 6],true)],
 [([0, 1, 2, 3, 4],true),([2, 3, 4, 5, 6],true),([0, 2, 3, 4, 5],false),([1, 2, 3, 4, 6],false),([0, 2, 3, 4, 6],false),([1, 2, 3, 4, 5],false)],
 [([0, 1, 2, 3, 5],true),([2, 3, 4, 5, 6],false),([0, 2, 3, 4, 5],true),([1, 2, 3, 5, 6],false),([0, 2, 3, 5, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 2, 3, 6],true),([2, 3, 4, 5, 6],true),([0, 2, 3, 4, 6],true),([1, 2, 3, 5, 6],true),([0, 2, 3, 5, 6],true),([1, 2, 3, 4, 6],true)],
 [([0, 1, 2, 4, 5],true),([2, 3, 4, 5, 6],true),([0, 2, 3, 4, 5],false),([1, 2, 4, 5, 6],false),([0, 2, 4, 5, 6],false),([1, 2, 3, 4, 5],false)],
 [([0, 1, 2, 4, 6],true),([2, 3, 4, 5, 6],false),([0, 2, 3, 4, 6],false),([1, 2, 4, 5, 6],true),([0, 2, 4, 5, 6],true),([1, 2, 3, 4, 6],false)],
 [([0, 1, 2, 5, 6],true),([2, 3, 4, 5, 6],true),([0, 2, 3, 5, 6],false),([1, 2, 4, 5, 6],false),([0, 2, 4, 5, 6],false),([1, 2, 3, 5, 6],false)],
 [([0, 1, 3, 4, 5],true),([2, 3, 4, 5, 6],false),([0, 2, 3, 4, 5],true),([1, 3, 4, 5, 6],false),([0, 3, 4, 5, 6],false),([1, 2, 3, 4, 5],true)],
 [([0, 1, 3, 4, 6],true),([2, 3, 4, 5, 6],true),([0, 2, 3, 4, 6],true),([1, 3, 4, 5, 6],true),([0, 3, 4, 5, 6],true),([1, 2, 3, 4, 6],true)],
 [([0, 1, 3, 5, 6],true),([2, 3, 4, 5, 6],false),([0, 2, 3, 5, 6],true),([1, 3, 4, 5, 6],false),([0, 3, 4, 5, 6],false),([1, 2, 3, 5, 6],true)],
 [([0, 1, 4, 5, 6],true),([2, 3, 4, 5, 6],true),([0, 2, 4, 5, 6],true),([1, 3, 4, 5, 6],true),([0, 3, 4, 5, 6],true),([1, 2, 4, 5, 6],true)]]

lemma tab6_ok : tab6 = ts6.map mkRow := by decide +kernel
lemma tab7_ok : tab7 = ts7.map mkRow := by decide +kernel
lemma ts6_ok : ts6.all (rowOk 6) = true := by decide +kernel
lemma ts7_ok : ts7.all (rowOk 7) = true := by decide +kernel

/-- entry `i` of a list -/
def nd {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: l, i => Nat.rec a (fun j _ => nd d l j) i

lemma nd_cases {α : Type} (d : α) (l : List α) (i : ℕ) : nd d l i ∈ l ∨ nd d l i = d := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons a l ih => cases i with
    | zero => exact Or.inl List.mem_cons_self
    | succ j => exact (ih j).imp (List.mem_cons_of_mem a) id

/-! ## The listed data of a pattern -/

/-- `n` ring corners; facts; sides whose surface tetrahedron may be used; five-sets with the signs of their faces;
known signs -/
structure Ctx where
  n : ℕ
  facts : List Fact
  free : List (List ℕ)
  kinds : List (List ℕ × List Bool)
  /-- known signs: rings corners in circular order, sides `p q c c'` -/
  sgs : List (List ℕ × Bool)

/-- the listed data hold for the real corners `P 0, P 1, ...`, and all facts that may be used are right -/
structure Real (ω : ℝ) (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (c : Ctx) : Prop where
  fr : Fr X P (c.n + 2)
  facts : ∀ f ∈ c.facts, FactOk X P (c.n + 2) f
  sgs : ∀ k ∈ c.sgs, k.1.Pairwise (· < ·) ∧ (∀ i ∈ k.1, i < c.n + 2) ∧ (k.1.length = 4 ∨ k.1.length = 5) ∧ Sgn (vl ω C P k.1) k.2
  right : RightAll X C P c.n c.free
  kinds : ∀ k ∈ c.kinds, Five (c.n + 2) k.1 ∧ ∀ i < 5, Pos C (im P (dropAt k.1 i)) (P (nt k.1 i)) ↔ nb k.2 i = true

/-- origin of a clause -/
inductive Tag where
  | gp6 (x : List ℕ) (k : ℕ) (s z1 z2 z3 : Bool)
  | gp7 (x : List ℕ) (k : ℕ) (s z1 z2 z3 : Bool)
  | sp (x f : List ℕ) (z : Bool)
  | fa (j u v : ℕ) (z : Bool)
  | em (j v : ℕ) (s : Bool)
  | od (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool) (c : ℕ)
  | le (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool)
  | su (T : List ℕ) (s : Bool)
  | ki (j i : ℕ) (g : Bool)
  | sn (j : ℕ)

def fac (c : Ctx) (j : ℕ) : Fact := nd ([], []) c.facts j
def sgi (c : Ctx) (j : ℕ) : List ℕ × Bool := nd ([], true) c.sgs j
def kin (c : Ctx) (j : ℕ) : List ℕ × List Bool := nd ([], []) c.kinds j

/-- the clause with this origin -/
def gen (c : Ctx) : Tag → List Lit
  | .gp6 x k s z1 z2 z3 => tri x (nd [] tab6 k) s z1 z2 z3
  | .gp7 x k s z1 z2 z3 => tri x (nd [] tab7 k) s z1 z2 z3
  | .sp x f z => spl x f z
  | .fa j u v z => clFa (fac c j) u v z
  | .em j v s => clEm (fac c j) v s
  | .od S k g l d => clOd S k g l d
  | .le S k g l => clLe c.n S k g l
  | .su T s => clSu c.n T s
  | .ki j i g => clKi (kin c j).1 i g (nb (kin c j).2 i)
  | .sn j => [(msk (sgi c j).1, (sgi c j).2)]

/-- conditions for clauses about points and vectors only (corners below `N`) -/
def okG (c : Ctx) (N : ℕ) : Tag → Bool
  | .gp6 x k _ _ _ _ => inc N x && Nat.beq x.length 6 && Nat.blt k 15
  | .gp7 x k _ _ _ _ => inc N x && Nat.beq x.length 7 && Nat.blt k 35
  | .sp x f _ => inc N x && Nat.beq x.length 6 && inc 6 f && Nat.beq f.length 4
  | .fa j u v _ => Nat.blt j c.facts.length && Nat.blt u N && Nat.blt v N && !isIn (fac c j).1 u && !isIn (fac c j).1 v
  | _ => false

/-- conditions for all clauses, corners with names only -/
def okA (c : Ctx) : Tag → Bool
  | .em j v _ => Nat.blt j c.facts.length && Nat.blt v (Nat.add c.n 2) && !isIn (fac c j).1 v
  | .od S k _ l d => okOd c.n S k l d
  | .le S k _ l => okLe c.n S k l
  | .su T _ => okSu c.n c.free T
  | .ki j i _ => Nat.blt j c.kinds.length && Nat.blt i 5
  | .sn j => Nat.blt j c.sgs.length
  | t => okG c (Nat.add c.n 2) t

lemma nd_mem {α : Type} (d : α) {l : List α} {i : ℕ} (h : i < l.length) : nd d l i ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem a (ih (by simpa using h))

theorem okG_sound (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} (F : Fr X P N) (hE : Geo ω C P N E)
    (hf : ∀ f ∈ c.facts, FactOk X P N f) {t : Tag} (h : okG c N t = true) : CHolds E (gen c t) := by
  cases t with
  | gp6 x k s z1 z2 z3 =>
    simp only [okG, Bool.and_eq_true] at h
    have l6 := Nat.eq_of_beq_eq_true h.1.2
    have m : nd [] tab6 k ∈ tab6 := nd_mem _ (Nat.blt_eq.mp h.2)
    rw [tab6_ok] at m
    obtain ⟨t, ht, e⟩ := List.mem_map.mp m
    show CHolds E (tri x (nd [] tab6 k) s z1 z2 z3)
    rw [tab6_ok, ← e]
    exact tri_sound (ne0 hw) hX gn F hE h.1.1 (Or.inl l6) (by rw [l6]; exact List.all_eq_true.mp ts6_ok t ht) _ _ _ _
  | gp7 x k s z1 z2 z3 =>
    simp only [okG, Bool.and_eq_true] at h
    have l6 := Nat.eq_of_beq_eq_true h.1.2
    have m : nd [] tab7 k ∈ tab7 := nd_mem _ (Nat.blt_eq.mp h.2)
    rw [tab7_ok] at m
    obtain ⟨t, ht, e⟩ := List.mem_map.mp m
    show CHolds E (tri x (nd [] tab7 k) s z1 z2 z3)
    rw [tab7_ok, ← e]
    exact tri_sound (ne0 hw) hX gn F hE h.1.1 (Or.inr l6) (by rw [l6]; exact List.all_eq_true.mp ts7_ok t ht) _ _ _ _
  | sp x f z =>
    simp only [okG, Bool.and_eq_true] at h
    exact spl_sound (ne0 hw) hX h5 hall gn F hE h.1.1.1 (Nat.eq_of_beq_eq_true h.1.1.2) h.1.2 (Nat.eq_of_beq_eq_true h.2) z
  | fa j u v z =>
    simp only [okG, Bool.and_eq_true, Bool.not_eq_true', isIn_false, Nat.blt_eq] at h
    exact fa_sound (ne0 hw) hX gn F hE (hf _ (nd_mem _ h.1.1.1.1)) h.1.1.1.2 h.1.1.2 h.1.2 h.2 z
  | _ => cases h

theorem okA_sound (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} (R : Real ω X C P c) (h13 : c.n + 2 ≤ 13)
    {t : Tag} (h : okA c t = true) : CHolds (asg ω X C P c.n) (gen c t) := by
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := c.n) h13
  cases t with
  | em j v s =>
    simp only [okA, Bool.and_eq_true, Bool.not_eq_true', isIn_false, Nat.blt_eq] at h
    exact em_sound (ne0 hw) hX gn R.fr h13 (R.facts _ (nd_mem _ h.1.1)) h.1.2 h.2 s
  | od S k g l d => exact od_sound hw hX gn R.fr h13 R.right h g
  | le S k g l => exact le_sound hw hX gn R.fr h13 R.right h g
  | su T s => exact su_sound hw hX gn R.fr h13 h5 R.right h s
  | ki j i g =>
    simp only [okA, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨k1, k2⟩ := R.kinds _ (nd_mem ([], []) h.1)
    exact ki_sound hw hX gn R.fr hE k1 h.2 (k2 i h.2) g
  | sn j =>
    simp only [okA, Nat.blt_eq] at h
    obtain ⟨k1, k2, k3, k4⟩ := R.sgs _ (nd_mem ([], true) h)
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    exact (holds_or (hE _ k1 k2 k3) (vl_ne (ne0 hw) hX gn R.fr (k1.imp fun h => ne_of_lt h) k2 k3) _).mpr k4
  | gp6 x k s z1 z2 z3 => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .gp6 x k s z1 z2 z3) h
  | gp7 x k s z1 z2 z3 => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .gp7 x k s z1 z2 z3) h
  | sp x f z => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .sp x f z) h
  | fa j u v z => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .fa j u v z) h

/-! ## Search trees, clauses as bit masks -/

inductive Tr (α : Type) where
  | nil : Tr α
  | node : α → Tr α → Tr α → Tr α

def Tr.get {α : Type} (d : α) : Tr α → ℕ → α
  | .nil, _ => d
  | .node a l r, i => cond (Nat.ble i 1) a (cond (Nat.beq (Nat.mod i 2) 0) (l.get d (Nat.div i 2)) (r.get d (Nat.div i 2)))

def Tr.all {α : Type} (f : α → Bool) : Tr α → Bool
  | .nil => true
  | .node a l r => f a && (l.all f && r.all f)

lemma Tr.get_spec {α : Type} {d : α} {f : α → Bool} {t : Tr α} (h : t.all f = true) (hd : f d = true) (i : ℕ) : f (t.get d i) = true := by
  induction t generalizing i with
  | nil => exact hd
  | node a l r h1 h2 =>
    simp only [Tr.all, Bool.and_eq_true] at h
    unfold Tr.get
    cases Nat.ble i 1 with
    | true => exact h.1
    | false => cases Nat.beq (Nat.mod i 2) 0 with
      | true => exact h1 h.2.1 _
      | false => exact h2 h.2.2 _

/-- dense literal `k`: even = variable `k/2` true, odd = false -/
def DL (A : ℕ → Prop) (k : ℕ) : Prop := (k % 2 = 0 ∧ A (k / 2)) ∨ (k % 2 = 1 ∧ ¬ A (k / 2))
/-- the clause with bit mask `m` holds -/
def Sat (A : ℕ → Prop) (m : ℕ) : Prop := ∃ k, m.testBit k = true ∧ DL A k

lemma DL_flip {A : ℕ → Prop} {k k' : ℕ} (h : k / 2 = k' / 2) (h2 : k % 2 ≠ k' % 2) (hk : DL A k) : ¬ DL A k' := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases hk with ⟨c, d⟩ | ⟨c, d⟩ <;> first | omega | (rw [h] at d; tauto)

lemma sat3 (A : ℕ → Prop) : Sat A 3 := by
  by_cases h : A 0
  · exact ⟨0, rfl, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, rfl, Or.inr ⟨rfl, h⟩⟩

/-- the clause `ls`, with variables numbered by `ids` in the list `vt`, has the bit mask `m` -/
def cm (vt : Tr ℕ) : List Lit → List ℕ → ℕ → ℕ → Bool
  | [], [], a, m => Nat.beq a m
  | l :: ls, i :: is, a, m => Nat.beq (vt.get 0 i) l.1 && cm vt ls is (Nat.lor a (Nat.pow 2 (Nat.add (Nat.mul 2 i) (cond l.2 0 1)))) m
  | _, _, _, _ => false

lemma cm_bits {vt : Tr ℕ} {ls : List Lit} {is : List ℕ} {a m : ℕ} (h : cm vt ls is a m = true) :
    (∀ k, a.testBit k = true → m.testBit k = true) ∧ (CHolds E ls → Sat (fun i => E (vt.get 0 i)) m) := by
  induction ls generalizing is a with
  | nil => cases is with
    | nil => rw [Nat.eq_of_beq_eq_true h]; exact ⟨fun _ h => h, fun ⟨_, h, _⟩ => by simp at h⟩
    | cons _ _ => cases h
  | cons l ls ih => cases is with
    | nil => cases h
    | cons i is =>
      simp only [cm, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1 := Nat.eq_of_beq_eq_true h1
      obtain ⟨i1, i2⟩ := ih h2
      have or1 : ∀ k, (Nat.lor a (Nat.pow 2 (Nat.add (Nat.mul 2 i) (cond l.2 0 1)))).testBit k = (a.testBit k || (2 ^ (2 * i + cond l.2 0 1)).testBit k) :=
        fun k => Nat.testBit_or _ _ _
      refine ⟨fun k hk => i1 k (by rw [or1, hk]; rfl), fun hc => ?_⟩
      rcases cholds_cons.mp hc with hl | hc
      · refine ⟨2 * i + cond l.2 0 1, i1 _ (by rw [or1, Nat.testBit_two_pow_self, Bool.or_true]), ?_⟩
        unfold Holds at hl
        cases e : l.2 with
        | true => rw [e] at hl; exact Or.inl ⟨by simp, by simp only [cond_true, Nat.add_zero]; rw [show 2 * i / 2 = i by omega, h1]; exact hl.mpr rfl⟩
        | false =>
          rw [e] at hl
          refine Or.inr ⟨by simp only [cond_false]; omega, ?_⟩
          simp only [cond_false]; rw [show (2 * i + 1) / 2 = i by omega, h1]; exact fun k => by simpa using hl.mp k
      · exact i2 hc

/-! ## Unit propagation -/

/-- `F` = literals known to be false; each hint is a clause with at most one literal left -/
def rup (look : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | h :: hs, F =>
    (fun r => cond (Nat.beq r 0) true (Nat.beq (Nat.land r (Nat.sub r 1)) 0 &&
      rup look hs (Nat.lor F (cond (Nat.beq (Nat.mod r 3) 1) (Nat.mul 2 r) (Nat.div r 2))))) (Nat.xor (look h) (Nat.land (look h) F))

lemma pow_mod3 (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

lemma rest_bit (H F k : ℕ) : (Nat.xor H (Nat.land H F)).testBit k = (H.testBit k && !F.testBit k) := by
  show (H ^^^ (H &&& F)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_and]; cases H.testBit k <;> cases F.testBit k <;> rfl

theorem rup_sound {A : ℕ → Prop} {look : ℕ → ℕ} {hs : List ℕ} {F : ℕ} (hl : ∀ h ∈ hs, Sat A (look h))
    (hF : ∀ k, F.testBit k = true → ¬ DL A k) (h : rup look hs F = true) : False := by
  induction hs generalizing F with
  | nil => cases h
  | cons a hs ih =>
    unfold rup at h
    set r := Nat.xor (look a) (Nat.land (look a) F) with hr
    obtain ⟨k, k1, k2⟩ := hl a List.mem_cons_self
    have kr : r.testBit k = true := by
      rw [hr, rest_bit, k1]
      cases e : F.testBit k with
      | true => exact absurd k2 (hF k e)
      | false => rfl
    have r0 : r ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at kr; cases kr
    have h : cond (Nat.beq r 0) true (Nat.beq (Nat.land r (Nat.sub r 1)) 0 &&
      rup look hs (Nat.lor F (cond (Nat.beq (Nat.mod r 3) 1) (Nat.mul 2 r) (Nat.div r 2)))) = true := h
    rw [show Nat.beq r 0 = false by cases e : Nat.beq r 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) r0, cond_false, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : r &&& (r - 1) = 0 := Nat.eq_of_beq_eq_true h1
    obtain ⟨j, hj⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo r0).mp h1
    rw [hj, Nat.testBit_two_pow, decide_eq_true_eq] at kr
    subst kr
    refine ih (fun h hh => hl h (List.mem_cons_of_mem _ hh)) ?_ h2
    intro i hi
    have hi : (F ||| cond (Nat.beq (Nat.mod r 3) 1) (Nat.mul 2 r) (Nat.div r 2)).testBit i = true := hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hF i hi
    · have m : r % 3 = if j % 2 = 0 then 1 else 2 := by rw [hj]; exact pow_mod3 j
      have m : Nat.mod r 3 = if j % 2 = 0 then 1 else 2 := m
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · rw [m, e] at hi
        have hi : (2 * r).testBit i = true := hi
        rw [hj, ← pow_succ', Nat.testBit_two_pow, decide_eq_true_eq] at hi
        subst hi; exact DL_flip (by omega) (by omega) k2
      · rw [m, e] at hi
        have hi : (r / 2).testBit i = true := hi
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.testBit_two_pow, decide_eq_true_eq] at hi
        subst hi; exact DL_flip (by omega) (by omega) k2

/-- where a hint points: `4j+1` = earlier step `j`, otherwise a clause -/
def lk (base : ℕ → ℕ) (st : Tr ℕ) (h : ℕ) : ℕ := cond (Nat.beq (Nat.mod h 4) 1) (st.get 3 (Nat.div h 4)) (base h)

/-- step `i` with hints `hs` -/
def stepsOk (base : ℕ → ℕ) (st : Tr ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | hs :: l, i => (hs.all fun h => cond (Nat.beq (Nat.mod h 4) 1) (Nat.blt 0 (Nat.div h 4) && Nat.blt (Nat.div h 4) i) true) && rup (lk base st) hs (st.get 3 i) &&
      stepsOk base st l (Nat.succ i)

lemma steps_sound {A : ℕ → Prop} {base : ℕ → ℕ} (hb : ∀ h, Sat A (base h)) {st : Tr ℕ} {l : List (List ℕ)} {i : ℕ}
    (h : stepsOk base st l i = true) (hi : ∀ j, 0 < j → j < i → Sat A (st.get 3 j)) : ∀ j, 0 < j → j < i + l.length → Sat A (st.get 3 j) := by
  induction l generalizing i with
  | nil => simpa using hi
  | cons hs l ih =>
    simp only [stepsOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have now : Sat A (st.get 3 i) := by
      by_contra k
      refine rup_sound (A := A) (look := lk base st) (hs := hs) (F := st.get 3 i) (fun a ha => ?_) (fun b hb hd => k ⟨b, hb, hd⟩) h2
      have := List.all_eq_true.mp h1 a ha
      unfold lk
      cases e : Nat.beq (Nat.mod a 4) 1 with
      | true => rw [e] at this; simp only [cond_true, Bool.and_eq_true, Nat.blt_eq] at this; exact hi _ this.1 this.2
      | false => exact hb a
    have := ih h3 (fun j h0 hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hi j h0 hj
      · exact now)
    intro j h0 hj; exact this j h0 (by simp only [List.length_cons] at hj; omega)

/-- a refutation: masks of the steps, their hints; the last step is the empty clause -/
def refOk (base : ℕ → ℕ) (st : Tr ℕ) (l : List (List ℕ)) : Bool :=
  stepsOk base st l 1 && Nat.beq (st.get 3 l.length) 0 && Nat.blt 0 l.length

theorem ref_sound {A : ℕ → Prop} {base : ℕ → ℕ} (hb : ∀ h, Sat A (base h)) {st : Tr ℕ} {l : List (List ℕ)}
    (h : refOk base st l = true) : False := by
  simp only [refOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨k, k1, _⟩ := steps_sound hb h.1.1 (fun j h0 hj => by omega) l.length h.2 (by omega)
  rw [Nat.eq_of_beq_eq_true h.1.2, Nat.zero_testBit] at k1; cases k1

/-! ## Certificates -/

/-- a clause with origin, numbers of its variables, mask -/
abbrev Cl := Tag × List ℕ × ℕ

def clOk (c : Ctx) (ok : Tag → Bool) (vt : Tr ℕ) (x : Cl) : Bool := ok x.1 && cm vt (gen c x.1) x.2.1 0 x.2.2

/-- a clause written out (for assumptions, learned facts, extra clauses) -/
def lcOk (vt : Tr ℕ) (l : List Lit) (x : List ℕ × ℕ) : Bool := cm vt l x.1 0 x.2

/-- a learned fact: in the arrangement `core` of the named corners nobody else lies on the side `s` of `T` -/
structure Learn where
  T : List ℕ
  s : Bool
  core : List Lit
  /-- numbers and masks of the assumptions `core` and "the new corner lies on the side `s`" -/
  ass : List (List ℕ × ℕ)
  st : Tr ℕ
  pf : List (List ℕ)
  /-- the learned clause, numbered -/
  cl : List ℕ × ℕ

/-- the learned clause -/
def Learn.lits (l : Learn) : List Lit := (ncd l.T l.s, true) :: l.core.map fun x => (x.1, !x.2)

def asOk (vt : Tr ℕ) : List Lit → List (List ℕ × ℕ) → Bool
  | [], [] => true
  | l :: ls, x :: xs => lcOk vt [l] x && asOk vt ls xs
  | _, _ => false

/-- the assumptions of a learned fact -/
def Learn.asm (l : Learn) (n : ℕ) : List Lit := litS (l.T ++ [Nat.add n 2]) l.s :: l.core

def lookL (l : List (List ℕ × ℕ)) (i : ℕ) : ℕ := (nd ([], 3) l i).2
def lookC (t : Tr Cl) (i : ℕ) : ℕ := (t.get (.sn 0, [], 3) i).2.2

def learnOk (c : Ctx) (vt : Tr ℕ) (cr : Tr Cl) (l : Learn) : Bool :=
  inc (Nat.add c.n 2) l.T && Nat.beq l.T.length 4 && l.core.all (fun x => Nat.blt x.1 (Nat.pow 2 (Nat.add c.n 2))) &&
  asOk vt (l.asm c.n) l.ass &&
  refOk (fun h => cond (Nat.beq (Nat.mod h 4) 0) (lookC cr (Nat.div h 4)) (lookL l.ass (Nat.div h 4))) l.st l.pf &&
  lcOk vt l.lits l.cl

structure Cert where
  vt : Tr ℕ
  /-- clauses for named corners -/
  ca : Tr Cl
  /-- clauses that also hold for a further corner -/
  cr : Tr Cl
  learn : List Learn
  st : Tr ℕ
  pf : List (List ℕ)

/-- the certificate refutes the listed data together with the clauses `ex` -/
def certOk (c : Ctx) (k : Cert) (ex : List (List Lit)) (xs : List (List ℕ × ℕ)) : Bool :=
  Nat.ble (Nat.add c.n 3) 13 && k.ca.all (clOk c (okA c) k.vt) && k.cr.all (clOk c (okG c (Nat.add c.n 3)) k.vt) &&
  k.learn.all (learnOk c k.vt k.cr) && Nat.beq ex.length xs.length && (ex.zip xs).all (fun p => lcOk k.vt p.1 p.2) &&
  refOk (fun h => cond (Nat.beq (Nat.mod h 4) 0) (lookC k.ca (Nat.div h 4)) (cond (Nat.beq (Nat.mod h 4) 2)
    (nd 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4)) (lookL xs (Nat.div h 4)))) k.st k.pf

lemma lookC_sat {c : Ctx} {ok : Tag → Bool} {vt : Tr ℕ} {t : Tr Cl} (h : t.all (clOk c ok vt) = true)
    (hs : ∀ g, ok g = true → CHolds E (gen c g)) (i : ℕ) : Sat (fun i => E (vt.get 0 i)) (lookC t i) := by
  have gl : ∀ (A : ℕ → Prop) (t : Tr Cl), t.all (clOk c ok vt) = true → (∀ a : Cl, clOk c ok vt a = true → Sat A a.2.2) →
      ∀ i, Sat A (t.get (.sn 0, [], 3) i).2.2 := by
    intro A t h k
    induction t with
    | nil => intro i; exact sat3 _
    | node a l r h1 h2 =>
      intro i
      simp only [Tr.all, Bool.and_eq_true] at h
      unfold Tr.get
      cases Nat.ble i 1 with
      | true => exact k a h.1
      | false => cases Nat.beq (Nat.mod i 2) 0 with
        | true => exact h1 h.2.1 _
        | false => exact h2 h.2.2 _
  exact gl _ t h (fun a ha => by
    simp only [clOk, Bool.and_eq_true] at ha
    exact (cm_bits ha.2).2 (hs _ ha.1)) i

lemma lookL_sat {A : ℕ → Prop} {l : List (List ℕ × ℕ)} (h : ∀ x ∈ l, Sat A x.2) (i : ℕ) : Sat A (lookL l i) := by
  unfold lookL
  rcases nd_cases (([], 3) : List ℕ × ℕ) l i with k | k
  · exact h _ k
  · rw [k]; exact sat3 A

lemma asOk_sat {vt : Tr ℕ} {ls : List Lit} {xs : List (List ℕ × ℕ)} (h : asOk vt ls xs = true) (hh : ∀ l ∈ ls, Holds E l) :
    ∀ x ∈ xs, Sat (fun i => E (vt.get 0 i)) x.2 := by
  induction ls generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons _ _ => cases h
  | cons l ls ih => cases xs with
    | nil => cases h
    | cons x xs =>
      simp only [asOk, Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (cm_bits h.1).2 ⟨l, by simp, hh l (by simp)⟩
      · exact ih h.2 (fun l hl => hh l (List.mem_cons_of_mem _ hl)) y hy

/-- the corner `r` gets the name `n + 2` -/
def ext (P : ℕ → V5) (m : ℕ) (r : V5) (i : ℕ) : V5 := if i = m then r else P i

lemma vl_congr {P Q : ℕ → V5} {l : List ℕ} (h : ∀ i ∈ l, P i = Q i) : vl ω C P l = vl ω C Q l := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | [a, b, c, d] => simp only [vl, h a (by simp), h b (by simp), h c (by simp), h d (by simp)]
  | [a, b, c, d, e] => simp only [vl, h a (by simp), h b (by simp), h c (by simp), h d (by simp), h e (by simp)]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

lemma bits_lt {m k : ℕ} (h : k < 2 ^ m) : ∀ i ∈ Nat.bitIndices k, i < m := by
  intro i hi
  have := Nat.two_pow_le_of_mem_bitIndices hi
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (this.trans_lt h)

lemma im_congr {P Q : ℕ → V5} {l : List ℕ} (h : ∀ i ∈ l, P i = Q i) : im P l = im Q l := by
  unfold im; rw [List.map_congr_left h]

/-- a learned fact is true -/
theorem learn_sound (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} (R : Real ω X C P c) (h13 : c.n + 3 ≤ 13)
    {vt : Tr ℕ} {cr : Tr Cl} (hc : cr.all (clOk c (okG c (Nat.add c.n 3)) vt) = true) {l : Learn} (h : learnOk c vt cr l = true) :
    CHolds (asg ω X C P c.n) l.lits := by
  simp only [learnOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, _⟩ := h
  obtain ⟨t1, t2⟩ := inc_spec h1
  have t2 : ∀ x ∈ l.T, x < c.n + 2 := t2
  have tt : Tet (c.n + 2) l.T := ⟨t1.imp fun h => ne_of_lt h, t2, Nat.eq_of_beq_eq_true h2⟩
  by_contra hn
  unfold Learn.lits at hn
  rw [cholds_cons] at hn
  simp only [not_or] at hn
  obtain ⟨n1, n2⟩ := hn
  unfold Holds at n1
  simp only [iff_true] at n1
  rw [asg_ncd t1 fun x hx => (t2 x hx).trans_le (by omega)] at n1
  unfold NS at n1
  push Not at n1
  obtain ⟨r, hr, hr2, hs⟩ := n1
  -- the further corner `r` gets the name `n + 2`
  let Q := ext P (c.n + 2) r
  have Qi : ∀ i < c.n + 2, Q i = P i := fun i hi => by simp only [Q, ext]; exact ite_eq_right (by omega)
  have Qr : Q (c.n + 2) = r := by simp [Q, ext]
  have F : Fr X Q (c.n + 3) := by
    refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Qi i hi]; exact R.fr.mem i hi
      · rw [Qr]; exact hr
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Qi i hi, Qi j hj] at e; exact R.fr.inj i hi j hj e
      · rw [Qi i hi, Qr] at e; exact absurd e.symm (hr2 i hi)
      · rw [Qi j hj, Qr] at e; exact absurd e (hr2 j hj)
      · rfl
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := Q) (N := c.n + 3) (n := c.n) h13
  have hf : ∀ f ∈ c.facts, FactOk X Q (c.n + 3) f := by
    intro f hf
    have k := R.facts f hf
    have k' := k.mono (show c.n + 2 ≤ c.n + 3 by omega)
    exact ⟨k'.srt, k'.tet, k'.lt, by
      rw [im_congr (Q := P) fun i hi => Qi i (k.tet.lt i hi), im_congr (Q := P) fun i hi => Qi i (k.lt i hi)]; exact k.bey⟩
  -- the core holds, also in the new assignment
  have ha : ∀ x ∈ l.asm c.n, Holds (asg ω X C Q c.n) x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [side_iff (v := Nat.add c.n 2) (ne0 hw) hX gn F hE ⟨tt.nd, fun i hi => (t2 i hi).trans (by omega), tt.len⟩ (Nat.lt_succ_self _) fun q => absurd (t2 _ q) (lt_irrefl _)]
      have e : sd ω Q l.T (Q (Nat.add c.n 2)) = sd ω P l.T r := by
        rw [show Q (Nat.add c.n 2) = r from Qr]
        obtain ⟨a, b, c', d, e⟩ : ∃ a b c d, l.T = [a, b, c, d] := by
          match l.T, tt.len with
          | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
        rw [e] at t2 ⊢
        show ω * d5 (Q a) (Q b) (Q c') (Q d) r = _
        rw [Qi a (t2 a (by simp)), Qi b (t2 b (by simp)), Qi c' (t2 c' (by simp)), Qi d (t2 d (by simp))]; rfl
      rw [e]; exact hs
    · have lt : x.1 < 2 ^ (c.n + 2) := Nat.blt_eq.mp (List.all_eq_true.mp h3 x hx)
      have b13 : x.1 < 8192 := lt.trans_le (by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show c.n + 2 ≤ 13 by omega); simpa using this)
      have same : asg ω X C Q c.n x.1 ↔ asg ω X C P c.n x.1 := by
        unfold asg
        rw [ite_eq_left b13, ite_eq_left b13, vl_congr fun i hi => Qi i (bits_lt lt i hi)]
      have : ¬ Holds (asg ω X C P c.n) (x.1, !x.2) := fun q => n2 ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, q⟩
      unfold Holds at this ⊢
      rw [same]
      cases e : x.2 <;> simp [e] at this ⊢ <;> exact this
  refine ref_sound (A := fun i => asg ω X C Q c.n (vt.get 0 i)) (fun h => ?_) h6
  cases Nat.beq (Nat.mod h 4) 0 with
  | true => exact lookC_sat hc (fun g hg => okG_sound hw hX h5 hall gn F hE hf hg) _
  | false => exact lookL_sat (asOk_sat h4 ha) _

/-- **A certificate that passes the check contradicts the real shape** (with the extra clauses `ex`). -/
theorem refute (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} (R : Real ω X C P c) {k : Cert}
    {ex : List (List Lit)} {xs : List (List ℕ × ℕ)} (h : certOk c k ex xs = true) (hex : ∀ e ∈ ex, CHolds (asg ω X C P c.n) e) : False := by
  simp only [certOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩, h8⟩ := h
  have h13 : c.n + 3 ≤ 13 := Nat.ble_eq.mp h1
  have h6 := Nat.eq_of_beq_eq_true h6
  refine ref_sound (A := fun i => asg ω X C P c.n (k.vt.get 0 i)) (fun h => ?_) h8
  cases Nat.beq (Nat.mod h 4) 0 with
  | true => exact lookC_sat h2 (fun g hg => okA_sound hw hX h5 hall gn R (by omega) hg) _
  | false => cases Nat.beq (Nat.mod h 4) 2 with
    | true =>
      show Sat _ (nd 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4))
      rcases nd_cases 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4) with q | q
      · obtain ⟨l, hl, e⟩ := List.mem_map.mp q
        rw [← e]
        have lo := List.all_eq_true.mp h4 l hl
        have := learn_sound hw hX h5 hall gn R h13 h3 lo
        simp only [learnOk, Bool.and_eq_true] at lo
        exact (cm_bits lo.2).2 this
      · rw [q]; exact sat3 _
    | false =>
      refine lookL_sat (fun x hx => ?_) _
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := List.all_eq_true.mp h7 (ex[i]'(by omega), xs[i]) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
      exact (cm_bits this).2 (hex _ (List.getElem_mem _))

end Shapes.P707
#print axioms Shapes.P707.refute
