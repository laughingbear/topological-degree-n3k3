import BelowSixth.Lab
import BelowSixth.Auto

/-!
# P707, section 6: pieces of patterns (definitions and checks; combinatorics only)
`Rep`: a tetrahedron `t` of pattern `k`, read in a frame, together with everything of the pattern behind some of its faces.
An event of the dynamic program is a set of such pieces that look alike.
-/
namespace Shapes.P707
open Auto (Group)

structure Rep where
  k : ℕ
  t : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  /-- the ends are exchanged between pattern and frame -/
  sw : Bool
  /-- the frame runs against the circular order of the pattern -/
  rf : Bool
  /-- triangles, surface triangles, ring sides of the pattern asked for at this tetrahedron (numbers in the lists of the pattern) -/
  ltr : List ℕ
  lsf : List ℕ
  lrg : List ℕ
  /-- faces with a part of the pattern behind them: face, face number, piece -/
  ch : List (ℕ × ℕ × ℕ)
  /-- everything in the piece: tetrahedra, triangles, surface triangles, ring sides, names -/
  cmp : List ℕ
  trs : List ℕ
  sfs : List ℕ
  rgs : List ℕ
  nms : List ℕ

def rep0 : Rep := ⟨0, 0, 0, 0, 0, 0, false, false, [], [], [], [], [], [], [], [], []⟩

/-- `n0 n1 n2 n3` is the increasing list turned (`rf = false`) or turned and reversed -/
def dih (T : List ℕ) (rf : Bool) (n : List ℕ) : Bool :=
  match T with
  | [a, b, c, d] => cond rf (eqL n [d, c, b, a] || eqL n [c, b, a, d] || eqL n [b, a, d, c] || eqL n [a, d, c, b])
      (eqL n [a, b, c, d] || eqL n [b, c, d, a] || eqL n [c, d, a, b] || eqL n [d, a, b, c])
  | _ => false

def Rep.nam (r : Rep) : List ℕ := [r.n0, r.n1, r.n2, r.n3]

/-- first three names of the piece behind face `f` with number `c` -/
def fnm (r : Rep) (f c : ℕ) : List ℕ :=
  match f, c with
  | 0, 3 => [r.n0, r.n2, r.n1] | 0, 4 => [r.n2, r.n0, r.n1]
  | 1, 3 => [r.n2, r.n0, r.n3] | 1, 4 => [r.n0, r.n2, r.n3]
  | 2, 3 => [r.n3, r.n1, r.n0] | 2, 4 => [r.n1, r.n3, r.n0]
  | 3, 3 => [r.n1, r.n3, r.n2] | 3, 4 => [r.n3, r.n1, r.n2]
  | _, _ => []

/-- names in two pieces are names of the tetrahedron between them -/
def sepL (N : List ℕ) (A B : List ℕ) : Bool := A.all fun x => !isIn B x || isIn N x

def pairOk (N : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | A :: l => l.all (sepL N A) && pairOk N l

def fan1 (o : Obj) (i : ℕ) : Bool × List ℕ × Option (List Bool) := nd (true, [], none) o.tris i
def srf1 (o : Obj) (i : ℕ) : Bool × List ℕ := nd (true, []) o.surf i
def rng1 (o : Obj) (i : ℕ) : ℕ × ℕ := nd (0, 0) o.ring i

/-- the piece is put together correctly from its tetrahedron and the pieces behind it -/
def repOk (PO : ℕ → Obj) (RT : ℕ → Rep) (r : Rep) : Bool :=
  (fun o : Obj =>
    Nat.blt r.t o.tets.length && dih (nd [] o.tets r.t) r.rf r.nam &&
    r.ltr.all (fun i => Nat.blt i o.tris.length) && r.lsf.all (fun i => Nat.blt i o.surf.length) && r.lrg.all (fun i => Nat.blt i o.ring.length) &&
    (r.ch.all fun x => Nat.beq (RT x.2.2).k r.k && (RT x.2.2).sw == xor r.sw (Nat.blt x.1 2) && Nat.blt x.1 4 &&
      eqL [(RT x.2.2).n0, (RT x.2.2).n1, (RT x.2.2).n2] (fnm r x.1 x.2.1) &&
      (RT x.2.2).nms.all (fun y => !isIn r.nam y || isIn (fnm r x.1 x.2.1) y)) &&
    pairOk r.nam (r.ch.map fun x => (RT x.2.2).nms) &&
    eqL r.cmp (r.t :: r.ch.flatMap fun x => (RT x.2.2).cmp) && eqL r.trs (r.ltr ++ r.ch.flatMap fun x => (RT x.2.2).trs) &&
    eqL r.sfs (r.lsf ++ r.ch.flatMap fun x => (RT x.2.2).sfs) && eqL r.rgs (r.lrg ++ r.ch.flatMap fun x => (RT x.2.2).rgs) &&
    eqL r.nms (r.nam ++ r.ch.flatMap fun x => (RT x.2.2).nms)) (PO r.k)

/-- a pattern is written correctly, has as many corners as a connected part must have -/
def patOk (o : Obj) : Bool := okObj o && Nat.beq o.n (Nat.add o.tets.length 3) && Nat.beq o.sides.length 0

/-- the piece is the whole pattern; a ring side may also come from two triangles of different fans -/
def whole (o : Obj) (r : Rep) : Bool :=
  Nat.beq r.cmp.length o.tets.length &&
  (List.range o.tets.length).all (isIn r.cmp) && (List.range o.tris.length).all (isIn r.trs) && (List.range o.surf.length).all (isIn r.sfs) &&
  (List.range o.ring.length).all fun i => isIn r.rgs i ||
    ((o.tris.any fun t => t.1 && isIn t.2.1 (rng1 o i).1 && isIn t.2.1 (rng1 o i).2) &&
     (o.tris.any fun t => !t.1 && isIn t.2.1 (rng1 o i).1 && isIn t.2.1 (rng1 o i).2))

/-! ## What a piece asks of the label -/

/-- the part of a label that patterns can see: ring sides, face numbers, negative sides of the fan triangles -/
structure Vw where
  z0 : Bool
  z1 : Bool
  z2 : Bool
  z3 : Bool
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  g0 : Bool × Bool × Bool
  g1 : Bool × Bool × Bool
  g2 : Bool × Bool × Bool
  g3 : Bool × Bool × Bool

def brd (n : ℕ) : Bool := Nat.beq n 1 || Nat.beq n 2
def fff : Bool × Bool × Bool := (false, false, false)
def vw (L : NL) : Vw := ⟨Nat.beq L.l0 0, Nat.beq L.l1 0, Nat.beq L.l2 0, Nat.beq L.l3 0, L.f0, L.f1, L.f2, L.f3,
  cond (brd L.f0) (ng0 L) fff, cond (brd L.f1) (ng1 L) fff, cond (brd L.f2) (ng2 L) fff, cond (brd L.f3) (ng3 L) fff⟩

def Vw.f (v : Vw) (i : ℕ) : ℕ := match i with | 0 => v.f0 | 1 => v.f1 | 2 => v.f2 | 3 => v.f3 | _ => 0
def Vw.g (v : Vw) (i : ℕ) : Bool × Bool × Bool := match i with | 0 => v.g0 | 1 => v.g1 | 2 => v.g2 | 3 => v.g3 | _ => fff

/-- corners of a face: opposite the diagonal, opposite the first side, opposite the second side -/
def fcr (r : Rep) (f : ℕ) : ℕ × ℕ × ℕ :=
  match f with
  | 0 => (r.n1, r.n2, r.n0) | 1 => (r.n3, r.n0, r.n2) | 2 => (r.n0, r.n1, r.n3) | _ => (r.n2, r.n3, r.n1)

def isF (x : ℕ × ℕ × ℕ) (τ : List ℕ) : Bool := isIn τ x.1 && isIn τ x.2.1 && isIn τ x.2.2 && Nat.beq τ.length 3

/-- sign of the face of `p q + triangle` opposite the corner `y` of the triangle -/
def sgC (x : ℕ × ℕ × ℕ) (g : Bool × Bool × Bool) (y : ℕ) : Bool :=
  cond (Nat.beq y x.1) (!g.1) (cond (Nat.beq y x.2.1) (!g.2.1) (!g.2.2))

/-- signs of the five faces, in the order of the pattern: opposite its `p`, its `q`, the corners.  `own`: the fan of the triangle
is at the pattern's `p` -/
def fvL (x : ℕ × ℕ × ℕ) (g : Bool × Bool × Bool) (own : Bool) (τ : List ℕ) : List Bool :=
  cond own (Nat.beq (nn3 g) 0) (Nat.beq (nn3 g) 0 || Nat.beq (nn3 g) 3) ::
  cond own (Nat.beq (nn3 g) 0 || Nat.beq (nn3 g) 3) (Nat.beq (nn3 g) 0) :: τ.map (sgC x g)

def eqB : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, b :: m => (a == b) && eqB l m
  | _, _ => false

/-- triangle number `i` of the pattern is a fan triangle here, in the right fan and with the right kind -/
def triAt (o : Obj) (v : Vw) (r : Rep) (i : ℕ) : Bool :=
  (fun t : Bool × List ℕ × Option (List Bool) => [0, 1, 2, 3].any fun f =>
    brd (v.f f) && isF (fcr r f) t.2.1 && (t.1 == xor r.sw (Nat.ble 2 f)) &&
    match t.2.2 with | none => true | some l => eqB l (fvL (fcr r f) (v.g f) t.1 t.2.1)) (fan1 o i)
def srfAt (o : Obj) (v : Vw) (r : Rep) (i : ℕ) : Bool :=
  [0, 1, 2, 3].any fun f => Nat.beq (v.f f) 2 && isF (fcr r f) (srf1 o i).2 && ((srf1 o i).1 == xor r.sw (Nat.ble 2 f))
def eq2 (e : ℕ × ℕ) (x y : ℕ) : Bool := (Nat.beq e.1 x && Nat.beq e.2 y) || (Nat.beq e.1 y && Nat.beq e.2 x)
def rngAt (o : Obj) (v : Vw) (r : Rep) (i : ℕ) : Bool :=
  (v.z0 && eq2 (rng1 o i) r.n0 r.n1) || (v.z1 && eq2 (rng1 o i) r.n1 r.n2) || (v.z2 && eq2 (rng1 o i) r.n2 r.n3) || (v.z3 && eq2 (rng1 o i) r.n3 r.n0)

def nodeOk (PO : ℕ → Obj) (v : Vw) (r : Rep) : Bool :=
  (fun o : Obj => r.ltr.all (triAt o v r) && r.lsf.all (srfAt o v r) && r.lrg.all (rngAt o v r)) (PO r.k)

/-- the pieces behind the faces are there: `nd` = events known behind the faces -/
def chOk (ER : ℕ → List ℕ) (v : Vw) (nd : List (ℕ × ℕ)) (r : Rep) : Bool :=
  r.ch.all fun x => Nat.beq (v.f x.1) x.2.1 && Nat.ble 3 x.2.1 && nd.any fun y => Nat.beq y.1 x.1 && isIn (ER y.2) x.2.2

/-! ## Groups of forms with evidence -/

structure Shp where
  v : Vw
  own : List ℕ
  cond : List (List ℕ × List (ℕ × ℕ))
  forb : List (ℕ × List (ℕ × ℕ))
  g : Group

/-- number of glued faces before face `f` -/
def gps (v : Vw) (f : ℕ) : ℕ :=
  (List.range f).foldr (fun i a => Nat.add (cond (Nat.ble 3 (v.f i)) 1 0) a) 0

def mkE (l : List ℕ) : ℕ := l.foldr (fun e a => Nat.lor (Nat.pow 2 e) a) 0
def mkN (v : Vw) (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun x a => Nat.lor (Nat.shiftLeft (Nat.pow 2 x.2) (Nat.mul Auto.W (gps v x.1))) a) 0

def ndOk (NE : ℕ) (v : Vw) (l : List (ℕ × ℕ)) : Bool := l.all fun x => Nat.ble 3 (v.f x.1) && Nat.blt x.1 4 && Nat.blt x.2 NE

/-- events `es` hold if the events `nd` hold behind the faces -/
def evOk (PO : ℕ → Obj) (RT : ℕ → Rep) (ER : ℕ → List ℕ) (v : Vw) (nd : List (ℕ × ℕ)) (es : List ℕ) : Bool :=
  es.all fun e => (ER e).all fun j => nodeOk PO v (RT j) && chOk ER v nd (RT j)

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && eqP l m
  | _, _ => false

/-- all conditions of the group are justified by the patterns -/
def shpOk (PO : ℕ → Obj) (RT : ℕ → Rep) (ER : ℕ → List ℕ) (s : Shp) : Bool :=
  evOk PO RT ER s.v [] s.own && s.own.all (fun e => Nat.blt e Auto.W) &&
  (s.cond.all fun c => evOk PO RT ER s.v c.2 c.1 && ndOk Auto.W s.v c.2 && c.1.all fun e => Nat.blt e Auto.W) &&
  (s.forb.all fun c => nodeOk PO s.v (RT c.1) && chOk ER s.v c.2 (RT c.1) && ndOk Auto.W s.v c.2 && whole (PO (RT c.1).k) (RT c.1)) &&
  Nat.beq s.g.own (mkE s.own) && eqP s.g.cond (s.cond.map fun c => (mkE c.1, mkN s.v c.2)) && eqL s.g.forb (s.forb.map fun c => mkN s.v c.2) &&
  eqL s.g.pos (List.range (gps s.v 4))

end Shapes.P707
