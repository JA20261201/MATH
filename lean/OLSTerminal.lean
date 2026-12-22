import Std
/-! Final obstruction finite search, for the explicitly serialized slice data only.
No claim here that these are all the survivors upstream or that the slice equations
are necessary for CP rank five. See GenerateTerminal.py for extraction provenance. -/
namespace OLS3.Terminal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Vec where
  x : Int
  y : Int
  z : Int
  w : Int


noncomputable def plus (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.w+b.w⟩
noncomputable def times (s : Int) (a : Vec) : Vec := ⟨s*a.x,s*a.y,s*a.z,s*a.w⟩
noncomputable def modv (m : Int) (a : Vec) : Vec := ⟨a.x%m,a.y%m,a.z%m,a.w%m⟩
noncomputable def zeroMod (m : Int) (a : Vec) : Bool :=
  a.x%m == 0 && a.y%m == 0 && a.z%m == 0 && a.w%m == 0
structure Axis where
  u : Vec
  v : Vec
  f : Vec
  h : Vec
  g : Vec
  t : Vec
structure Vars where
  a : Int
  b : Int
  c : Int
  d : Int
structure Candidate where
  c : Int
  d : Int
  mat : Vec

noncomputable def axisMat (x : Axis) (p : Vars) :=
  plus x.u (plus (times p.a x.f) (times p.b x.h))
noncomputable def valid (m lam : Int) (x : Axis) (p : Vars) : Bool :=
  zeroMod m (plus (plus x.v (plus (times p.a x.g) (times p.b x.t)))
    (plus (times (-lam) (axisMat x p)) (plus (times p.c x.f) (times p.d x.h))))

/-- Every four-tuple in [0,2^q)^4, with no intermediate pruning. -/
noncomputable def good (x : Axis) (lam : Int) (q : Nat) : List Vars :=
  let rs := (List.range (2^q)).map Int.ofNat
  rs.flatMap (fun a => rs.flatMap (fun b => rs.flatMap (fun c =>
    (rs.map (fun d => Vars.mk a b c d)).filter (valid (2^q) lam x))))
noncomputable def cands (x : Axis) (lam : Int) (q : Nat) : List Candidate :=
  (good x lam q).map (fun p => ⟨p.c,p.d,modv (2^q) (axisMat x p)⟩)

/-- Standard alternating 8-term Pfaffian expanded in row-major indices. -/
noncomputable def pf (a b c : Vec) :=
  a.x*b.z*c.w - a.x*b.w*c.y - a.y*b.x*c.w + a.y*b.y*c.y -
  a.z*b.z*c.z + a.z*b.w*c.x + a.w*b.x*c.z - a.w*b.y*c.x

noncomputable def rowsOK (m : Int) (b c : Candidate) : Bool :=
  (b.c*c.mat.x+b.d*c.mat.y-c.c*b.mat.x-c.d*b.mat.z)%m == 0 &&
  (b.c*c.mat.z+b.d*c.mat.w-c.c*b.mat.y-c.d*b.mat.w)%m == 0

noncomputable def survives (lam : Int) (q : Nat) (a b c : Axis) : Bool :=
  let m : Int := 2^q
  let X := cands a lam q; let Y := cands b lam q; let Z := cands c lam q
  X.any (fun x => Y.any (fun y => Z.any (fun z =>
    pf x.mat y.mat z.mat % m == 0 && rowsOK m y z && rowsOK m z x && rowsOK m x y)))

theorem case01 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case02 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case03 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case04 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case05 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case06 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case07 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case08 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case09 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case10 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case11 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case12 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case13 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨1,1,1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩,⟨0,1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,1,1⟩,⟨0,-1,1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case14 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,1⟩,⟨-1,1,1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,-1,0,1⟩,⟨0,1,1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,-1,1⟩,⟨0,1,1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case15 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨-1,1,1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,-1,0,1⟩,⟨0,1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,-1,1⟩,⟨0,-1,1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case16 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨1,-1,-1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,1,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,1,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case17 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,1⟩,⟨-1,-1,-1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,-1,0,-1⟩,⟨0,-1,1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,-1,-1⟩,⟨0,1,-1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case18 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨-1,-1,-1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,-1,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,-1,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case19 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨1,1,1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩,⟨0,1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,1,1⟩,⟨0,-1,1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case20 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨-1,1,1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,-1,0,1⟩,⟨0,1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,-1,1⟩,⟨0,-1,1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case21 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨1,-1,-1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,1,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,1,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case22 : survives (-1) 1 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨-1,-1,-1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,-1,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,-1,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case23 : survives (-1) 3 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨0,1,1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨0,1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,0,1⟩,⟨0,-1,1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case24 : survives (-1) 2 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case25 : survives (-1) 3 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,0,-1⟩,⟨0,1,1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨0,1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨1,0,0,1⟩,⟨0,-1,1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case26 : survives (-1) 2 ⟨⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,-1,0,0⟩,⟨0,0,1,0⟩⟩ ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨-1,0,0,-1⟩,⟨0,-1,-1,0⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩⟩ = false := by decide +kernel

theorem case27 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case28 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case29 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case30 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case31 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,1,0⟩,⟨1,0,1,1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,1,-1,0⟩,⟨1,1,0,1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,1,1,1⟩,⟨-1,0,0,1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case32 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,1,0⟩,⟨1,0,-1,1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,1,-1,0⟩,⟨1,-1,0,1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,1,1,-1⟩,⟨-1,0,0,1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case33 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,-1,0⟩,⟨-1,0,1,-1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,-1,-1,0⟩,⟨-1,1,0,-1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,-1,-1,1⟩,⟨-1,0,0,-1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case34 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,-1,0⟩,⟨-1,0,-1,-1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,-1,-1,0⟩,⟨-1,-1,0,-1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,-1,-1,-1⟩,⟨-1,0,0,-1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case35 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,1,0⟩,⟨1,0,0,1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,1,-1,0⟩,⟨1,0,0,1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,1,1,0⟩,⟨-1,0,0,1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case36 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩,⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩,⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ = false := by decide +kernel

theorem case37 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case38 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case39 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case40 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case41 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case42 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case43 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case44 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case45 : pf ⟨1,0,0,0⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case46 : pf ⟨-1,0,0,0⟩ ⟨0,0,0,-1⟩ ⟨0,-1,0,0⟩ % 2 = 1 := by decide +kernel

theorem case47 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,-1,0,0⟩,⟨0,0,-1,0⟩,⟨1,1,0,1⟩,⟨0,1,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,0,-1,0⟩,⟨0,-1,0,0⟩,⟨1,0,1,1⟩,⟨0,0,1,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,-1⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨1,1,1,0⟩⟩ = false := by decide +kernel

theorem case48 : survives (-1) 1 ⟨⟨1,0,0,0⟩,⟨0,0,0,1⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨1,-1,0,1⟩,⟨0,1,0,0⟩⟩ ⟨⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩,⟨1,0,-1,1⟩,⟨0,0,1,0⟩⟩ ⟨⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,0⟩,⟨-1,1,1,0⟩⟩ = false := by decide +kernel

#print axioms case01
#print axioms case02
#print axioms case03
#print axioms case04
#print axioms case05
#print axioms case06
#print axioms case07
#print axioms case08
#print axioms case09
#print axioms case10
#print axioms case11
#print axioms case12
#print axioms case13
#print axioms case14
#print axioms case15
#print axioms case16
#print axioms case17
#print axioms case18
#print axioms case19
#print axioms case20
#print axioms case21
#print axioms case22
#print axioms case23
#print axioms case24
#print axioms case25
#print axioms case26
#print axioms case27
#print axioms case28
#print axioms case29
#print axioms case30
#print axioms case31
#print axioms case32
#print axioms case33
#print axioms case34
#print axioms case35
#print axioms case36
#print axioms case37
#print axioms case38
#print axioms case39
#print axioms case40
#print axioms case41
#print axioms case42
#print axioms case43
#print axioms case44
#print axioms case45
#print axioms case46
#print axioms case47
#print axioms case48
end OLS3.Terminal
