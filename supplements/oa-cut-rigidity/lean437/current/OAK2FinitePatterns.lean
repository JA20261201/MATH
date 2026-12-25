import Std

/-! A finite combinatorial check on equality patterns, not on the alphabet.
At a coordinate occupied by three cells, five possible equality types
suffice. Two middle words of a simple path must differ and lie in the
support, with all six candidate middle words satisfying two-coordinate
projection injectivity. -/
namespace OAK2FinitePatterns

abbrev Position := Fin 4
abbrev Cell := Fin 3
abbrev Kind := Fin 5
abbrev Order := Fin 6
abbrev Pattern := Position → Kind
abbrev Word := Position → Cell

/-- Canonical labels for the five equivalence relations on three elements:
000, 001, 010, 011, 012. -/
def label (p : Kind) (s : Cell) : Cell :=
  if s = 0 then 0 else if s = 1 then
    if p = 0 || p = 1 then 0 else 1
  else
    if p = 0 || p = 2 then 0 else if p = 4 then 2 else 1

def mkPattern (a b c d : Kind) : Pattern :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def pfirst (o : Order) : Cell :=
  if o = 0 || o = 1 then 0 else if o = 2 || o = 3 then 1 else 2

def psecond (o : Order) : Cell :=
  if o = 0 || o = 5 then 1 else if o = 1 || o = 3 then 2 else 0

def pthird (o : Order) : Cell :=
  if o = 0 || o = 2 then 2 else if o = 1 || o = 4 then 1 else 0

def left (c : Fin 3) (i : Position) : Bool :=
  (i.val == 0) || (i.val == c.val + 1)

def word (p : Pattern) (s : Cell) : Word := fun i => label (p i) s

def middle (p : Pattern) (c : Fin 3) (s t : Cell) : Word :=
  fun i => label (p i) (if left c i then s else t)

def firstMiddle (p : Pattern) (c : Fin 3) (o : Order) : Word :=
  middle p c (psecond o) (pfirst o)

def secondMiddle (p : Pattern) (c : Fin 3) (o : Order) : Word :=
  middle p c (pthird o) (psecond o)

def wordEq (x y : Word) : Bool :=
  (x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)

def agreeAtLeastTwo (x y : Word) : Bool :=
  ((x 0 == y 0) && (x 1 == y 1)) ||
  ((x 0 == y 0) && (x 2 == y 2)) ||
  ((x 0 == y 0) && (x 3 == y 3)) ||
  ((x 1 == y 1) && (x 2 == y 2)) ||
  ((x 1 == y 1) && (x 3 == y 3)) ||
  ((x 2 == y 2) && (x 3 == y 3))

def compatible (x y : Word) : Bool := !(agreeAtLeastTwo x y) || wordEq x y

def offOriginal (p : Pattern) (w : Word) : Bool :=
  !(wordEq w (word p 0)) && !(wordEq w (word p 1)) && !(wordEq w (word p 2))

def pathOk (p : Pattern) (c : Fin 3) (o : Order) : Bool :=
  let a := firstMiddle p c o
  let b := secondMiddle p c o
  !(wordEq a b) && offOriginal p a && offOriginal p b && compatible a b

def across (p : Pattern) (c d : Fin 3) (o q : Order) : Bool :=
  let a := firstMiddle p c o
  let b := secondMiddle p c o
  let x := firstMiddle p d q
  let y := secondMiddle p d q
  compatible a x && compatible a y && compatible b x && compatible b y

def possibleTriple (p : Pattern) (o q r : Order) : Bool :=
  pathOk p 0 o && pathOk p 1 q && across p 0 1 o q &&
  pathOk p 2 r && across p 0 2 o r && across p 1 2 q r

def orders : List Order := [0,1,2,3,4,5]

def possible (p : Pattern) : Bool :=
  orders.any fun o => pathOk p 0 o &&
    orders.any fun q => pathOk p 1 q && across p 0 1 o q &&
      orders.any fun r => pathOk p 2 r && across p 0 2 o r && across p 1 2 q r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_pattern : ∀ a b c d : Kind, possible (mkPattern a b c d) = false := by decide

end OAK2FinitePatterns

#print axioms OAK2FinitePatterns.no_pattern
