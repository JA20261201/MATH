import Lean

-- Conditional integer deductions from the bordered pairing and mixed glue,
-- plus an actual finite-list aggregation lemma. Not a Lean matrix proof.
namespace Cycle77DoubleNull

theorem cross_floor (g j c h e B vD L e0 : Int)
    (hp : g+j≤c+h+e) (ht : h≤vD)
    (hB : 2*e≤B) (he : e0≤e) (hL : L=B+vD) :
    g+j-c+e0≤L := by omega

theorem glue_floor (S O R J x m w V L : Int)
    (hS : 2*R+x≤S) (hO : 0≤O)
    (hJ : J=R+30-w-m) (hb : S+O≤2*J+V-4+L) :
    2*m+2*(w-30)+x+4-V≤L := by omega

theorem local_length (S E : Int) (h : S≤2*(E-32)) :
    64+S≤2*E := by omega

theorem aggregate_blocks (xs : List (Int × Int))
    (h : ∀ p ∈ xs, p.1≤2*p.2) :
    (xs.map Prod.fst).sum≤2*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1≤2*p.2 := h p (by simp)
    have htail : ∀ x ∈ ps, x.1≤2*x.2 := by
      intro x hx
      exact h x (by simp [hx])
    have ht := ih htail
    simp only [List.map_cons,List.sum_cons]
    omega

theorem coupled_plateau (h E Ediag Eoff L Ldiag : Int)
    (hE : E=Ediag+Eoff) (hcap : 32*h≤L)
    (hcomp : L≤Ldiag+2*Eoff) (hdiag : Ldiag≤2*Ediag) :
    16*h≤E := by omega

theorem counterexample_block (h E Ediag Eoff L Ldiag : Int)
    (hE : E=Ediag+Eoff) (hcap : 32*h≤L)
    (hcomp : L≤Ldiag+2*Eoff) (hbad : E<16*h) :
    2*Ediag<Ldiag := by omega

end Cycle77DoubleNull

#print axioms Cycle77DoubleNull.cross_floor
#print axioms Cycle77DoubleNull.glue_floor
#print axioms Cycle77DoubleNull.local_length
#print axioms Cycle77DoubleNull.aggregate_blocks
#print axioms Cycle77DoubleNull.coupled_plateau
#print axioms Cycle77DoubleNull.counterexample_block
