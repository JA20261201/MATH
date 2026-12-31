import Cycle15CubicSocle

/-! The explicit arithmetic obstruction for the (1,2,4) cubic. -/
namespace Cycle15PrimitiveCubic

private theorem cube_even {x a : Int} (h : x*x*x+2*a=0) : ∃ t, x=2*t := by
  let t := x/2
  have hc : x=2*t ∨ x=2*t+1 := by dsimp [t]; omega
  rcases hc with he|ho
  · exact ⟨t,he⟩
  · rw [ho] at h
    have e : 2*(4*t*t*t+6*t*t+3*t+a) = -1 := by grind only
    omega

theorem triple_even {x y z : Int} (h : x*x*x+2*(y*y*y)+4*(z*z*z)=0) :
    ∃ a b c, x=2*a ∧ y=2*b ∧ z=2*c ∧ a*a*a+2*(b*b*b)+4*(c*c*c)=0 := by
  obtain ⟨a,ha⟩ := cube_even (x:=x) (a:=y*y*y+2*z*z*z) (by grind)
  obtain ⟨b,hb⟩ := cube_even (x:=y) (a:=2*a*a*a+z*z*z) (by grind)
  obtain ⟨c,hc⟩ := cube_even (x:=z) (a:=a*a*a+2*b*b*b) (by grind)
  exact ⟨a,b,c,ha,hb,hc,by grind⟩

theorem integer_anisotropic (x y z : Int) (h : x*x*x+2*(y*y*y)+4*(z*z*z)=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let n := x.natAbs+y.natAbs+z.natAbs
  have go : ∀ (m : Nat) (x y z : Int), x.natAbs+y.natAbs+z.natAbs=m →
        x*x*x+2*(y*y*y)+4*(z*z*z)=(0:Int) → x=0 ∧ y=0 ∧ z=0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x y z hsum eqn
      obtain ⟨a,b,c,ha,hb,hc,hsmall⟩ := triple_even eqn
      rw [ha,hb,hc,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at hsum
      change 2*a.natAbs + 2*b.natAbs + 2*c.natAbs = m at hsum
      by_cases hm : m=0
      · have h1 : a.natAbs=0 := by omega
        have h2 : b.natAbs=0 := by omega
        have h3 : c.natAbs=0 := by omega
        simp [ha,hb,hc,Int.natAbs_eq_zero.mp h1,Int.natAbs_eq_zero.mp h2,Int.natAbs_eq_zero.mp h3]
      · obtain ⟨aa,bb,cc⟩ := ih (a.natAbs+b.natAbs+c.natAbs) (by omega) a b c rfl hsmall
        simp [ha,hb,hc,aa,bb,cc]
  exact go n x y z rfl h

private theorem mul_den (x : Rat) : x * (x.den : Rat) = (x.num : Rat) := by
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
  exact (congrArg (fun t : Rat => t * (x.den:Rat)) e.symm).trans
    (Rat.div_mul_cancel (fun h => x.den_nz (Rat.natCast_eq_zero_iff.mp h)))

theorem rational_anisotropic (x y z : Rat) (h : x*x*x+2*(y*y*y)+4*(z*z*z)=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let D : Rat := (x.den:Rat)*(y.den:Rat)*(z.den:Rat)
  let a : Int := x.num*(y.den:Int)*(z.den:Int)
  let b : Int := y.num*(x.den:Int)*(z.den:Int)
  let c : Int := z.num*(x.den:Int)*(y.den:Int)
  have ax : (a:Rat)=x*D := by
    change ((x.num*(y.den:Int)*(z.den:Int):Int):Rat) = x * ((x.den:Rat)*(y.den:Rat)*(z.den:Rat))
    rw [Rat.intCast_mul,Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast, ← mul_den x]; grind
  have byy : (b:Rat)=y*D := by
    change ((y.num*(x.den:Int)*(z.den:Int):Int):Rat) = y * ((x.den:Rat)*(y.den:Rat)*(z.den:Rat))
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,← mul_den y]; grind
  have cz : (c:Rat)=z*D := by
    change ((z.num*(x.den:Int)*(y.den:Int):Int):Rat) = z * ((x.den:Rat)*(y.den:Rat)*(z.den:Rat))
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,← mul_den z]; grind
  have heq : a*a*a+2*(b*b*b)+4*(c*c*c)=0 := by
    apply Rat.intCast_eq_zero_iff.mp
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,ax,byy,cz]
    have hh := congrArg (fun t:Rat => t*(D*D*D)) h
    grind
  obtain ⟨ha,hb,hc⟩ := integer_anisotropic a b c heq
  have dx : (x.den : Rat) ≠ 0 := fun e => x.den_nz (Rat.natCast_eq_zero_iff.mp e)
  have dy : (y.den : Rat) ≠ 0 := fun e => y.den_nz (Rat.natCast_eq_zero_iff.mp e)
  have dz : (z.den : Rat) ≠ 0 := fun e => z.den_nz (Rat.natCast_eq_zero_iff.mp e)
  have hD : D ≠ 0 := by unfold D; grind [Rat.mul_eq_zero]
  simp [ha,hb,hc] at ax byy cz
  grind
#print axioms triple_even
#print axioms integer_anisotropic
#print axioms rational_anisotropic

open Cycle14Diagonal Cycle15Cyclic Cycle15Cubic
/-- The order-three case also forces full support; unlike the higher
arity case, transfer cannot then be used to conclude N=0 in general. -/
theorem cubic_fullSupport {d} {B : V d → V d → V d → Unit → Rat}
    {N : V d → V d} {v w : V d} (hl : FirstLinear B)
    (hm : ∀ x y z c, B (N x) y z c = B x y (N z) c)
    (hc : ∀ x, Generated N v x)
    (sep : ∀ y y', (∀ x z c, B x y z c = B x y' z c) → y = y')
    (hs : ∀ y z c, B v y z c = pairing w y z) : ∀ j, w j ≠ 0 := by
  intro j hw
  have e : (basis j : V d) = vz d := by
    apply cyclic_contraction_separates hl hm hc sep
    intro z c
    rw [hs,hs]
    unfold pairing
    apply congrArg (finSum d)
    funext i
    by_cases hi : i = j
    · subst i; simp [hw, vz]
    · simp [basis,hi,vz]
  have bad := congrFun e j
  simp [vz,basis] at bad

def weights124 (i : Fin 3) : Rat := if i.val = 0 then 1 else if i.val = 1 then 2 else 4

/-- The cyclic datum actually produced in the critical flag, if available,
cannot exist for this rational target. No nonzero/full-support coordinate
is assumed for the witness: it is proved from cyclic contraction. -/
theorem no124_cyclic_socle_data
    {B : V 3 → V 3 → V 3 → Unit → Rat} {N : V 3 → V 3} {v w h : V 3}
    (hl : FirstLinear B)
    (hm12 : ∀ x y z c, B (N x) y z c = B x (N y) z c)
    (hm13 : ∀ x y z c, B (N x) y z c = B x y (N z) c)
    (hc : ∀ x, Generated N v x)
    (sep : ∀ y y', (∀ x z c, B x y z c = B x y' z c) → y = y')
    (hs : ∀ y z c, B v y z c = pairing w y z)
    (hn : ∀ x, iter N 3 x = vz 3)
    (c : Rat) (hh : h = scale c (iter N 2 v))
    (hw : ∀ i, w i = -(weights124 i * h i)) : False := by
  have hfull := cubic_fullSupport hl hm13 hc sep hs
  have hm : ∀ x y, pairing w (N x) y = pairing w x (N y) :=
    fun x y => (hs _ _ ()).symm.trans
      (((hm12 v x y ()).symm.trans (hm13 v x y ())).trans (hs _ _ ()))
  have e := socle_cubic_vanishes hm hn (by decide) v c hh hw
  change 1*h 0*h 0*h 0 + (2*h 1*h 1*h 1 + (4*h 2*h 2*h 2 + 0)) = 0 at e
  have ⟨h0,_,_⟩ := rational_anisotropic (h 0) (h 1) (h 2) (by grind)
  have e0 := hw 0
  exact hfull 0 (by rw [e0,h0]; grind)

#print axioms cubic_fullSupport
#print axioms no124_cyclic_socle_data
end Cycle15PrimitiveCubic
