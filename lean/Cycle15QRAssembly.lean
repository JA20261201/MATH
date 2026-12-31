import Cycle15QRFrame
import Cycle14QRChord

/- Two-exponent matrix transfer assembly. The remaining imported mathematical
inputs are visible hypotheses: the single-minor estimates at a and b and the
construction of the corresponding orthonormal test lists with prescribed masses. -/
open Lean.Grind Std
open Cycle15.QRFrame
namespace Cycle15.QRAssembly
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K] {I J : Type}
open OrderedRing

def scale (c : K) (ts : List (Test I J K)) := ts.map (fun z => (c*z.1,z.2))

theorem scale_mass (c : K) (ts : List (Test I J K)) :
    mass (scale c ts) = c * mass ts := by
  unfold scale mass
  rw [total_map,total_mul]

theorem scale_mix (c : K) (ts : List (Test I J K)) (i : I) (j : J) :
    mix (scale c ts) i j = c * mix ts i j := by
  induction ts with
  | nil => change (0:K) = c*0; grind
  | cons z zs ih =>
    change c*z.1*matOf z.2 i j + mix (scale c zs) i j = c*(z.1*matOf z.2 i j + mix zs i j)
    grind

theorem scale_valid (xs : List I) (ys : List J) (c : K) (ts : List (Test I J K))
    (hc : 0 ≤ c) (h : Valid xs ys ts) : Valid xs ys (scale c ts) := by
  intro z hz
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
  subst z
  exact ⟨mul_nonneg hc (h w hw).1, (h w hw).2⟩

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem scale_ranks (c r : K) (ts : List (Test I J K))
    (h : ∀ z ∈ ts, countK z.2.length ≤ r) :
    ∀ z ∈ scale c ts, countK z.2.length ≤ r := by
  intro z hz
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
  subst z
  exact h w hw

theorem matrix_square (xs : List I) (ys : List J) (c : K) (W Z : I → J → K) :
    2*c*frob xs ys W Z ≤ c^2*frob xs ys W W + frob xs ys Z Z := by
  have hp (i : I) : total ys (fun j => (2*c)*(W i j*Z i j)) ≤
        total ys (fun j => c^2*(W i j*W i j) + Z i j*Z i j) := by
    apply total_mono; intro j _
    have hh := sq_nonneg (a:=c*W i j-Z i j)
    grind
  have hp2 (i : I) : (2*c)*total ys (fun j => W i j*Z i j) ≤
      c^2*total ys (fun j => W i j*W i j)+total ys (fun j => Z i j*Z i j) := by
    have h := hp i
    rw [total_mul,total_add,total_mul] at h
    exact h
  have h := total_mono xs _ _ (fun i _ => hp2 i)
  rw [total_mul,total_add,total_mul] at h
  exact h

theorem two_stage (xs : List I) (ys : List J) (W : I → J → K)
    (as bs : List (Test I J K)) (H Da Db r s L m t g : K)
    (hL : 0 < L) (ht : 0 ≤ t) (hu : t ≤ 1)
    (va : Valid xs ys as) (vb : Valid xs ys bs)
    (ra : ∀ z ∈ as, countK z.2.length ≤ r) (rb : ∀ z ∈ bs, countK z.2.length ≤ s)
    (ma : mass as = 2*L-m*t) (mb : mass bs = 2*L-m*t+m)
    (qa : H*Da ≤ r*(L-mass as) + frob xs ys W (mix as) + g*frob xs ys W W)
    (qb : H*Db ≤ s*(L-mass bs) + frob xs ys W (mix bs) + g*frob xs ys W W) :
    H*((1-t)*Da+t*Db) + (r-s)*Cycle14.QRChord.gamma L m t ≤
      (L+g)*frob xs ys W W := by
  let Z := fun i j => mix (scale (1-t) as) i j + mix (scale t bs) i j
  have hv := joint_test_norm xs ys (scale (1-t) as) (scale t bs) r s
    (scale_valid xs ys (1-t) as (OrderedAdd.sub_nonneg_iff.mpr hu) va)
    (scale_valid xs ys t bs ht vb) (scale_ranks (1-t) r as ra) (scale_ranks t s bs rb)
  change frob xs ys Z Z ≤ _ at hv
  rw [scale_mass,scale_mass] at hv
  have hWZ : frob xs ys W Z = (1-t)*frob xs ys W (mix as) + t*frob xs ys W (mix bs) := by
    have e1 : Z = fun i j => (1-t)*mix as i j + t*mix bs i j := by
      funext i j; dsimp [Z]; rw [scale_mix,scale_mix]
    rw [e1,frob_add_right,frob_scale_right,frob_scale_right]
  have sq := matrix_square xs ys (2*L) W Z
  rw [hWZ] at sq
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  have hrec := Field.mul_inv_cancel (a:=(4:K)*L) (by grind)
  let B := s*((1-t)*mass as+t*mass bs)^2 + (r-s)*((1-t)*mass as)^2
  have e : (1-t)*frob xs ys W (mix as) + t*frob xs ys W (mix bs) ≤
      L*frob xs ys W W + B/(4*L) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (a:=_) (b:=_) hp).mp
    have hb : (4*L)*(B/(4*L))=B := by grind [Field.div_eq_mul_inv]
    change frob xs ys Z Z ≤ B at hv
    grind
  have wa := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hu) (OrderedAdd.sub_nonneg_iff.mpr qa)
  have wb := mul_nonneg ht (OrderedAdd.sub_nonneg_iff.mpr qb)
  have rem := Cycle14.QRChord.remainder_exact L m t r s hL
  unfold Cycle14.QRChord.remainder at rem
  dsimp only at rem
  dsimp only [B] at e
  rw [ma,mb] at e
  rw [ma] at wa
  rw [mb] at wb
  grind

#print axioms scale_mass
#print axioms scale_mix
#print axioms scale_valid
#print axioms scale_ranks
#print axioms matrix_square
#print axioms two_stage
end Cycle15.QRAssembly
