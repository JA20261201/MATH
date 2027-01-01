import Std

/-!
The degree-five jet obstruction for X^2+Y^3+Z^5.
This file encodes the actual coefficients of powers of arcs with zero
constant term, not a list of numerical conclusions. Only ring zero laws,
a multiplicative unit and absence of zero divisors are needed in the
coefficient proof. The formal implicit-function step, numerical semigroup
ring and global geometric application are not formalized here.
-/

namespace JetObstruction

structure RingData (K : Type) [Zero K] [One K] [Add K] [Mul K] where
  zeroAdd : ∀ a : K, 0 + a = a
  addZero : ∀ a : K, a + 0 = a
  zeroMul : ∀ a : K, 0 * a = 0
  mulZero : ∀ a : K, a * 0 = 0
  oneMul : ∀ a : K, 1 * a = a
  mulOne : ∀ a : K, a * 1 = a
  noZeroDivisors : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0

variable {K : Type} [Zero K] [One K] [Add K] [Mul K]

-- Arc coefficients through order four. Order five coefficients of the
-- individual arcs cannot affect orders <=5 in powers with no constant term.
structure Arc where
  x1 : K
  x2 : K
  x3 : K
  x4 : K

-- The following sums list every ordered decomposition of the indicated
-- degree into positive parts: (1,1), (1,2)/(2,1), etc.
-- No coefficient is omitted, even in positive characteristic.
def square2 (x : Arc (K := K)) : K := x.x1*x.x1
def square3 (x : Arc (K := K)) : K := x.x1*x.x2 + x.x2*x.x1
def square4 (x : Arc (K := K)) : K :=
  (x.x1*x.x3 + x.x2*x.x2) + x.x3*x.x1
def square5 (x : Arc (K := K)) : K :=
  ((x.x1*x.x4 + x.x2*x.x3) + x.x3*x.x2) + x.x4*x.x1

def cube3 (y : Arc (K := K)) : K := (y.x1*y.x1)*y.x1
def cube4 (y : Arc (K := K)) : K :=
  ((y.x1*y.x1)*y.x2 + (y.x1*y.x2)*y.x1) + (y.x2*y.x1)*y.x1
def cube5 (y : Arc (K := K)) : K :=
  ((((y.x1*y.x1)*y.x3 + (y.x1*y.x3)*y.x1) + (y.x3*y.x1)*y.x1) +
      (y.x1*y.x2)*y.x2) + ((y.x2*y.x1)*y.x2 + (y.x2*y.x2)*y.x1)
def fifth5 (z : Arc (K := K)) : K :=
  (((z.x1*z.x1)*z.x1)*z.x1)*z.x1

-- These are exactly the t^2,t^3,t^4,t^5 coefficients of X^2+Y^3+Z^5.
def coeff2 (x : Arc (K := K)) : K := square2 x
def coeff3 (x y : Arc (K := K)) : K := square3 x + cube3 y
def coeff4 (x y : Arc (K := K)) : K := square4 x + cube4 y
def coeff5 (x y z : Arc (K := K)) : K := (square5 x + cube5 y) + fifth5 z

theorem square_zero (D : RingData K) (a : K) (h : a*a = 0) : a = 0 :=
  (D.noZeroDivisors a a h).elim id id

theorem cube_zero (D : RingData K) (a : K) (h : (a*a)*a = 0) : a = 0 := by
  rcases D.noZeroDivisors _ _ h with h' | h'
  · exact square_zero D a h'
  · exact h'

theorem fifth_zero (D : RingData K) (a : K)
    (h : (((a*a)*a)*a)*a = 0) : a = 0 := by
  rcases D.noZeroDivisors _ _ h with h' | h'
  · rcases D.noZeroDivisors _ _ h' with h'' | h''
    · exact cube_zero D a h''
    · exact h''
  · exact h'

theorem all_tangents_zero (D : RingData K) (x y z : Arc (K := K))
    (h2 : coeff2 x = 0)
    (h3 : coeff3 x y = 0)
    (h4 : coeff4 x y = 0)
    (h5 : coeff5 x y z = 0) :
    x.x1 = 0 ∧ y.x1 = 0 ∧ z.x1 = 0 ∧ x.x2 = 0 := by
  have hx : x.x1 = 0 := square_zero D _ h2
  have hy3 : (y.x1*y.x1)*y.x1 = 0 := by
    simpa [coeff3, square3, cube3, hx, D.zeroMul, D.mulZero,
      D.zeroAdd, D.addZero] using h3
  have hy : y.x1 = 0 := cube_zero D _ hy3
  have hx22 : x.x2*x.x2 = 0 := by
    simpa [coeff4, square4, cube4, hx, hy, D.zeroMul, D.mulZero,
      D.zeroAdd, D.addZero] using h4
  have hx2 : x.x2 = 0 := square_zero D _ hx22
  have hz5 : (((z.x1*z.x1)*z.x1)*z.x1)*z.x1 = 0 := by
    simpa [coeff5, square5, cube5, fifth5, hx, hx2, hy,
      D.zeroMul, D.mulZero, D.zeroAdd, D.addZero] using h5
  exact ⟨hx, hy, fifth_zero D _ hz5, hx2⟩

-- A smooth formal arc would have at least one nonzero tangent coefficient.
theorem no_smooth_arc (D : RingData K) (x y z : Arc (K := K))
    (h2 : coeff2 x = 0) (h3 : coeff3 x y = 0)
    (h4 : coeff4 x y = 0) (h5 : coeff5 x y z = 0)
    (smooth : x.x1 ≠ 0 ∨ y.x1 ≠ 0 ∨ z.x1 ≠ 0) : False := by
  obtain ⟨hx,hy,hz,_⟩ := all_tangents_zero D x y z h2 h3 h4 h5
  exact smooth.elim (fun h => h hx) (fun h => h.elim (fun h' => h' hy) (fun h' => h' hz))

/-! The linear row obstruction after the X coefficient matrix is normalized
to the identity. The quadratic determinant identity forces trace=0 and
a*d=b*c for each Y and Z coefficient matrix. We need only these two
coefficient consequences, not the full determinant polynomial identity. -/

structure Matrix2 where
  a : K
  b : K
  c : K
  d : K

def Nonzero (M : Matrix2 (K := K)) : Prop :=
  M.a ≠ 0 ∨ M.b ≠ 0 ∨ M.c ≠ 0 ∨ M.d ≠ 0

theorem offdiag_nonzero (D : RingData K) (M : Matrix2 (K := K))
    (trace : M.a + M.d = 0) (det : M.a*M.d = M.b*M.c)
    (nonzero : Nonzero M) : M.b ≠ 0 ∨ M.c ≠ 0 := by
  by_cases hb : M.b = 0
  · by_cases hc : M.c = 0
    · have had : M.a*M.d = 0 := by
        simpa [hb, hc, D.zeroMul] using det
      have ha0 : M.a = 0 ∧ M.d = 0 := by
        rcases D.noZeroDivisors _ _ had with ha | hd
        · exact ⟨ha, by simpa [ha, D.zeroAdd] using trace⟩
        · exact ⟨by simpa [hd, D.addZero] using trace, hd⟩
      exact False.elim (nonzero.elim (fun h => h ha0.1)
        (fun h => h.elim (fun h' => h' hb)
          (fun h' => h'.elim (fun h'' => h'' hc) (fun h'' => h'' ha0.2))))
    · exact Or.inr hc
  · exact Or.inl hb

-- Independence of two linear forms in three variables by coefficients.
-- The first has X-coefficient one, the second zero, and its Y/Z
-- coefficients are not both zero. Over a field this is ordinary
-- linear independence of the two gradients.
theorem independent_rows (D : RingData K)
    (a b c d : K) (nonzero : c ≠ 0 ∨ d ≠ 0)
    (s t : K) (hx : s*1 + t*0 = 0)
    (hy : s*a + t*c = 0) (hz : s*b + t*d = 0) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by simpa [D.mulOne,D.mulZero,D.addZero] using hx
  have htc : t*c = 0 := by simpa [hs,D.zeroMul,D.zeroAdd] using hy
  have htd : t*d = 0 := by simpa [hs,D.zeroMul,D.zeroAdd] using hz
  refine ⟨hs, ?_⟩
  rcases nonzero with hc | hd
  · exact (D.noZeroDivisors _ _ htc).resolve_right hc
  · exact (D.noZeroDivisors _ _ htd).resolve_right hd

def IndependentWithX (a b c d : K) : Prop :=
  ∀ s t : K, s*1+t*0=0 → s*a+t*c=0 → s*b+t*d=0 → s=0 ∧ t=0

-- If either other coefficient matrix is nonzero, at least one row,
-- ordered with its own X-containing entry first, has independent
-- linear parts. Thus formal implicit function theory supplies a
-- smooth common-zero arc for that row.
theorem normalized_matrix_independent_row (D : RingData K)
    (Y Z : Matrix2 (K := K))
    (traceY : Y.a + Y.d = 0) (detY : Y.a*Y.d = Y.b*Y.c)
    (traceZ : Z.a + Z.d = 0) (detZ : Z.a*Z.d = Z.b*Z.c)
    (nonzero : Nonzero Y ∨ Nonzero Z) :
    IndependentWithX Y.a Z.a Y.b Z.b ∨
      IndependentWithX Y.d Z.d Y.c Z.c := by
  have ho : (Y.b ≠ 0 ∨ Z.b ≠ 0) ∨ (Y.c ≠ 0 ∨ Z.c ≠ 0) := by
    rcases nonzero with hy | hz
    · rcases offdiag_nonzero D Y traceY detY hy with hb | hc
      · exact Or.inl (Or.inl hb)
      · exact Or.inr (Or.inl hc)
    · rcases offdiag_nonzero D Z traceZ detZ hz with hb | hc
      · exact Or.inl (Or.inr hb)
      · exact Or.inr (Or.inr hc)
  rcases ho with hb | hc
  · exact Or.inl (independent_rows D _ _ _ _ hb)
  · exact Or.inr (independent_rows D _ _ _ _ hc)

#print axioms square_zero
#print axioms cube_zero
#print axioms fifth_zero
#print axioms all_tangents_zero
#print axioms no_smooth_arc
#print axioms offdiag_nonzero
#print axioms independent_rows
#print axioms normalized_matrix_independent_row

end JetObstruction
