import Std

/- lem:farey. The two endpoint errors are stored as positive integers.
   All estimates are cross-multiplied; q ≥ 2 guarantees a positive numerator. -/
namespace Farey

variable {T m h q t K a b c d v w : Nat}

theorem remainderBound (et : T = (q-1)*m+t)
    (rot : ∀ j, 0 < j → j*h < m → j*T/m ≤ (q-1)*j+q*(j*T%m))
    {j : Nat} (hj : 0 < j) (small : j*h < m) :
    j*t ≤ (q*m+1)*(j*T%m) := by
  have eq := Nat.div_add_mod (j*T) m
  have bd := Nat.mul_le_mul_left m (rot j hj small)
  have ee := congrArg (fun x => j*x) et
  grind

theorem refineBracket
    (avoid : ∀ j, 0 < j → j ≤ K → 0 < j*T%m)
    (fuel : Nat) (enough : K < b+d+fuel)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (bk : b ≤ K) (dk : d ≤ K)
    (hv : 0 < v) (hw : 0 < w)
    (lo : b*T = m*a+v) (hi : m*c = d*T+w)
    (det : b*c = a*d+1) (err : d*v+b*w=m) :
    ∃ A B C D V W : Nat, 0 < A ∧ 0 < B ∧ 0 < D ∧ B ≤ K ∧ D ≤ K ∧ K < B+D ∧
      0 < V ∧ 0 < W ∧ B*T = m*A+V ∧ m*C = D*T+W ∧
      B*C = A*D+1 ∧ D*V+B*W=m := by
  induction fuel generalizing a b c d v w with
  | zero => exact ⟨a,b,c,d,v,w,ha,hb,hd,bk,dk,by omega,hv,hw,lo,hi,det,err⟩
  | succ n ih =>
    by_cases done : K < b+d
    · exact ⟨a,b,c,d,v,w,ha,hb,hd,bk,dk,done,hv,hw,lo,hi,det,err⟩
    have ne : v ≠ w := by
      intro e
      have z := avoid (b+d) (by omega) (by omega)
      have E : (b+d)*T = m*(a+c) := by grind
      rw [E, Nat.mul_mod_right] at z
      omega
    by_cases left : w < v
    · have sub : v = w + (v-w) := by omega
      exact ih (a := a+c) (b := b+d) (c := c) (d := d) (v := v-w) (w := w)
        (by omega) (by omega) (by omega) hd (by omega) dk (by omega) hw
        (by grind) hi (by grind) (by grind)
    · have sub : w = v + (w-v) := by omega
      exact ih (a := a) (b := b) (c := a+c) (d := b+d) (v := v) (w := w-v)
        (by omega) ha hb (by omega) bk (by omega) hv (by omega)
        lo (by grind) (by grind) (by grind)

theorem bracket (hm : 0 < m) (mt : m ≤ T) (hk : 1 ≤ K)
    (avoid : ∀ j, 0 < j → j ≤ K → 0 < j*T%m) :
    ∃ A B C D V W : Nat, 0 < A ∧ 0 < B ∧ 0 < D ∧ B ≤ K ∧ D ≤ K ∧ K < B+D ∧
      0 < V ∧ 0 < W ∧ B*T = m*A+V ∧ m*C = D*T+W ∧
      B*C = A*D+1 ∧ D*V+B*W=m := by
  have ha : 1 ≤ T/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using mt)
  have hv : 0 < T%m := by simpa using avoid 1 (by decide) hk
  have lt := Nat.mod_lt T hm
  have eq := Nat.div_add_mod T m
  exact refineBracket (a := T/m) (b := 1) (c := T/m+1) (d := 1)
    (v := T%m) (w := m-T%m) avoid K (by omega) ha (by decide) (by decide)
    hk hk hv (by omega) (by simpa using eq.symm)
    (by rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)
    (by simp) (by simp; omega)

theorem smallEndpoint {A B L e : Nat} (hp : 0 < L) (bl : B ≤ L)
    (size : m ≤ (B+L)*h) (eb : L*e ≤ m)
    (product : B*L*t ≤ (q*m+1)*m)
    (atop : A*m ≤ B*T+e) (btop : B*T ≤ A*m+e) :
    A*m ≤ B*T+2*h ∧ B*T ≤ A*m+2*h ∧ B*t ≤ 2*h*(q*m+1) := by
  have ms : m ≤ 2*h*L := by
    have le := Nat.mul_le_mul_right h bl
    grind
  have es := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_comm e L ▸ eb : e*L ≤ m) ms) hp
  refine ⟨by omega, by omega, Nat.le_of_mul_le_mul_right ?_ hp⟩
  have mul := Nat.mul_le_mul_left (q*m+1) ms
  grind

theorem selectEndpoint (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hv : 0 < v) (hw : 0 < w)
    (lo : b*T = m*a+v) (hi : m*c = d*T+w) (err : d*v+b*w=m)
    (size : m ≤ (b+d)*h) (r : b*t ≤ (q*m+1)*v) :
    ∃ A B : Nat, 0 < A ∧ 0 < B ∧ B = min b d ∧
      A*m ≤ B*T+2*h ∧ B*T ≤ A*m+2*h ∧ B*t ≤ 2*h*(q*m+1) := by
  have prod : b*d*t ≤ (q*m+1)*m := by
    have h1 := Nat.mul_le_mul_left d r
    have h2 := Nat.mul_le_mul_left (q*m+1) (show d*v ≤ m by omega)
    grind
  by_cases bd : b ≤ d
  · exact ⟨a,b,ha,hb,(Nat.min_eq_left bd).symm,
      smallEndpoint (e := v) hd bd size (by omega) prod (by grind) (by grind)⟩
  · have hc : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro z
      have cz : c = 0 := by omega
      rw [cz, Nat.mul_zero] at hi
      omega
    have db : d ≤ b := by omega
    exact ⟨c,d,hc,hd,(Nat.min_eq_right db).symm,
      smallEndpoint (e := w) hb db (by grind) (by omega) (by grind) (by grind) (by grind)⟩

theorem numeratorBound {A B : Nat} (hm : 0 < m) (tt : t ≤ T)
    (e : A*m ≤ B*T+2*h) (r : B*t ≤ 2*h*(q*m+1)) :
    A*t ≤ 2*h*(q+2)*T := by
  have h1 := Nat.mul_le_mul_right t e
  have h2 := Nat.mul_le_mul_right T r
  have h3 := Nat.mul_le_mul_left (2*h) tt
  have h4 := Nat.mul_le_mul_left (2*h*T) (show 1 ≤ m from hm)
  apply Nat.le_of_mul_le_mul_right _ hm
  grind

theorem farey (hq : 2 ≤ q) (hh : 0 < h) (hm : h < m) (ht : 0 < t)
    (et : T = (q-1)*m+t)
    (rot : ∀ j, 0 < j → j*h < m → j*T/m ≤ (q-1)*j+q*(j*T%m)) :
    ∃ A B : Nat, 0 < A ∧ 0 < B ∧ B ≤ (m-1)/h ∧
      A*m ≤ B*T+2*h ∧ B*T ≤ A*m+2*h ∧
      B*t ≤ 2*h*(q*m+1) ∧ A*t ≤ 2*h*(q+2)*T := by
  let K := (m-1)/h
  have mt : m ≤ T := by
    have ge := Nat.mul_le_mul_right m (show 1 ≤ q-1 by omega)
    rw [Nat.one_mul] at ge
    omega
  have hk : 1 ≤ K := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have bound : ∀ j, 0 < j → j ≤ K → j*t ≤ (q*m+1)*(j*T%m) := by
    intro j hj jk
    have sm := (Nat.le_div_iff_mul_le hh).mp jk
    exact remainderBound et rot hj (by omega)
  have avoid : ∀ j, 0 < j → j ≤ K → 0 < j*T%m := by
    intro j hj jk
    have bd := bound j hj jk
    have pos := Nat.mul_pos hj ht
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at bd
    omega
  obtain ⟨a,b,c,d,v,w,ha,hb,hd,bk,_,sum,hv,hw,lo,hi,_,err⟩ :=
    bracket (by omega) mt hk avoid
  have size := (Nat.div_lt_iff_lt_mul hh).mp sum
  have lt : v < m := by
    have le1 := Nat.mul_le_mul_right v hd
    have le2 := Nat.mul_pos hb hw
    rw [Nat.one_mul] at le1
    omega
  have r := bound b hb bk
  rw [lo, Nat.mul_add_mod, Nat.mod_eq_of_lt lt] at r
  obtain ⟨A,B,hA,hB,Bmin,e,u,bt⟩ :=
    selectEndpoint (h := h) ha hb hd hv hw lo hi err (by omega) r
  exact ⟨A,B,hA,hB,by change B ≤ K; omega,e,u,bt,numeratorBound (by omega) (by omega) e bt⟩

end Farey

#print axioms Farey.remainderBound
#print axioms Farey.refineBracket
#print axioms Farey.bracket
#print axioms Farey.smallEndpoint
#print axioms Farey.selectEndpoint
#print axioms Farey.numeratorBound
#print axioms Farey.farey
