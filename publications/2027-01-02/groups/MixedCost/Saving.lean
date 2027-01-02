import Std

/- Mixed finite strings. Fin n is zero-based: index 0 is the head.
   The odd pair is (z,x), the even pair (y,v). Only the scalar
   identities actually used are assumed. -/
namespace Saving

variable {K : Type} {H l D n : Nat}

def edge (a b : Fin n → K) : Prop :=
  ∀ (i : Nat) (h : i+1 < n), b ⟨i+1,h⟩ = a ⟨i,by omega⟩

def insertP [Neg K] (hl : l ≤ H) (x : Fin (H+D) → K) :
    (Fin H → K) × (Fin (l+D) → K) :=
  (fun i => -x ⟨i.val+D,by omega⟩, fun j => x ⟨j.val,by omega⟩)

def readQ [Add K] (hl : l ≤ H) (b : (Fin H → K) × (Fin (l+D) → K)) :
    Fin l → K :=
  fun i => b.1 ⟨i.val, by omega⟩ + b.2 ⟨i.val+D, by omega⟩

def p [Neg K] (hl : l ≤ H) (a : (Fin l → K) × (Fin (H+D) → K)) :
    (Fin H → K) × (Fin (l+D) → K) := insertP hl a.2

def q [Add K] [Zero K] (hl : l ≤ H) (b : (Fin H → K) × (Fin (l+D) → K)) :
    (Fin l → K) × (Fin (H+D) → K) := (readQ hl b, fun _ => 0)

/- Linear coordinate retraction: the overlap can be read from v alone. -/
def retractP [Neg K] (b : (Fin H → K) × (Fin (l+D) → K)) : Fin (H+D) → K :=
  fun j => if hj : j.val < l+D then b.2 ⟨j.val,hj⟩ else
    -b.1 ⟨j.val-D,by omega⟩

def sectionQ [Zero K] (H D : Nat) (z : Fin l → K) :
    (Fin H → K) × (Fin (l+D) → K) :=
  (fun i => if hi : i.val < l then z ⟨i.val,hi⟩ else 0, fun _ => 0)

theorem splitP [Neg K] (hl : l ≤ H) (inv : ∀ c : K, -(-c) = c)
    (x : Fin (H+D) → K) : retractP (insertP hl x) = x := by
  funext j
  unfold retractP insertP
  split
  · rfl
  · dsimp
    rw [inv]
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem splitQ [Zero K] [Add K] (hl : l ≤ H) (az : ∀ c : K, c+0=c)
    (z : Fin l → K) : readQ hl (sectionQ H D z) = z := by
  funext i
  simp [readQ, sectionQ, i.isLt, az]

theorem pEdge [Neg K] (hl : l ≤ H)
    {a a' : (Fin l → K) × (Fin (H+D) → K)} (hx : edge a.2 a'.2) :
    edge (p hl a).1 (p hl a').1 ∧ edge (p hl a).2 (p hl a').2 := by
  constructor
  · intro i hi
    apply congrArg (fun c : K => -c)
    have he : i+1+D = i+D+1 := by omega
    have h := hx (i+D) (by omega)
    exact (congrArg a'.2 (Fin.ext he)).trans h
  · intro i hi
    exact hx i (by omega)

theorem qEdge [Zero K] [Add K] (hl : l ≤ H)
    {b b' : (Fin H → K) × (Fin (l+D) → K)}
    (hy : edge b.1 b'.1) (hv : edge b.2 b'.2) :
    edge (q hl b).1 (q hl b').1 ∧ edge (q hl b).2 (q hl b').2 := by
  constructor
  · intro i hi
    have he : i+1+D = i+D+1 := by omega
    have h := hv (i+D) (by omega)
    dsimp [q,readQ]
    rw [hy i (by omega)]
    apply congrArg (fun c : K => b.1 ⟨i,by omega⟩ + c)
    exact (congrArg b'.2 (Fin.ext he)).trans h
  · intro _ _
    rfl


/- At D positive the shifted terms at the head read off-head zeros.
   These are identities for the full arrays, not just head coordinates. -/
def head [Zero K] (n : Nat) (c : K) : Fin n → K :=
  fun i => if i.val = 0 then c else 0

theorem headP [Zero K] [Neg K] (hl : l ≤ H) (hd : 1 ≤ D)
    (nz : -(0 : K)=0) (c d : K) :
    p hl (head l c,head (H+D) d) = (fun _ => 0, head (l+D) d) := by
  refine Prod.ext ?_ rfl
  funext i
  have he : D ≠ 0 := by omega
  simp [p, insertP, head, he, nz]

theorem headQ [Zero K] [Add K] (hl : l ≤ H) (hd : 1 ≤ D)
    (az : ∀ t : K, t+0=t) (c d : K) :
    q hl (head H c,head (l+D) d) = (head l c, fun _ => 0) := by
  refine Prod.ext ?_ rfl
  funext i
  have he : D ≠ 0 := by omega
  simp [q, readQ, head, he, az]

theorem sharedCost (H l D r : Nat) (hr : 3 ≤ r) :
    (l+(H+D)) + (H+(l+D)) - (H+D) + (r-3)*l = H+D+(r-1)*l := by
  have he : r-1 = r-3+1+1 := by omega
  rw [he, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

variable [Zero K] [Neg K] [Add K]

theorem pq (hl : l ≤ H) (nz : -(0 : K)=0)
    (b : (Fin H → K) × (Fin (l+D) → K)) :
    p hl (q hl b) = (fun _ => 0, fun _ => 0) := by
  simp [p,q,insertP,nz]

theorem qp (hl : l ≤ H) (cancel : ∀ c : K, -c+c=0)
    (a : (Fin l → K) × (Fin (H+D) → K)) :
    q hl (p hl a) = (fun _ => 0, fun _ => 0) := by
  refine Prod.ext ?_ rfl
  funext i
  exact cancel (a.2 ⟨i.val+D,by omega⟩)

omit [Add K] in
theorem kerP (hl : l ≤ H) (nz : -(0 : K)=0) (inv : ∀ c : K, -(-c)=c)
    (a : (Fin l → K) × (Fin (H+D) → K)) :
    p hl a = (fun _ => 0, fun _ => 0) ↔ a.2 = fun _ => 0 := by
  constructor
  · intro h
    rw [← splitP hl inv a.2]
    change retractP (p hl a) = _
    rw [h]
    funext j
    unfold retractP
    split <;> simp [nz]
  · intro h
    simp [p,h,insertP,nz]

theorem exactOdd (hl : l ≤ H) (nz : -(0 : K)=0) (inv : ∀ c : K, -(-c)=c)
    (az : ∀ c : K, c+0=c) (a : (Fin l → K) × (Fin (H+D) → K)) :
    p hl a = (fun _ => 0, fun _ => 0) ↔ ∃ b, q hl b = a := by
  rw [kerP hl nz inv]
  constructor
  · intro h
    exact ⟨sectionQ H D a.1, Prod.ext (splitQ hl az a.1) h.symm⟩
  · rintro ⟨b,rfl⟩
    rfl

theorem exactEven (hl : l ≤ H) (inv : ∀ c : K, -(-c)=c)
    (cancel : ∀ c : K, -c+c=0) (solve : ∀ c d : K, c+d=0 → -d=c)
    (b : (Fin H → K) × (Fin (l+D) → K)) :
    q hl b = (fun _ => 0, fun _ => 0) ↔ ∃ a, p hl a = b := by
  constructor
  · intro h
    have hz : readQ hl b = fun _ => 0 := congrArg Prod.fst h
    refine ⟨(fun _ => 0,retractP b), Prod.ext ?_ ?_⟩
    · funext i
      dsimp [p,insertP,retractP]
      split
      · exact solve _ _ (congrFun hz ⟨i.val,by omega⟩)
      · rw [inv]
        apply congrArg b.1
        apply Fin.ext
        dsimp
        omega
    · funext j
      simp [p, insertP, retractP]
  · rintro ⟨a,rfl⟩
    exact qp hl cancel a

theorem saving (hl : l ≤ H) {r : Nat} (hr : 3 ≤ r) :
    (H+D+(r-1)*l) + (H-l) = H+(r-2)*l + (H+D) := by
  have he : r-1 = r-2+1 := by omega
  rw [he, Nat.add_mul, Nat.one_mul]
  omega

end Saving
#print axioms Saving.edge
#print axioms Saving.insertP
#print axioms Saving.readQ
#print axioms Saving.p
#print axioms Saving.q
#print axioms Saving.retractP
#print axioms Saving.sectionQ
#print axioms Saving.splitP
#print axioms Saving.splitQ
#print axioms Saving.pEdge
#print axioms Saving.qEdge
#print axioms Saving.head
#print axioms Saving.headP
#print axioms Saving.headQ
#print axioms Saving.sharedCost
#print axioms Saving.pq
#print axioms Saving.qp
#print axioms Saving.kerP
#print axioms Saving.exactOdd
#print axioms Saving.exactEven
#print axioms Saving.saving
