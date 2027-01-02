import Std

/- C329, thm:universal.  Coordinate certificate for an arbitrary field:
   scalars are implicit in coefficient spaces.  No Mathlib needed.
   The paper's direct-sum basis supplies the coordinate maps and arrow
   identities in Markers; nilpotence, commutation and dimension counting
   are not formalized here.  R and E are coefficient spaces of a basis
   of the odd relation and its additional even edges, respectively.
   H0,H1,H2 represent the W, W'/W, U/W' head categories. -/
namespace Universal

variable {M U R E H0 H1 H2 C : Type}
variable [Zero M] [Zero U] [Add U]
variable [Zero R] [Zero E] [Zero H0] [Zero H1] [Zero H2] [Zero C]

/-- The relevant head coordinates of an arbitrary ambient vector.
    Omitted positive levels may occur in the vector. -/
structure Coords (R E H0 H1 H2 C : Type) where
  vr : R
  ve : E
  h0 : H0
  h1 : H1
  h2 : H2
  first : R
  last : R
  extra : E
  z : C

structure Markers (M U R E H0 H1 H2 C : Type)
    [Zero M] [Zero U] [Add U] [Zero R] [Zero E]
    [Zero H0] [Zero H1] [Zero H2] [Zero C] where
  N : M → M
  X : M → M
  T : M → M
  Y : M → U
  inc : U → M
  p : M → U
  v : M → Coords R E H0 H1 H2 C
  -- The marker projections select the first or final v_i levels,
  -- and the corresponding positive N-levels over the relevant h_b.
  mr : M → R × E × H1 × H2
  ms : M → R × E × H2
  -- These maps take coefficient combinations to endpoints in U.
  aR : R → U
  bR : R → U
  aE : E → U
  bE : E → U
  w : H0 → U
  w1 : H1 → U
  w2 : H2 → U
  c : C → U
  zeroR : aR 0 = 0
  zeroB : bR 0 = 0
  zeroE : bE 0 = 0
  zeroH1 : w1 0 = 0
  zeroH2 : w2 0 = 0
  addZero : ∀ x : U, x + 0 = x
  zeroAdd : ∀ x : U, 0 + x = x
  -- These are local coordinate calculations on the constructed basis.
  pInc : ∀ a, p (inc a) = a
  px : ∀ u, p (X u) = aR (v u).first
  pn : ∀ u, p (N u) = (aR (v u).last + aE (v u).extra) + c (v u).z
  y : ∀ u, Y u = (bR (v u).vr + bE (v u).ve) +
    ((w (v u).h0 + w1 (v u).h1) + w2 (v u).h2)
  nr : ∀ u, mr (N u) = ((v u).vr, (v u).ve, (v u).h1, (v u).h2)
  tr : ∀ u, mr (T u) = ((v u).first, 0, 0, 0)
  xs : ∀ u, ms (X u) = ((v u).vr, (v u).ve, (v u).h2)
  ts : ∀ u, ms (T u) = ((v u).last, (v u).extra, 0)
  mr0 : mr 0 = (0,0,0,0)
  ms0 : ms 0 = (0,0,0)
  zeroAE : aE 0 = 0

variable (m : Markers M U R E H0 H1 H2 C)

def Odd (a b : U) : Prop :=
  ∃ u v, m.X u = m.inc a ∧ m.T u = m.N v ∧ m.Y v = b

def Even (a b : U) : Prop :=
  ∃ u v, m.N u = m.inc a ∧ m.T u = m.X v ∧ m.Y v = b

/-- Matching the first v-marker extracts precisely the odd pair.
    No linear independence of the endpoints a_i or b_i is assumed. -/
theorem oddNoSpurious {a b : U} (h : Odd m a b) :
    ∃ q : R, ∃ t : H0, a = m.aR q ∧ b = m.bR q + m.w t := by
  rcases h with ⟨u,v, ha, he, hb⟩
  have key := congrArg m.mr he
  rw [m.tr,m.nr] at key
  have hq := congrArg Prod.fst key
  have he0 := congrArg (fun x => x.2.1) key
  have h10 := congrArg (fun x => x.2.2.1) key
  have h20 := congrArg (fun x => x.2.2.2) key
  change (m.v u).first = (m.v v).vr at hq
  change 0 = (m.v v).ve at he0
  change 0 = (m.v v).h1 at h10
  change 0 = (m.v v).h2 at h20
  refine ⟨(m.v u).first,(m.v v).h0,?_,?_⟩
  · have h := congrArg m.p ha
    rw [m.px,m.pInc] at h
    exact h.symm
  · rw [← hb,m.y,← hq,← he0,← h10,← h20,
        m.zeroE,m.zeroH1,m.zeroH2,m.addZero,m.addZero,m.addZero]

/-- Matching the final v-marker extracts precisely the even pair. -/
theorem evenNoSpurious {a b : U} (h : Even m a b) :
    ∃ q : R, ∃ t : E, ∃ z : C, ∃ h0 : H0, ∃ h1 : H1,
      a = (m.aR q + m.aE t) + m.c z ∧
      b = (m.bR q + m.bE t) + (m.w h0 + m.w1 h1) := by
  rcases h with ⟨u,v,ha,he,hb⟩
  have key := congrArg m.ms he
  rw [m.ts,m.xs] at key
  have hq := congrArg Prod.fst key
  have ht := congrArg (fun x => x.2.1) key
  have hh := congrArg (fun x => x.2.2) key
  change (m.v u).last = (m.v v).vr at hq
  change (m.v u).extra = (m.v v).ve at ht
  change 0 = (m.v v).h2 at hh
  refine ⟨(m.v u).last,(m.v u).extra,(m.v u).z,(m.v v).h0,(m.v v).h1,?_,?_⟩
  · have h := congrArg m.p ha
    rw [m.pn,m.pInc] at h
    exact h.symm
  · rw [← hb,m.y,← hq,← ht,← hh,m.zeroH2,m.addZero]

theorem W_upper {u : M} (hu : m.N u = 0) :
    ∃ t : H0, m.Y u = m.w t := by
  have key := congrArg m.mr hu
  rw [m.nr,m.mr0] at key
  have hR := congrArg Prod.fst key
  have hE := congrArg (fun x => x.2.1) key
  have h1 := congrArg (fun x => x.2.2.1) key
  have h2 := congrArg (fun x => x.2.2.2) key
  change (m.v u).vr = 0 at hR
  change (m.v u).ve = 0 at hE
  change (m.v u).h1 = 0 at h1
  change (m.v u).h2 = 0 at h2
  exact ⟨(m.v u).h0, by
    rw [m.y,hR,hE,h1,h2,m.zeroB,m.zeroE,m.zeroH1,m.zeroH2]
    simp only [m.addZero,m.zeroAdd]⟩

theorem Wprime_upper {u : M} (hu : m.X u = 0) :
    ∃ h0 : H0, ∃ h1 : H1, m.Y u = m.w h0 + m.w1 h1 := by
  have key := congrArg m.ms hu
  rw [m.xs,m.ms0] at key
  have hR := congrArg Prod.fst key
  have hE := congrArg (fun x => x.2.1) key
  have h2 := congrArg (fun x => x.2.2) key
  change (m.v u).vr = 0 at hR
  change (m.v u).ve = 0 at hE
  change (m.v u).h2 = 0 at h2
  exact ⟨(m.v u).h0,(m.v u).h1, by
    rw [m.y,hR,hE,h2,m.zeroB,m.zeroE,m.zeroH2]
    simp only [m.addZero,m.zeroAdd]⟩

/-- T's last-marker coordinates exclude both sorts of terminal u_i;
    the U-component of N then comes only from the shared C endpoints. -/
theorem C_upper {u : M} {a : U} (hu : m.T u = 0)
    (ha : m.N u = m.inc a) : ∃ z : C, a = m.c z := by
  have key := congrArg m.ms hu
  rw [m.ts,m.ms0] at key
  have hR := congrArg Prod.fst key
  have hE := congrArg (fun x => x.2.1) key
  change (m.v u).last = 0 at hR
  change (m.v u).extra = 0 at hE
  have h := congrArg m.p ha
  rw [m.pn,m.pInc,hR,hE,m.zeroR,m.zeroAE] at h
  simp only [m.zeroAdd] at h
  exact ⟨(m.v u).z,h.symm⟩

/- Reverse inclusions at the basis generators. These require only the
   specified arrows, not any equality of actual and prescribed relations.
   Linear combination in the underlying relation is the paper's argument. -/
theorem oddGenerator (q : R) (u v : M)
    (hx : m.X u = m.inc (m.aR q)) (ht : m.T u = m.N v)
    (hy : m.Y v = m.bR q) : Odd m (m.aR q) (m.bR q) :=
  ⟨u,v,hx,ht,hy⟩

theorem evenGeneratorR (q : R) (u v : M)
    (hn : m.N u = m.inc (m.aR q)) (ht : m.T u = m.X v)
    (hy : m.Y v = m.bR q) : Even m (m.aR q) (m.bR q) :=
  ⟨u,v,hn,ht,hy⟩

theorem evenGeneratorE (q : E) (u v : M)
    (hn : m.N u = m.inc (m.aE q)) (ht : m.T u = m.X v)
    (hy : m.Y v = m.bE q) : Even m (m.aE q) (m.bE q) :=
  ⟨u,v,hn,ht,hy⟩

/-- Additivity of the actual arrow maps. These are linear maps for
    the direct-sum construction in the paper. -/
structure Additive (m : Markers M U R E H0 H1 H2 C) [Add M] where
  nr : ∀ a b, m.N (a+b) = m.N a + m.N b
  xr : ∀ a b, m.X (a+b) = m.X a + m.X b
  tr : ∀ a b, m.T (a+b) = m.T a + m.T b
  yr : ∀ a b, m.Y (a+b) = m.Y a + m.Y b
  ir : ∀ a b, m.inc (a+b) = m.inc a + m.inc b
  n0 : m.N 0 = 0
  t0 : m.T 0 = 0
  x0 : m.X 0 = 0
  y0 : m.Y 0 = 0
  i0 : m.inc 0 = 0
  mz : (0 : M) + 0 = 0

/-- Lifts of coefficient vectors supported in a single prescribed
    group of heads.  The identities are the local arrow prescriptions,
    extended linearly across each group. -/
structure Lifts (m : Markers M U R E H0 H1 H2 C) where
  uF : R → M
  uL : R → M
  uE : E → M
  vR : R → M
  vE : E → M
  h0 : H0 → M
  h1 : H1 → M
  z : C → M
  xuF : ∀ q, m.X (uF q) = m.inc (m.aR q)
  tuF : ∀ q, m.T (uF q) = m.N (vR q)
  nuL : ∀ q, m.N (uL q) = m.inc (m.aR q)
  tuL : ∀ q, m.T (uL q) = m.X (vR q)
  nuE : ∀ q, m.N (uE q) = m.inc (m.aE q)
  tuE : ∀ q, m.T (uE q) = m.X (vE q)
  yvR : ∀ q, m.Y (vR q) = m.bR q
  yvE : ∀ q, m.Y (vE q) = m.bE q
  nh0 : ∀ q, m.N (h0 q) = 0
  xh0 : ∀ q, m.X (h0 q) = 0
  xh1 : ∀ q, m.X (h1 q) = 0
  yh0 : ∀ q, m.Y (h0 q) = m.w q
  yh1 : ∀ q, m.Y (h1 q) = m.w1 q
  nz : ∀ q, m.N (z q) = m.inc (m.c q)
  tz : ∀ q, m.T (z q) = 0

variable [Add M]

theorem oddAdd (d : Additive m) {a b c e : U}
    (h : Odd m a b) (h' : Odd m c e) : Odd m (a+c) (b+e) := by
  rcases h with ⟨u,v,hx,ht,hy⟩
  rcases h' with ⟨u',v',hx',ht',hy'⟩
  exact ⟨u+u',v+v',by rw [d.xr,hx,hx',d.ir],
    by rw [d.tr,ht,ht',d.nr], by rw [d.yr,hy,hy']⟩

theorem evenAdd (d : Additive m) {a b c e : U}
    (h : Even m a b) (h' : Even m c e) : Even m (a+c) (b+e) := by
  rcases h with ⟨u,v,hn,ht,hy⟩
  rcases h' with ⟨u',v',hn',ht',hy'⟩
  exact ⟨u+u',v+v',by rw [d.nr,hn,hn',d.ir],
    by rw [d.tr,ht,ht',d.xr], by rw [d.yr,hy,hy']⟩

theorem oddExact (d : Additive m) (l : Lifts m) {a b : U} :
    Odd m a b ↔
    ∃ q : R, ∃ t : H0, a = m.aR q ∧ b = m.bR q + m.w t := by
  constructor
  · exact oddNoSpurious m
  · rintro ⟨q,t,rfl,rfl⟩
    have h : Odd m (m.aR q) (m.bR q) :=
      ⟨l.uF q,l.vR q,l.xuF q,l.tuF q,l.yvR q⟩
    have h' : Odd m 0 (m.w t) :=
      ⟨0,l.h0 t,by rw [d.x0,d.i0],by rw [d.t0,l.nh0],l.yh0 t⟩
    simpa only [m.addZero] using oddAdd m d h h'

theorem evenExact (d : Additive m) (l : Lifts m) {a b : U} :
    Even m a b ↔
    ∃ q : R, ∃ t : E, ∃ z : C, ∃ h0 : H0, ∃ h1 : H1,
      a = (m.aR q + m.aE t) + m.c z ∧
      b = (m.bR q + m.bE t) + (m.w h0 + m.w1 h1) := by
  constructor
  · exact evenNoSpurious m
  · rintro ⟨q,t,z,h0,h1,rfl,rfl⟩
    have h : Even m (m.aR q) (m.bR q) :=
      ⟨l.uL q,l.vR q,l.nuL q,l.tuL q,l.yvR q⟩
    have h' : Even m (m.aE t) (m.bE t) :=
      ⟨l.uE t,l.vE t,l.nuE t,l.tuE t,l.yvE t⟩
    have hz : Even m (m.c z) 0 :=
      ⟨l.z z,0,l.nz z,by rw [l.tz,d.x0],d.y0⟩
    have wh : Even m 0 (m.w h0 + m.w1 h1) :=
      ⟨0,l.h0 h0 + l.h1 h1,by rw [d.n0,d.i0],
        by rw [d.t0,d.xr,l.xh0,l.xh1,d.mz],
        by rw [d.yr,l.yh0,l.yh1]⟩
    have haux : Even m (m.c z) (m.w h0 + m.w1 h1) := by
      simpa only [m.addZero,m.zeroAdd] using evenAdd m d hz wh
    exact evenAdd m d (evenAdd m d h h') haux

omit [Add M] in
theorem W_exact (l : Lifts m) {a : U} :
    (∃ u, m.N u = 0 ∧ m.Y u = a) ↔ ∃ t, a = m.w t := by
  constructor
  · rintro ⟨u,hu,hy⟩
    simpa only [hy] using W_upper m hu
  · rintro ⟨t,rfl⟩
    exact ⟨l.h0 t,l.nh0 t,l.yh0 t⟩

theorem Wprime_exact (d : Additive m) (l : Lifts m) {a : U} :
    (∃ u, m.X u = 0 ∧ m.Y u = a) ↔ ∃ h0 h1, a = m.w h0 + m.w1 h1 := by
  constructor
  · rintro ⟨u,hu,hy⟩
    simpa only [hy] using Wprime_upper m hu
  · rintro ⟨h0,h1,rfl⟩
    exact ⟨l.h0 h0 + l.h1 h1,by rw [d.xr,l.xh0,l.xh1,d.mz],
      by rw [d.yr,l.yh0,l.yh1]⟩

omit [Add M] in
theorem C_exact (l : Lifts m) {a : U} :
    (∃ u, m.T u = 0 ∧ m.N u = m.inc a) ↔ ∃ z, a = m.c z := by
  constructor
  · rintro ⟨u,hu,ha⟩
    exact C_upper m hu ha
  · rintro ⟨z,rfl⟩
    exact ⟨l.z z,l.tz z,l.nz z⟩

end Universal

#print axioms Universal.Odd
#print axioms Universal.Even
#print axioms Universal.oddNoSpurious
#print axioms Universal.evenNoSpurious
#print axioms Universal.W_upper
#print axioms Universal.Wprime_upper
#print axioms Universal.C_upper
#print axioms Universal.oddGenerator
#print axioms Universal.evenGeneratorR
#print axioms Universal.evenGeneratorE
#print axioms Universal.oddAdd
#print axioms Universal.evenAdd
#print axioms Universal.oddExact
#print axioms Universal.evenExact
#print axioms Universal.W_exact
#print axioms Universal.Wprime_exact
#print axioms Universal.C_exact
