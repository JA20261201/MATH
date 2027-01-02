import Std

/- thm:core. Stage-zero repairs over the elementary laws used below.
   Vectors in a generated subspace have finite derivations by linear
   combinations. Basis existence and the dimension budget are separate.
   The even equivalences hold for every internal state (in the marked
   case, every internal head), not merely the retained representatives. -/
namespace Repair

structure Laws (K X : Type) [Zero X] [Add X] [Sub X] where
  act : K → X → X
  az : ∀ k, act k 0 = 0
  distrib : ∀ k x y, act k (x+y) = act k x + act k y
  za : ∀ x : X, 0+x = x
  azero : ∀ x : X, x+0 = x
  sz : ∀ x : X, x-0 = x
  cancel : ∀ x y : X, x+y-y = x
  cancelL : ∀ x y : X, x+y-x = y
  rot : ∀ x y z : X, (x+y)+z = (x+z)+y
  medial : ∀ x y z t : X, (x+y)+(z+t) = (x+z)+(y+t)
  diff : ∀ x y z t : X, (x+y)-(z+t) = (x-z)+(y-t)

variable {K I A B : Type} [Zero A] [Add A] [Sub A] [Zero B] [Add B] [Sub B]
variable {U : Laws K A} {V : Laws K B}

structure Closed (U : Laws K A) (P : A → Prop) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x+y)
  sub : ∀ {x y}, P x → P y → P (x-y)
  scale : ∀ k {x}, P x → P (U.act k x)

structure LinRel (U : Laws K A) (V : Laws K B) (R : A → B → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y z t}, R x y → R z t → R (x+z) (y+t)
  sub : ∀ {x y z t}, R x y → R z t → R (x-z) (y-t)
  scale : ∀ k {x y}, R x y → R (U.act k x) (V.act k y)

inductive Span (U : Laws K A) (x : I → A) : A → Prop where
  | zero : Span U x 0
  | gen (i : I) : Span U x (x i)
  | add {a b} : Span U x a → Span U x b → Span U x (a+b)
  | sub {a b} : Span U x a → Span U x b → Span U x (a-b)
  | scale (k : K) {a} : Span U x a → Span U x (U.act k a)

theorem spanClosed (U : Laws K A) (x : I → A) : Closed U (Span U x) :=
  ⟨.zero, .add, .sub, .scale⟩

theorem spanIn {P : A → Prop} {x : I → A} (hp : Closed U P)
    (g : ∀ i, P (x i)) {a} (ha : Span U x a) : P a := by
  induction ha with
  | zero => exact hp.zero
  | gen i => exact g i
  | add _ _ h j => exact hp.add h j
  | sub _ _ h j => exact hp.sub h j
  | scale k _ h => exact hp.scale k h

theorem liftSpan {R : A → B → Prop} {x : I → A} {y : I → B}
    (hr : LinRel U V R) (g : ∀ i, R (x i) (y i)) {a} (ha : Span U x a) :
    ∃ b, Span V y b ∧ R a b := by
  induction ha with
  | zero => exact ⟨0, .zero, hr.zero⟩
  | gen i => exact ⟨_, .gen i, g i⟩
  | add _ _ h j =>
    obtain ⟨_,u,v⟩ := h
    obtain ⟨_,s,t⟩ := j
    exact ⟨_, .add u s, hr.add v t⟩
  | sub _ _ h j =>
    obtain ⟨_,u,v⟩ := h
    obtain ⟨_,s,t⟩ := j
    exact ⟨_, .sub u s, hr.sub v t⟩
  | scale k _ h =>
    obtain ⟨_,u,v⟩ := h
    exact ⟨_, .scale k u, hr.scale k v⟩

def plus (P Q : A → Prop) (a : A) := ∃ x y, P x ∧ Q y ∧ a = x+y
def enlarge (P : A → Prop) (q : B → A) (Y : B → Prop) (a : A) :=
  ∃ x y, P x ∧ Y y ∧ a = x + q y

theorem plusClosed {P Q : A → Prop} (p : Closed U P) (q : Closed U Q) :
    Closed U (plus P Q) := by
  refine ⟨⟨0,0,p.zero,q.zero,(U.za 0).symm⟩,?_,?_,?_⟩
  · rintro _ _ ⟨x,y,h,j,rfl⟩ ⟨z,t,u,v,rfl⟩
    exact ⟨_,_,p.add h u,q.add j v,U.medial x y z t⟩
  · rintro _ _ ⟨x,y,h,j,rfl⟩ ⟨z,t,u,v,rfl⟩
    exact ⟨_,_,p.sub h u,q.sub j v,U.diff x y z t⟩
  · rintro k _ ⟨x,y,h,j,rfl⟩
    exact ⟨_,_,p.scale k h,q.scale k j,U.distrib k x y⟩

theorem includeRight {P Q : A → Prop} (p : Closed U P) {x} (h : Q x) :
    plus P Q x := ⟨0,x,p.zero,h,(U.za x).symm⟩

theorem enlargeClosed {P : A → Prop} {Y : B → Prop} {q : B → A}
    (p : Closed U P) (y : Closed V Y) (qz : q 0 = 0)
    (qa : ∀ x z, q (x+z) = q x + q z) (qs : ∀ x z, q (x-z) = q x - q z)
    (qk : ∀ k x, q (V.act k x) = U.act k (q x)) :
    Closed U (enlarge P q Y) := by
  refine ⟨⟨0,0,p.zero,y.zero,by rw [qz,U.za]⟩,?_,?_,?_⟩
  · rintro _ _ ⟨x,u,h,j,rfl⟩ ⟨z,t,a,b,rfl⟩
    exact ⟨_,_,p.add h a,y.add j b,by rw [qa,U.medial x (q u) z (q t)]⟩
  · rintro _ _ ⟨x,u,h,j,rfl⟩ ⟨z,t,a,b,rfl⟩
    exact ⟨_,_,p.sub h a,y.sub j b,by rw [qs,U.diff x (q u) z (q t)]⟩
  · rintro k _ ⟨x,u,h,j,rfl⟩
    exact ⟨_,_,p.scale k h,y.scale k j,by rw [qk,U.distrib]⟩

theorem retained {P : A → Prop} {Q Y : B → Prop} {q : B → A}
    (u : Laws K A) (y : Closed V Y) (qz : q 0 = 0) :
    (∀ a, P a → enlarge P q Y a) ∧ (∀ b, Q b → plus Q Y b) :=
  ⟨fun a h => ⟨a,0,h,y.zero,by rw [qz,u.azero]⟩,
   fun b h => ⟨b,0,h,y.zero,(V.azero b).symm⟩⟩

def Stable (pi : A → B) (q : B → A) (P : A → Prop) (Q : B → Prop) :=
  (∀ a, P a → Q (pi a)) ∧ (∀ b, Q b → P (q b))

omit [Zero A] [Sub A] [Sub B] in
theorem stableEnlargement {pi : A → B} {q : B → A} {P : A → Prop} {Q Y : B → Prop}
    (ipa : ∀ x y, pi (x+y) = pi x + pi y)
    (qa : ∀ x y, q (x+y) = q x + q y) (pq : ∀ y, pi (q y) = 0)
    (yz : Y 0) (st : Stable pi q P Q) :
    Stable pi q (enlarge P q Y) (plus Q Y) := by
  constructor
  · rintro _ ⟨x,y,h,_,rfl⟩
    exact ⟨pi x,0,st.1 x h,yz,by rw [ipa,pq]⟩
  · rintro _ ⟨x,y,h,j,rfl⟩
    exact ⟨q x,y,st.2 x h,j,qa x y⟩

def two (G : A → B → Prop) (D : B → A → Prop) (a : A) :=
  ∃ b, G a b ∧ D b 0

theorem kernelClosed {D : B → A → Prop} (d : LinRel V U D) :
    Closed V (fun b => D b 0) := by
  refine ⟨d.zero,?_,?_,?_⟩
  · exact fun h j => by simpa only [U.za] using d.add h j
  · exact fun h j => by simpa only [U.sz] using d.sub h j
  · exact fun k _ h => by simpa only [U.az] using d.scale k h

theorem binaryEven {G : A → B → Prop} {D : B → A → Prop}
    {P : A → Prop} {Q : B → Prop} {q : B → A} {pi : A → B}
    (g : LinRel U V G) (d : LinRel V U D) (piz : pi 0 = 0)
    (transport : ∀ b a, D b a → G (q b) (pi a)) (qold : Closed V Q)
    (x : I → A) (y : I → B)
    (chosen : ∀ i, G (x i) (y i) ∧ D (y i) 0)
    (covers : ∀ a, P a → two G D a → Span U x a)
    {a} (ha : enlarge P q (Span V y) a) :
    two G D a ↔ ∃ b, plus Q (Span V y) b ∧ G a b ∧ D b 0 := by
  have term : ∀ b, Span V y b → D b 0 :=
    fun _ h => spanIn (kernelClosed d) (fun i => (chosen i).2) h
  constructor
  · obtain ⟨u,v,pu,hv,rfl⟩ := ha
    rintro ⟨b,hb,db⟩
    have kill : G (q v) 0 := by simpa only [piz] using transport v 0 (term v hv)
    have hu : G u b := by simpa only [U.cancel,V.sz] using g.sub hb kill
    obtain ⟨w,hw,gw⟩ := liftSpan g (fun i => (chosen i).1) (covers u pu ⟨b,hu,db⟩)
    exact ⟨w,includeRight qold hw,by simpa only [V.azero] using g.add gw kill,term w hw⟩
  · rintro ⟨b,_,h,j⟩
    exact ⟨b,h,j⟩

omit [Add A] [Sub A] [Zero B] [Add B] [Sub B] in
theorem binaryOdd {P : A → Prop} {Q : B → Prop} (pz : P 0)
    (D : B → A → Prop) {b} (hb : Q b) :
    D b 0 ↔ Q b ∧ P 0 ∧ D b 0 :=
  ⟨fun h => ⟨hb,pz,h⟩,fun h => h.2.2⟩

theorem decompLinear {C : B → Prop} (c : Closed V C) :
    LinRel V V (fun x w => ∃ t, C t ∧ x = w+t) := by
  refine ⟨⟨0,c.zero,(V.za 0).symm⟩,?_,?_,?_⟩
  · rintro _ w _ z ⟨a,h,rfl⟩ ⟨b,j,rfl⟩
    exact ⟨_,c.add h j,V.medial w a z b⟩
  · rintro _ w _ z ⟨a,h,rfl⟩ ⟨b,j,rfl⟩
    exact ⟨_,c.sub h j,V.diff w a z b⟩
  · rintro k _ w ⟨a,h,rfl⟩
    exact ⟨_,c.scale k h,V.distrib k w a⟩

theorem markedSplit {Q W C : B → Prop} (old : Closed V Q) (wm : Closed V W)
    (cm : Closed V C) (x w : I → B) (chosen : ∀ i, W (w i) ∧ ∃ t, C t ∧ x i = w i+t)
    (covers : ∀ b, Q b → plus W C b → Span V x b) {b}
    (hb : plus Q (Span V w) b) :
    plus W C b ↔ plus (fun z => plus Q (Span V w) z ∧ W z)
                       (fun z => plus Q (Span V w) z ∧ C z) b := by
  have subW : ∀ y, Span V w y → W y :=
    fun _ h => spanIn wm (fun i => (chosen i).1) h
  constructor
  · obtain ⟨u,v,hu,hv,rfl⟩ := hb
    intro loss
    have vc : plus W C v := ⟨v,0,subW v hv,cm.zero,(V.azero v).symm⟩
    have uc : plus W C u := by simpa only [V.cancel] using (plusClosed wm cm).sub loss vc
    obtain ⟨z,hz,t,ht,eq⟩ :=
      liftSpan (decompLinear cm) (fun i => (chosen i).2) (covers u hu uc)
    have inW := includeRight old (Span.add hz hv)
    have inB : plus Q (Span V w) (u+v) := ⟨_,_,hu,hv,rfl⟩
    have e : u+v = (z+v)+t := by rw [eq,V.rot z t v]
    have ct := (plusClosed old (spanClosed V w)).sub inB inW
    rw [e,V.cancelL] at ct
    exact ⟨_,_,⟨inW,subW _ (.add hz hv)⟩,⟨ct,ht⟩,e⟩
  · rintro ⟨u,v,⟨_,hu⟩,⟨_,hv⟩,e⟩
    exact ⟨_,_,hu,hv,e⟩

theorem markedEven {Q W C S : B → Prop} (old : Closed V Q) (wm : Closed V W)
    (cm : Closed V C) (sm : Closed V S) (ws : ∀ z, W z → S z)
    (x w : I → B) (chosen : ∀ i, W (w i) ∧ ∃ t, C t ∧ x i = w i+t)
    (covers : ∀ b, Q b → plus W C b → Span V x b) {b}
    (hb : plus Q (Span V w) b) (head : S b) :
    plus W (fun t => S t ∧ C t) b ↔
      plus (fun z => plus Q (Span V w) z ∧ W z)
           (fun t => plus Q (Span V w) t ∧ S t ∧ C t) b := by
  constructor
  · rintro ⟨u,v,hu,⟨_,hv⟩,e⟩
    obtain ⟨z,t,⟨iz,wz⟩,⟨it,ct⟩,eq⟩ :=
      (markedSplit old wm cm x w chosen covers hb).mp ⟨u,v,hu,hv,e⟩
    have st := sm.sub head (ws z wz)
    rw [eq,V.cancelL] at st
    exact ⟨_,_,⟨iz,wz⟩,⟨it,st,ct⟩,eq⟩
  · rintro ⟨z,t,⟨_,wz⟩,⟨_,st,ct⟩,eq⟩
    exact ⟨_,_,wz,⟨st,ct⟩,eq⟩

omit [Zero A] [Add A] [Sub A] in
theorem markedOdd {P W : A → Prop} {a} (ha : P a) :
    W a ↔ P a ∧ W a := ⟨fun h => ⟨ha,h⟩,fun h => h.2⟩

end Repair

#print axioms Repair.spanClosed
#print axioms Repair.spanIn
#print axioms Repair.liftSpan
#print axioms Repair.plus
#print axioms Repair.enlarge
#print axioms Repair.plusClosed
#print axioms Repair.includeRight
#print axioms Repair.enlargeClosed
#print axioms Repair.retained
#print axioms Repair.Stable
#print axioms Repair.stableEnlargement
#print axioms Repair.two
#print axioms Repair.kernelClosed
#print axioms Repair.binaryEven
#print axioms Repair.binaryOdd
#print axioms Repair.decompLinear
#print axioms Repair.markedSplit
#print axioms Repair.markedEven
#print axioms Repair.markedOdd
