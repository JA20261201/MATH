import SignedCover
import OA9ThirdLossFinite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

noncomputable section
open OAGeneralCuts OAGeneralRigidity
open OA9Third
namespace OACanonicalCover

abbrev W := Word 2 (Fin 3)
def decode (n : Nat) : W := fun i => ⟨dig n i.val, Nat.mod_lt _ (by decide)⟩
def encode (w : W) : Nat := (w 0).val*27 + (w 1).val*9 + (w 2).val*3 + (w 3).val
def TC (w : W) : Prop := w 2 = w 0 + w 1 ∧ w 3 = 2*w 0 + w 1
instance (w : W) : Decidable (TC w) := inferInstanceAs (Decidable (_ ∧ _))
def mask (h : Fin 3) : Nat := if h = 0 then 3 else if h = 1 then 5 else 9
def axes (h : Fin 3) : Finset (Fin 4) :=
  if h = 0 then {0,1} else if h = 1 then {0,2} else {0,3}
def cut (h : Fin 3) : Cut 2 :=
  ⟨axes h, (show ∀ q : Fin 3, (axes q).card = 2 by decide) h⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem code_full : IsFullOA TC := by
  unfold IsFullOA Function.Bijective Function.Injective Function.Surjective
  decide
theorem decode_encode : ∀ w : W, decode (encode w) = w := by decide
theorem encode_decode : ∀ t : Fin 81, encode (decode t.val) = t.val := by decide
theorem encode_bound : ∀ w : W, encode w < 81 := by decide

def left (h : Fin 3) (a : Fin 81) : Code TC :=
  ⟨decode (cw (mask h) a), (show ∀ p : Fin 3, ∀ t : Fin 81,
    TC (decode (cw (mask p) t)) by decide) h a⟩
def right (h : Fin 3) (a : Fin 81) : Code TC :=
  ⟨decode (cw (15-mask h) a), (show ∀ p : Fin 3, ∀ t : Fin 81,
    TC (decode (cw (15-mask p) t)) by decide) h a⟩
def edgeAt (h : Fin 3) (a : Fin 81) := (left h a,right h a)
theorem edge_mix : ∀ h : Fin 3, ∀ a : Fin 81,
    mix (cut h).val true (left h a).val (right h a).val = decode a := by decide

private theorem endpoints_nodup {α : Type*} (s : Finset (α × α))
    (hx : ∀ x ∈ s, x.1 ≠ x.2)
    (hy : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ v, (v = x.1 ∨ v = x.2) →
      (v = y.1 ∨ v = y.2) → False)
    (p q r : α × α) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    [p.1,p.2,q.1,q.2,r.1,r.2].Nodup := by
  have dis (x y : α × α) (a : x ∈ s) (b : y ∈ s) (ne : x ≠ y) :
      x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2 := by
    have t := hy x a y b ne
    exact ⟨fun e => t _ (Or.inl rfl) (Or.inl e), fun e => t _ (Or.inl rfl) (Or.inr e),
      fun e => t _ (Or.inr rfl) (Or.inl e), fun e => t _ (Or.inr rfl) (Or.inr e)⟩
  rcases dis p q hp hq hpq with ⟨a,b,c,d⟩
  rcases dis p r hp hr hpr with ⟨e,f,g,h⟩
  rcases dis q r hq hr hqr with ⟨i,j,k,l⟩
  simp [List.nodup_cons, hx p hp,hx q hq,hx r hr, a,b,c,d,e,f,g,h,i,j,k,l]

/-- Actual original CP decomposition and an integral shared residual imply
the exact allSix premise used by the independent finite certificate checker,
for any three ordered nonzero cells of that residual. -/
theorem actual_allSix {d Q m : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmQ : m ∣ Q) (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (a b c : Fin 81) (ab : a < b) (bc : b < c)
    (ha : R (decode a) ≠ 0) (hb : R (decode b) ≠ 0) (hc : R (decode c) ≠ 0) :
    allSix a b c := by
  classical
  have n : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  intro P hP
  have exists_mask : ∃ h : Fin 3, mask h = P := by
    simp [cuts] at hP
    rcases hP with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨h,rfl⟩ := exists_mask
  have ⟨_,hx,hy⟩ := OASignedCover.ternary_saturated_cut (determines code_full) (cut h) n
    hm hd hmd hmQ B R V model cp low
  have mem (t : Fin 81) (nz : R (decode t) ≠ 0) :
      edgeAt h t ∈ ModErrors.support (intFlat (cut h) TC R) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change R (mix (cut h).val true (left h t).val (right h t).val) ≠ 0
    rwa [edge_mix]
  have inj : Function.Injective (edgeAt h) := by
    intro x y xy
    have he := congrArg (fun e : Code TC × Code TC => encode (mix (cut h).val true e.1.val e.2.val)) xy
    change encode (mix (cut h).val true (left h x).val (right h x).val) =
      encode (mix (cut h).val true (left h y).val (right h y).val) at he
    rw [edge_mix, edge_mix,encode_decode,encode_decode] at he
    exact Fin.ext he
  have hn := endpoints_nodup _ hx hy _ _ _ (mem a ha) (mem b hb) (mem c hc)
    (fun eq => ab.ne (inj eq)) (fun eq => (lt_trans ab bc).ne (inj eq))
    (fun eq => bc.ne (inj eq))
  have mapped := List.Nodup.map Subtype.val_injective hn
  have p : mask h ∈ pairs := (show ∀ t : Fin 3, mask t ∈ pairs by decide) h
  have pc : 15-mask h ∈ pairs := (show ∀ t : Fin 3, 15-mask t ∈ pairs by decide) h
  apply List.Nodup.of_map decode
  simpa only [List.map_cons, List.map_nil, edgeAt, left, right,
    lookup_exact _ _ p a.isLt, lookup_exact _ _ p b.isLt, lookup_exact _ _ p c.isLt,
    lookup_exact _ _ pc a.isLt, lookup_exact _ _ pc b.isLt, lookup_exact _ _ pc c.isLt] using mapped

#print axioms actual_allSix
/-- The ordered support and the finite checker witness are produced from the
original rank/energy hypotheses, not supplied as premises. -/
theorem exists_certificate {d Q m : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmQ : m ∣ Q) (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3) :
    ∃ a b c : Fin 81, a < b ∧ b < c ∧
      (∀ w, R w ≠ 0 ↔ w = decode a ∨ w = decode b ∨ w = decode c) ∧
      allSix a b c ∧ ∃ t, certSpec a b c t = true := by
  classical
  let f : W → Fin 81 := fun w => ⟨encode w, encode_bound w⟩
  have fi : Function.Injective f := by
    intro w z he
    exact (decode_encode w).symm.trans ((congrArg decode (congrArg Fin.val he)).trans (decode_encode z))
  let F := Finset.univ.filter (fun w : W => R w ≠ 0)
  let U := F.image f
  have n : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  have hcc := (OASignedCover.ternary_saturated_cut (determines code_full) (cut 0)
    n hm hd hmd hmQ B R V model cp low).1
  have hle := local_card_le_global (determines code_full) R (cut 0)
  rw [hcc] at hle
  have hf : F.card = 3 := le_antisymm (OAEnergyThree.small_support R (by omega)) hle
  have hu : U.card = 3 := (Finset.card_image_of_injective F fi).trans hf
  let e := U.orderEmbOfFin hu
  have nz (i : Fin 3) : R (decode (e i)) ≠ 0 := by
    obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp (U.orderEmbOfFin_mem hu i)
    rw [← hew]
    change R (decode (encode w)) ≠ 0
    rw [decode_encode]
    exact (Finset.mem_filter.mp hw).2
  have A : e 0 < e 1 := e.strictMono (by decide)
  have B' : e 1 < e 2 := e.strictMono (by decide)
  have sh := actual_allSix hm hd hmd hmQ B R V model cp low (e 0) (e 1) (e 2) A B' (nz 0) (nz 1) (nz 2)
  refine ⟨e 0,e 1,e 2,A,B',?_,sh,finite_support_certificate _ _ _ A B' (e 2).isLt sh⟩
  intro w
  constructor
  · intro h
    have hw : f w ∈ U := Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    have ex : ∃ i : Fin 3, e i = f w := by
      change f w ∈ Set.range (U.orderEmbOfFin hu)
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i,hi⟩ := ex
    have eq : w = decode (e i) := by
      rw [hi]
      exact (decode_encode w).symm
    have hi3 := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) i
    rcases hi3 with rfl|rfl|rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
  · rintro (rfl|rfl|rfl)
    · exact nz 0
    · exact nz 1
    · exact nz 2

#print axioms exists_certificate
end OACanonicalCover
