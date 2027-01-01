import Std

/-! Hexagon 2612.13386v1, Section 4.3, "Stretch every block".
Formalizes the ordered schedule cost identity and strict-margin consequence.
The existence of the original base certificate and interpretation of these
weights as Laurent tensor maps are external algebraic inputs. -/
namespace OrderedWords

/-- Costs of the preceding letter, the unit, and the next letter in a slot.
At the first and last boundary the unused letter cost may be arbitrary. -/
structure Block where
  prev : Int
  unit : Int
  next : Int

def sumPrev (bs : List Block) : Int := (bs.map Block.prev).sum

def sumCounts (ns : List Nat) : Int := (ns.map Int.ofNat).sum

/-- All base schedule costs, in order of the unique unit slot. -/
def baseCosts : List Block → List Int
  | [] => []
  | b :: bs => (b.unit + sumPrev bs) :: (baseCosts bs).map (fun c => b.next + c)

/-- Weighted sum of base costs with the corresponding unit counts. -/
def dot : List Nat → List Int → Int
  | n :: ns, c :: cs => (Int.ofNat n) * c + dot ns cs
  | _, _ => 0

/-- Prefix count u is the number of units before this block.
The remaining later units count is precisely the count of the next letter. -/
def stretchCost : List Block → List Nat → Int → Int
  | b :: bs, n :: ns, u =>
      u*b.prev + (Int.ofNat n)*b.unit + sumCounts ns*b.next +
        stretchCost bs ns (u + Int.ofNat n)
  | _, _, _ => 0

theorem base_length (bs : List Block) : (baseCosts bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [baseCosts, ih]

theorem dot_map_add (ns : List Nat) (cs : List Int) (w : Int)
    (hl : ns.length = cs.length) :
    dot ns (cs.map (fun c => w+c)) = sumCounts ns*w + dot ns cs := by
  induction ns generalizing cs with
  | nil => cases cs <;> simp [dot, sumCounts] at *
  | cons n ns ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [dot, List.map_cons, ih cs hl, sumCounts, List.sum_cons,
        Int.mul_add, Int.add_mul]
      omega

/-- The complete cost identity: beforeUnits units contribute previous-letter
costs in every remaining slot; all other terms are the weighted base schedules. -/
theorem stretch_identity (bs : List Block) (ns : List Nat) (u : Int)
    (hl : bs.length = ns.length) :
    stretchCost bs ns u = u*sumPrev bs + dot ns (baseCosts bs) := by
  induction bs generalizing ns u with
  | nil => cases ns <;> simp [stretchCost, sumPrev, dot] at *
  | cons b bs ih =>
    cases ns with
    | nil => simp at hl
    | cons n ns =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have he : ns.length = (baseCosts bs).length := by rw [base_length]; exact hl.symm
      simp only [stretchCost, baseCosts, dot, ih ns _ hl, dot_map_add ns (baseCosts bs) b.next he,
        sumPrev, List.map_cons, List.sum_cons, Int.add_mul, Int.mul_add]
      omega

/-- Subtracting a fixed diagonal cost from every base schedule subtracts
exactly the total unit budget times that cost. -/
theorem dot_normalize (ns : List Nat) (cs : List Int) (c : Int)
    (hl : ns.length = cs.length) :
    dot ns (cs.map (fun w => w-c)) = dot ns cs - sumCounts ns*c := by
  induction ns generalizing cs with
  | nil => cases cs <;> simp [dot, sumCounts] at *
  | cons n ns ih =>
    cases cs with
    | nil => simp at hl
    | cons w cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [dot, List.map_cons, ih cs hl, sumCounts, List.sum_cons,
        Int.mul_sub, Int.add_mul]
      omega

/-- Equation (stretch): normalized cost of the actual block-count schedule
is the unit-count-weighted sum of normalized base margins. -/
theorem normalized_stretch (bs : List Block) (ns : List Nat) (c : Int)
    (hl : bs.length = ns.length) :
    stretchCost bs ns 0 - sumCounts ns*c = dot ns ((baseCosts bs).map (fun w => w-c)) := by
  rw [stretch_identity bs ns 0 hl, Int.zero_mul, Int.zero_add,
    dot_normalize ns (baseCosts bs) c (by rw [base_length]; exact hl.symm)]

/-- Model of the letter-count calculation before block j, under total unit
budget a. The ordered stretched word has a*nLetters letters: in the block,
previous-letter count is beforeUnits and next-letter count is a-beforeUnits-unitsHere. -/
theorem block_counts (a beforeUnits here : Nat) (h : beforeUnits+here ≤ a) :
    beforeUnits + (a-(beforeUnits+here)) + here = a ∧
      beforeUnits ≤ a ∧ a-(beforeUnits+here) ≤ a := by omega

/-- The number of radical letters already consumed before block j. -/
theorem consumed_before (a j beforeUnits : Nat) (h : beforeUnits ≤ j*a) :
    (j*a-beforeUnits)+beforeUnits = j*a := by omega

/-- No cancellation: nonnegative margins, and every positive count times a
strictly positive margin is a positive cost contribution. -/
theorem dot_nonneg (ns : List Nat) (ms : List Int)
    (hl : ns.length = ms.length) (hm : ∀ x ∈ ms, 0 ≤ x) : 0 ≤ dot ns ms := by
  induction ns generalizing ms with
  | nil => exact Int.le_refl 0
  | cons n ns ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hh : 0 ≤ m := hm m (by simp)
      have ht := ih ms hl (fun x hx => hm x (by simp [hx]))
      have hp : 0 ≤ (Int.ofNat n)*m := Int.mul_nonneg (Int.natCast_nonneg n) hh
      simp only [dot]
      omega

theorem dot_zero_iff (ns : List Nat) (ms : List Int)
    (hl : ns.length = ms.length) (hm : ∀ x ∈ ms, 0 ≤ x) :
    dot ns ms = 0 ↔ ∀ p ∈ ns.zip ms, p.1 = 0 ∨ p.2 = 0 := by
  induction ns generalizing ms with
  | nil => simp [dot]
  | cons n ns ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hh : 0 ≤ m := hm m (by simp)
      have htail : ∀ x ∈ ms, 0 ≤ x := fun x hx => hm x (by simp [hx])
      have ht := dot_nonneg ns ms hl htail
      have hp : 0 ≤ (Int.ofNat n)*m := Int.mul_nonneg (Int.natCast_nonneg n) hh
      simp only [dot, List.zip_cons_cons, List.mem_cons]
      constructor
      · intro hz p hmem
        have hprod : (Int.ofNat n)*m=0 := by omega
        have hrest : dot ns ms=0 := by omega
        rcases hmem with he | he
        · subst p
          rcases Int.mul_eq_zero.mp hprod with h0 | h0
          · left; exact Int.ofNat_eq_zero.mp h0
          · exact Or.inr h0
        · exact (ih ms hl htail).mp hrest p he
      · intro hz
        have hhead := hz (n,m) (Or.inl rfl)
        have hrest := (ih ms hl htail).mpr (fun p hp => hz p (Or.inr hp))
        rcases hhead with h0 | h0
        · change n = 0 at h0
          simp [h0,hrest]
        · change m = 0 at h0
          simp [h0,hrest]

/-- Precise strict-margin consequence of (stretch): the minimum is zero,
and equality holds exactly if no units were placed at a nonzero-margin slot.
The paper's unique zero base margin at h therefore forces every unit into h. -/
theorem strict_stretch (bs : List Block) (ns : List Nat) (c : Int)
    (hl : bs.length = ns.length) (hm : ∀ x ∈ baseCosts bs, c ≤ x) :
    0 ≤ stretchCost bs ns 0 - sumCounts ns*c ∧
    (stretchCost bs ns 0 - sumCounts ns*c = 0 ↔
      ∀ p ∈ ns.zip (baseCosts bs), p.1 = 0 ∨ p.2 = c) := by
  rw [normalized_stretch bs ns c hl]
  have hlen : ns.length = ((baseCosts bs).map (fun w => w-c)).length := by
    simp [base_length, hl]
  have hnon : ∀ x ∈ (baseCosts bs).map (fun w => w-c), 0 ≤ x := by
    intro x hx
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
    have h := hm w hw
    omega
  refine ⟨dot_nonneg _ _ hlen hnon, ?_⟩
  rw [dot_zero_iff _ _ hlen hnon]
  have zipShift : ∀ (ns : List Nat) (cs : List Int),
      ns.zip (cs.map (fun w => w-c)) = (ns.zip cs).map (fun p => (p.1,p.2-c)) := by
    intro ns cs
    induction ns generalizing cs with
    | nil => rfl
    | cons n ns ih => cases cs <;> simp [ih]
  rw [zipShift]
  constructor
  · intro h p hp
    have hh := h (p.1,p.2-c) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rcases hh with he | he
    · exact Or.inl he
    · right; omega
  · intro h p hp
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hp
    subst p
    rcases h w hw with h0 | h0
    · exact Or.inl h0
    · right; omega

/-- Explicit unique-slot conclusion for arbitrary block number and counts.
The base hypothesis is precisely C_hs > C_hh when s ≠ h. -/
theorem unique_zero_slot (bs : List Block) (ns : List Nat) (c : Int) (h : Nat)
    (hl : bs.length = ns.length)
    (hmin : ∀ x ∈ baseCosts bs, c ≤ x)
    (hstrict : ∀ j (hj : j < (baseCosts bs).length), j ≠ h →
      c < (baseCosts bs)[j]'hj)
    (hz : stretchCost bs ns 0 - sumCounts ns*c = 0) :
    ∀ j (hj : j < ns.length), j ≠ h → ns[j]'hj = 0 := by
  have hzips := (strict_stretch bs ns c hl hmin).2.mp hz
  intro j hj hne
  have hjc : j < (baseCosts bs).length := by rw [base_length, hl]; exact hj
  have hjz : j < (ns.zip (baseCosts bs)).length := by rw [List.length_zip]; omega
  have hp : (ns[j]'hj, (baseCosts bs)[j]'hjc) ∈ ns.zip (baseCosts bs) := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j, hjz, List.getElem_zip⟩
  have hlt := hstrict j hjc hne
  rcases hzips _ hp with h0 | he
  · exact h0
  · change (baseCosts bs)[j]'hjc = c at he
    omega

#print axioms unique_zero_slot
#print axioms stretch_identity
#print axioms normalized_stretch
#print axioms block_counts
#print axioms dot_zero_iff
#print axioms strict_stretch
end OrderedWords
