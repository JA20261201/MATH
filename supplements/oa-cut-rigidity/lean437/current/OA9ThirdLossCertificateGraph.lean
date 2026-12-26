import OA9ThirdLossGraphContradiction
import OA9ThirdLossFinite
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Dedup

/-! The finite certificate's concrete encoded domain, safe set and two
fibres are wired to the graph-space contradiction. Remaining input:
actual rational pair-space graph coefficients, their norm and reverse
bounds, and the dimension of its prolongation. -/
namespace OA9Third.CertificateGraph

open OA9Third.GraphContradiction

variable {p : ℕ} [Fact p.Prime]

def safeSet (R : List Nat) (D : Nat) : Finset (Fin 81) :=
  Finset.univ.filter fun w => safeWith boundedSpec R D w.val = true

theorem safeSet_card (R : List Nat) (D : Nat) :
    (safeSet R D).card = ((List.range 81).filter (safeWith boundedSpec R D)).length := by
  classical
  let f : Nat → Bool := safeWith boundedSpec R D
  have hm : (safeSet R D).map Fin.valEmbedding = (List.range 81 |>.filter f).toFinset := by
    ext n
    simp only [Finset.mem_map, safeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hn,hf⟩
      exact ⟨⟨n,hn⟩,hf,rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hm]
  exact List.toFinset_card_of_nodup ((List.nodup_range).filter f)

/-- Derive the exact graph obstruction from a genuine finite certificate.
The arrays coeff (P,w,z) encode the Q-normalized graph on the P fibre
through w; entries outside the fibre are zero. W is the padded rational
prolongation where words outside the domain are zero. Each premise is a
specific algebraic interface, rather than a presumed contradiction. -/
theorem certificate_rules_out_prolongation
    (a b c : Fin 81) (t : Witness) (ht : certSpec a b c t = true)
    (Q : ℚ) (hq0 : Q ≠ 0) (hq : padicNorm p Q < 1)
    (W : Submodule ℚ (Fin 81 → ℚ)) (hd : 6 ≤ Module.finrank ℚ W)
    (coeff : Nat → Fin 81 → Fin 81 → ℚ)
    (hzero : ∀ h : W, ∀ i : Fin 81, project i.val t.dom ≠ i.val → h.1 i = 0)
    (hint : ∀ P w z, padicNorm p (coeff P w z) ≤ 1)
    (hfibre : ∀ P w z, project z.val (t.dom-P) ≠ project w.val (t.dom-P) →
      coeff P w z = 0)
    (hgraph : ∀ h : W, ∀ P ∈ pairs, subset P t.dom = true →
      ∀ w : Fin 81, project w.val t.dom = w.val →
      forbiddenWith boundedSpec [a.val,b.val,c.val] P w.val = true →
      h.1 w = Q * ∑ j, coeff P w j * h.1 j)
    (hrev : ∀ (P : Nat) (w z : Fin 81), P ∈ pairs → subset P t.dom = true →
      safeWith boundedSpec [a.val,b.val,c.val] t.dom z.val = true →
      project w.val t.dom = w.val →
      forbiddenWith boundedSpec [a.val,b.val,c.val] P w.val = true →
      project z.val (t.dom-P) = project w.val (t.dom-P) →
      isReverseWith boundedSpec [a.val,b.val,c.val]
        (blend w.val (boundedSpec P z.val) P) = true →
      padicNorm p Q < padicNorm p (coeff P w z)) :
    False := by
  classical
  let R := [a.val,b.val,c.val]
  let safe := safeSet R t.dom
  have hc := ht
  simp only [certSpec, certWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hdom,hz,hw,hwdom,hzsafe,hP,hH,hPD,hHD,hPw,hHw,hsame,hdiff,hreverse,hcard⟩
  let z : Fin 81 := ⟨t.z,hz⟩
  let w : Fin 81 := ⟨t.w,hw⟩
  have hzmem : z ∈ safe := by
    simpa [safe, safeSet, z, R] using hzsafe
  have hcard' : safe.card = 6 := by
    unfold safe
    rw [safeSet_card]
    exact hcard
  have hdim : safe.card ≤ Module.finrank ℚ W := by rw [hcard']; exact hd
  have hpairs : t.P ∈ pairs := by simpa using hP
  have hHpairs : t.H ∈ pairs := by simpa using hH
  have graphs : QGraphs p Q safe W := by
    intro h i hi
    by_cases hproj : project i.val t.dom = i.val
    · have hex : ∃ P ∈ pairs, subset P t.dom = true ∧
          forbiddenWith boundedSpec R P i.val = true := by
        by_contra! hn
        apply hi
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold safeWith
        simp only [Bool.and_eq_true, beq_iff_eq, hproj, true_and]
        apply List.all_eq_true.mpr
        intro P hmem
        by_cases hsub : subset P t.dom = true
        · have hnot := hn P hmem hsub
          simp [hsub, hnot]
        · simp [hsub]
      obtain ⟨P,hmem,hsub,hforb⟩ := hex
      exact ⟨coeff P i, hint P i, hgraph h P hmem hsub i hproj hforb⟩
    · refine ⟨fun _ => 0, by simp, ?_⟩
      simp [hzero h i hproj]
  have hbad := no_large_reverse Q safe W hq0 hq graphs hdim ⟨z,hzmem⟩ w
    (coeff t.P w) (coeff t.H w) (hint t.P w) (hint t.H w)
    (hfibre t.H w z hdiff)
    (fun h => hgraph h t.P hpairs hPD w hwdom hPw)
    (fun h => hgraph h t.H hHpairs hHD w hwdom hHw)
  exact (not_lt_of_ge hbad) (hrev t.P w z hpairs hPD hzsafe hwdom hPw hsame hreverse)

#print axioms safeSet_card
#print axioms certificate_rules_out_prolongation
end OA9Third.CertificateGraph
