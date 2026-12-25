import ListShadowSpectrum

/-! A useful closed-form finite criterion at distance just above half length. -/
namespace ListShadowSpectrum
open OAGeneralCuts OAGeneralRigidity
universe u
variable {k s : ℕ} {α : Type u}
noncomputable section

theorem finite_list_gap_cap (h k s : ℕ) (hh : 2 ≤ h) (hs : s < k) :
    let t := k / (2*(h+1))
    0 < listGap h k s t ∧ listCap h k s t ≤ 2*h := by
  let t := k / (2*(h+1))
  have ht : t*(2*(h+1)) ≤ k := Nat.div_mul_le_self _ _
  have ht' : 2*(h+1)*t ≤ k := by simpa [Nat.mul_comm] using ht
  have htk : 2*t ≤ k := by
    calc
      _ ≤ 2*(h+1)*t := by gcongr; omega
      _ ≤ _ := ht'
  let δ := k-s
  have hd : 0 < δ := by omega
  have hD : listDist k s t = (k-2*t)+δ := by unfold listDist; omega
  have hs1 : 1 ≤ h := by omega
  have h1 : h*listDist k s t + (h+1)*t = (h-1)*(k-t) + (h*δ+k) := by
    have hkt : k-t+t=k := Nat.sub_add_cancel (by omega)
    have hk2t : k-2*t+2*t=k := Nat.sub_add_cancel htk
    have hh1 : h-1+1=h := Nat.sub_add_cancel hs1
    rw [hD]
    nlinarith
  have h2 : (h+1)*t ≤ k := by nlinarith
  have h3 : (h-1)*(k-t) < h*listDist k s t := by
    have hpos : 0 < h*δ := Nat.mul_pos (by omega) hd
    omega
  have hgap : 0 < listGap h k s t := Nat.sub_pos_iff_lt.mpr h3
  have hG : listGap h k s t + (h+1)*t = h*δ+k := by
    unfold listGap
    omega
  refine ⟨hgap,?_⟩
  change listCap h k s t ≤ 2*h
  unfold listCap
  have hle : listDist k s t ≤ 2*listGap h k s t := by
    have hδ : δ ≤ 2*h*δ := by
      calc
        _ = 1*δ := by simp
        _ ≤ _ := Nat.mul_le_mul_right δ (by omega)
    have hδ' : δ ≤ 2*(h*δ) := by simpa [Nat.mul_assoc] using hδ
    have ht'' : 2*((h+1)*t) ≤ k := by simpa [Nat.mul_assoc] using ht'
    rw [hD]
    omega
  have hab : h*listDist k s t ≤ (2*h)*listGap h k s t := by
    calc
      _ ≤ h*(2*listGap h k s t) := Nat.mul_le_mul_left _ hle
      _ = _ := by ring
  exact (Nat.div_le_iff_le_mul_add_pred hgap).mpr (by
    have hh := Nat.mul_comm (2*h) (listGap h k s t)
    omega)

/-- In particular, the paper's simple fixed-alphabet binomial test suffices.
No existential or assumed bound on the candidate list is used here. -/
theorem exact_spectrum_fixed_alphabet [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (H : StrongDistance T s) (hs : s < k)
    (hh : 2 ≤ Fintype.card α)
    {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (htest : 2*Fintype.card α*d.natAbs^2 ≤
      ((k+1)/2).choose (k/(2*(Fintype.card α+1))))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T d Q j := by
  let h := Fintype.card α
  let t := k/(2*(h+1))
  obtain ⟨hg,hcap⟩ := finite_list_gap_cap h k s hh hs
  have hn : (k+1)/2 ≤ (2*k-s)/2 := by omega
  have hc : ((k+1)/2).choose t ≤ ((2*k-s)/2).choose t := Nat.choose_le_choose _ hn
  have hc' : ((k+1)/2).choose t ≤ ((2*k-s+1)/2).choose t :=
    Nat.choose_le_choose _ (by omega)
  have hpos : 0 < 2*h*d.natAbs^2 := by
    have hdp : 0 < d.natAbs := by omega
    positivity
  have hw : 0 < weight2 k s t := by
    unfold weight2
    change 2*h*d.natAbs^2 ≤ ((k+1)/2).choose t at htest
    omega
  have hWgt : 2*(2*h*d.natAbs^2) ≤ weight2 k s t := by
    unfold weight2
    change 2*h*d.natAbs^2 ≤ ((k+1)/2).choose t at htest
    omega
  have hcenter : (2*k).choose (k-t) ≤ (2*k).choose k := by
    simpa using Nat.choose_le_middle (k-t) (2*k)
  have htest' : d.natAbs^2 * (2*(2*k).choose (k-t)*listCap h k s t) ≤
      weight2 k s t * (2*k).choose k := by
    calc
      _ ≤ d.natAbs^2 * (2*(2*k).choose (k-t)*(2*h)) := by gcongr
      _ = (2*(2*h*d.natAbs^2)) * (2*k).choose (k-t) := by ring
      _ ≤ weight2 k s t * (2*k).choose (k-t) := Nat.mul_le_mul_right _ hWgt
      _ ≤ _ := Nat.mul_le_mul_left _ hcenter
  exact exact_spectrum_list H t hs hg hd hp hp2 hW hm hw htest' j hj

end
end ListShadowSpectrum
#print axioms ListShadowSpectrum.exact_spectrum_fixed_alphabet
