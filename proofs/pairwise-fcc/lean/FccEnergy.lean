module

public import FccPressure
public import FccMiddle

/-! P35–P37. Choose a single collar for both estimates before fixing the potential. -/

public section

namespace Fcc

private theorem commonCost {m q b t g v x α A B C D : ℝ}
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hb : 0 ≤ b) (hα : 0 < α) (ha : α < 1 / 10)
    (hC : 0 < C) (h₁ : C ≤ A) (h₂ : B ≤ A) (h₃ : C + D ≤ A)
    (hc : g - C * α ^ ((1 : ℝ) / 4) * m - C * α ^ ((5 : ℝ) / 4) * b ≤ x)
    (he : t + x - B * α ^ ((1 : ℝ) / 4) * q - D * α * b ≤ v) :
    g - A * α ^ ((1 : ℝ) / 4) * m - A * α ^ ((5 : ℝ) / 4) * b ≤ x ∧
    t + g - A * α ^ ((1 : ℝ) / 4) * (m + q) - A * α * b ≤ v := by
  have hle : α ^ ((5 : ℝ) / 4) ≤ α :=
    Real.rpow_le_self_of_le_one hα.le (by linarith) (by norm_num)
  constructor
  · exact le_trans (by gcongr) hc
  have h₄ : C * α ^ ((5 : ℝ) / 4) * b ≤ C * α * b := by gcongr
  have h₅ : (C + D) * α * b ≤ A * α * b := by gcongr
  have h₆ : C * α ^ ((1 : ℝ) / 4) * m ≤ A * α ^ ((1 : ℝ) / 4) * m := by gcongr
  have h₇ : B * α ^ ((1 : ℝ) / 4) * q ≤ A * α ^ ((1 : ℝ) / 4) * q := by gcongr
  linarith only [h₄, h₅, h₆, h₇, hc, he]

/-- P35 and P37 with exactly the gains and error orders in the frozen target. -/
theorem assemblyOfGeometry (hd : degreeClaim) (hp : patchClaim) (hc : chartClaim)
    (hb : bondStrainClaim) : assemblyClaim := by
  obtain ⟨M, B, a, E, c, hM, hB, ha, -, hf, hst⟩ := stressAbove hd hc hb
  obtain ⟨N, -, hcl⟩ := collarOfPatch hd hp
  let L := max M N
  have hL : 16 < L := hM.trans_le (le_max_left _ _)
  refine ⟨L, hL, ?_⟩
  intro κ hκ
  obtain ⟨t, D, ht, -, he⟩ :=
    energyOfStress hd hL hB ha hf (hst L (le_max_left _ _)) κ hκ
  obtain ⟨b, C, hb', hC, hcol⟩ := hcl L (le_max_right _ _) κ hκ
  obtain ⟨s, hs, hdeg⟩ := hd
  let A := max C (max B (C + D))
  have h₁ : C ≤ A := le_max_left _ _
  have h₂ : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C + D ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min t (min b s), A, by positivity, hC.trans_le h₁, ?_⟩
  intro α hα hsmall V hV X hn hsep
  simp only [lt_min_iff] at hsmall
  obtain ⟨⟨ht', hb₁, hs'⟩, hten⟩ := hsmall
  have hm := (Nat.cast_nonneg _).trans (hdeg α hα (lt_min hs' hten) X hsep).2
  exact commonCost hm (strain_nonneg _ _) (Nat.cast_nonneg _) hα hten hC h₁ h₂ h₃
    (hcol α hα (lt_min hb₁ hten) V hV X hn hsep)
    (he α hα (lt_min ht' hten) V hV X hn hsep)

end Fcc
