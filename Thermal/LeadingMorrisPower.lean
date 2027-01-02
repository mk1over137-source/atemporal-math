/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisNatural
public import Thermal.DysonReal

@[expose] public section

/-!
# Circular power formula on the open half-line

Multiply the unknown compact transform by the y(1−y) transforms
and compare with the y² transforms. Matching all integer powers
identifies the weighted measures, including at negative moments.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable (ν : Measure Circle) [ν.IsHaarMeasure] {γ s : ℝ}

private theorem power_transform (hγ : 0 < γ) (n : ℕ) : CompactTransform (power ν n γ) := by
  have hf := magnitude_continuous (n := n)
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hw := Weighted.continuous_weight (n := n) hγ.le
  refine .weighted (Measure.pi fun _ : Fin n => ν) magnitude
    (fun x => chordProduct x ^ (2 * γ)) hf.measurable hw.measurable
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (B := B)
    ?_ ?_ (fun _ _ => rfl)
  · exact ae_of_all _ fun x =>
      ⟨magnitude_nonneg x, (le_abs_self _).trans (hb x (mem_univ _))⟩
  · exact ae_of_all _ fun x => Real.rpow_nonneg (chordProduct_nonneg x) _

private theorem zero_transform (hγ : 0 < γ) (n : ℕ) :
    CompactTransform (fun _ => power ν n γ 0) := by
  have hw := Weighted.continuous_weight (n := n) hγ.le
  refine .weighted (Measure.pi fun _ : Fin n => ν) (fun _ => 1)
    (fun x => chordProduct x ^ (2 * γ)) measurable_const hw.measurable
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩)
    (ae_of_all _ fun x => Real.rpow_nonneg (chordProduct_nonneg x) _) ?_
  intro s _
  simp [power]

private theorem ratio_prod (hγ : 0 < γ) (n : ℕ) (hs : -(1 / 2) < s) :
    (∏ j ∈ Finset.range n, ratio (1 + γ * j) s) *
      (∏ j ∈ Finset.range n, symmetric (1 + γ * j) s) =
        ∏ j ∈ Finset.range n, doubled (1 + γ * j) s := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ =>
    ratio_symmetric (le_add_of_nonneg_right (by positivity)) hs

/-- The real symmetric Morris integral, for any positive interaction and any
admissible real root exponent, with the underlying Haar mass left free. -/
theorem power_ratio (hγ : 0 < γ) (n : ℕ) (hs : -(1 / 2) < s) :
    power ν n γ s = power ν n γ 0 * ∏ j ∈ Finset.range n, ratio (1 + γ * j) s := by
  have hd (j : ℕ) : 1 ≤ 1 + γ * j := le_add_of_nonneg_right (by positivity)
  have hF := (power_transform ν hγ n).mul
    (.prod (fun j => symmetric (1 + γ * j)) (fun j => symmetric_transform (hd j)) n)
  have hG := (zero_transform ν hγ n).mul
    (.prod (fun j => doubled (1 + γ * j)) (fun j => doubled_transform (hd j)) n)
  have hp : 0 < ∏ j ∈ Finset.range n, symmetric (1 + γ * j) s :=
    Finset.prod_pos fun j _ => symmetric_pos (hd j) hs
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc (power ν n γ 0), ratio_prod hγ n hs]
  refine hF.ext hG (fun k => ?_) hs
  have hk : -(1 / 2 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [power_nat_ratio ν hγ n k, mul_assoc, ratio_prod hγ n hk]

theorem power_zero (hγ : 0 < γ) (n : ℕ) :
    power ν n γ 0 = Gamma (1 + γ * n) / Gamma (1 + γ) ^ n * ν.real univ ^ n := by
  simpa [power] using Dyson.integral ν n hγ.le

theorem power_pos (hγ : 0 < γ) (n : ℕ) (hs : -(1 / 2) < s) : 0 < power ν n γ s := by
  rw [power_ratio ν hγ n hs, power_zero ν hγ n]
  have hm : 0 < ν.real univ := measureReal_univ_pos
  refine mul_pos (mul_pos (div_pos (Gamma_pos_of_pos (by positivity))
    (pow_pos (Gamma_pos_of_pos (by positivity)) n)) (pow_pos hm n)) (Finset.prod_pos ?_)
  intro j _
  have hd : 1 ≤ 1 + γ * j := le_add_of_nonneg_right (by positivity)
  exact div_pos (mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith)))
    (pow_pos (Gamma_pos_of_pos (by linarith)) 2)

end Thermal.Stability.Rate.Leading.Morris
