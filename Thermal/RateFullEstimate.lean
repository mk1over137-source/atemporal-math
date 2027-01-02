/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMarginalBound

@[expose] public section

/-!
# Reduction to the two wrong-side integrals

The same constant works for every measurable set, every pair of interior
poles and every nonnegative measurable tilt of the prescribed mass.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ}

theorem occupation_bound (hν : ν.real Set.univ = 2 * π) (m : ℕ) (hγ : 0 ≤ γ)
    (hg : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
      ∀ s : Circle → ℝ, Measurable s → (∀ z, 0 ≤ s z) → Integrable s ν →
      (∫ z, s z ∂ν) = ((m + 1 : ℕ) : ℝ) → ∀ I : Set Circle, MeasurableSet I →
      ∀ L : ℝ, (∫ z in Iᶜ, tilted γ s a z ∂ν) ≤ L → (∫ z in I, tilted γ s b z ∂ν) ≤ L →
        (∫ x in badCount (m + 1) I, weight ν γ (pool m a b) s x ∂Measure.pi fun _ => ν) ≤ C * L := by
  obtain ⟨K, hK, hk⟩ := assigned_cap hν m hγ
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  refine ⟨K * N * N * (1 + N) ^ m, by positivity, ?_⟩
  intro a b ha hb s hm hs hi hmass I hI L h₁ h₂
  let μ := Measure.pi fun _ : Fin (m + 1) => ν
  let E := badCount (m + 1) I
  let v (i : Fin (m + 1)) := assigned γ s i a b
  have hv (i) : Integrable (v i) (μ.restrict E) :=
    (assigned_integrable hγ hg hm hs hi ha hb i).integrableOn
  have hp := profile_continuous ν (pool_continuous m ha hb) (fun z => (pool_pos m ha hb z).le)
  have hj := weight_integrable (m + 1) hγ hg hp hm hs hi
  calc
    _ ≤ ∫ x in E, K * ∑ i, v i x ∂μ :=
      integral_mono hj.integrableOn
        ((integrable_finsetSum Finset.univ fun i _ => hv i).const_mul K) (hk a b ha hb s hs)
    _ = K * ∑ i, ∫ x in E, v i x ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hv i)]
    _ ≤ K * ∑ _i : Fin (m + 1), N * (L * (1 + N) ^ m) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hK.le
      have h := assigned_miss hν hγ hg hm hs hi ha hb hI h₁ h₂ i
      rw [hmass, Nat.add_sub_cancel] at h
      exact h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold N
      ring

end Thermal.Stability.Rate
