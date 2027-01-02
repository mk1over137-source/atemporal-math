/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingVaryingYoung
public import Thermal.LeadingTrialSelect

@[expose] public section

/-!
# Exponent normalization and the two Gibbs masses
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {γ x : ℝ} {s : Circle → ℝ}

/-- All constant terms in the power representation. -/
def tiltFactor (n : ℕ) (γ : ℝ) := exp (threshold n γ) * costFactor n γ

theorem tiltFactor_pos (n : ℕ) (γ : ℝ) : 0 < tiltFactor n γ :=
  mul_pos (exp_pos _) (costFactor_pos _ _)

theorem tiltFactor_bound (n : ℕ) :
    ∃ D > (0 : ℝ), ∀ γ ∈ Icc (0 : ℝ) 1, tiltFactor n γ ≤ D := by
  have h : ContinuousOn (tiltFactor n) (Icc 0 1) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    unfold tiltFactor costFactor
    have ht := threshold_continuousAt n hy.1
    have hd := dysonCost_continuousAt n hy.1
    fun_prop
  obtain ⟨y, -, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h
  exact ⟨_, tiltFactor_pos n y, fun _ hγ => h hγ⟩

/-- Unit-exponent weight before the threshold prefactor. -/
def unitW (ν : Measure Circle) (m : ℕ) (x : ℝ) (y : Fin (m + 1) → Circle) :=
  weight ν 1 (balancedPool m x) (fun _ => 1) y

theorem unitW_nonneg (ν : Measure Circle) (m : ℕ) (x : ℝ) (y : Fin (m + 1) → Circle) :
    0 ≤ unitW ν m x y :=
  weight_nonneg ν _ _ (fun _ => zero_le_one) y

theorem balancedW_power (ν : Measure Circle) (m : ℕ) (γ x : ℝ)
    (hs : ∀ z, 0 ≤ s z) (y : Fin (m + 1) → Circle) :
    balancedW ν m γ x s y = tiltFactor (m + 1) γ *
      (unitW ν m x y ^ γ * (∏ i, s (y i)) ^ (1 - γ)) := by
  rw [balancedW, weight_power, tiltFactor, unitW, prod_power _ (fun i => hs (y i))]
  ring

theorem balanced_profile (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x) :
    Profile ν (balancedPool m x) :=
  profile_continuous ν (balancedPool_continuous _ hx) fun z => (balancedPool_pos _ hx z).le

theorem unitW_int (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x) :
    Integrable (unitW ν m x) (configBase ν (m + 1)) :=
  weight_integrable _ zero_le_one le_rfl (balanced_profile ν m hx)
    measurable_const (fun _ => zero_le_one) (integrable_const _)

theorem balancedW_int [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    Integrable (balancedW ν m γ x s) (configBase ν (m + 1)) :=
  (weight_integrable _ hγ hg (balanced_profile ν m hx) hm hs hi).const_mul _

theorem balancedW_nn (ν : Measure Circle) (m : ℕ) (γ x : ℝ) (hs : ∀ z, 0 ≤ s z)
    (y : Fin (m + 1) → Circle) : 0 ≤ balancedW ν m γ x s y :=
  mul_nonneg (exp_pos _).le (weight_nonneg _ _ _ hs y)

end Thermal.Stability.Rate.Leading
