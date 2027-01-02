/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDiscardCover
public import Thermal.LeadingWidth

@[expose] public section

/-!
# Unit-exponent mass of a belt visit
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {δ : ℝ}

private theorem assigned_le_pool {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hm : 0 < m) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    independent i a b y ≤ ∏ j, pool m a b (y j) := by
  refine Finset.prod_le_prod₀ (fun j _ => (poissonP_pos (labelled_inside ha hb i j) _).le)
    fun j _ => ?_
  rw [pool_eq, labelled]
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (poissonP_pos hb _).le)
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact le_add_of_nonneg_of_le (poissonP_pos ha _).le
    (le_mul_of_one_le_left (poissonP_pos hb _).le h)

/-- The selected label can depend on the configuration. Its assigned
product is always bounded by the same product of pooled densities. -/
theorem discard_unit_bound (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    ∃ A > (0 : ℝ), ∀ {x : ℝ}, 0 ≤ x →
      ∀ y, unitW ν m x y ≤ A * ∏ i, balancedPool m x (y i) := by
  obtain ⟨A, hA, h⟩ := unit_cap hν m
  refine ⟨A, hA, ?_⟩
  intro x hx y
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  obtain ⟨i, hi⟩ := h _ _ ha hb y
  exact hi.trans (mul_le_mul_of_nonneg_left (assigned_le_pool ha hb hm i y) hA.le)

theorem unit_belt_price (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ D > (0 : ℝ), ∀ᶠ x in atTop,
      unitMass ν m x {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ} ≤ D * width x := by
  obtain ⟨A, hA, h⟩ := discard_unit_bound hν hm
  let N := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hr : 0 ≤ beltBound ν m δ := by unfold beltBound; positivity
  refine ⟨A * (N * (beltBound ν m δ * N ^ m)) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), width_zero.eventually_lt_const one_half_pos]
    with x hx hw
  have d := balanced_profile ν m hx
  have he := discard_belt_measurable m δ
  have ht := miss_integral (I := fun _ => beltG δ) (f := fun _ => balancedPool m x)
    he (fun _ hy => hy) (fun _ => measurable_beltG _) (fun _ => d.nn) (fun _ => d.mass)
    (fun _ => (balancedPool_mass hν m hx).le) (fun _ => beltPool_bound m hx hw.le hδ)
  have hp : Integrable (fun y => ∏ i, balancedPool m x (y i)) (configBase ν (m + 1)) :=
    Integrable.fintype_prod (fun _ => d.mass)
  have hi := setIntegral_mono_on (unitW_int ν m hx).integrableOn (hp.const_mul A).integrableOn
    he (fun y _ => h hx y)
  rw [integral_const_mul] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left ht hA.le).trans ?_)
  rw [add_mul, one_mul]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (exp_pos _).le
  unfold N
  rw [Nat.add_sub_cancel]
  ring

end Thermal.Stability.Rate.Leading
