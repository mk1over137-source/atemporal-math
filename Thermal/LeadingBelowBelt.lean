/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBelowScale
public import Thermal.LeadingTrialSlack

@[expose] public section

/-!
# Price of any visit to the belt

A union bound under the product density costs at most a fixed multiple
of the budget. The variable Young inequality makes this multiple as
small as required in exchange for a fixed multiple of the width.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

private theorem any_visit_measurable (m : ℕ) (δ : ℝ) :
    MeasurableSet {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i => (measurable_beltG δ).preimage (measurable_pi_apply i)

theorem below_product (a : Track ν γ w g c L C) {δ : ℝ}
    (hb : ∃ D > (0 : ℝ), ∀ᶠ j in atTop, (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop,
      (∫ y in {y | ∃ i, y i ∈ beltG δ}, ∏ i, (w j).ρ (y i) ∂configBase ν (m + 1)) ≤
        D * budget γ w j := by
  obtain ⟨D, hD, hd⟩ := hb
  let N := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  refine ⟨N * (D * N ^ m), by positivity, ?_⟩
  filter_upwards [hd] with j hj
  have d := profile_of_law (Nat.succ_pos m) (a.sel j).data
  refine (miss_integral (I := fun _ => beltG δ) (f := fun _ => (w j).ρ)
    (any_visit_measurable m δ) (fun _ h => h)
    (fun _ => measurable_beltG δ) (fun _ => d.nn) (fun _ => d.mass)
    (fun _ => (a.sel j).data.mass_eq.le) (fun _ => hj)).trans_eq ?_
  change N * (D * budget γ w j * N ^ m) = _
  ring

theorem below_belt
    (a : Track ν γ w g c L C) (hg : g ≤ 1 / 2) {δ : ℝ}
    (hb : ∃ D > (0 : ℝ), ∀ᶠ j in atTop, (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j)
    (hu : ∃ D > (0 : ℝ), ∀ᶠ x in atTop,
      unitMass ν m x {y | ∃ i, y i ∈ beltG δ} ≤ D * width x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∫ y in {y | ∃ i, y i ∈ beltG δ},
        balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) ≤
        ε * budget γ w j := by
  obtain ⟨D, hD, hd⟩ := below_product a hb
  obtain ⟨B, _, hb'⟩ := hu
  have ht := div_pos (half_pos hε) hD
  obtain ⟨A, hA, ha⟩ := small_product_price m (half_pos a.hg) ht
  filter_upwards [hd, a.depth.eventually hb', a.pos,
    a.param.eventually (Icc_mem_nhds (half_lt_self a.hg) a.hl),
    (a.width_negligible hg (A * B)).eventually_lt_const (half_pos hε)]
    with j hj hk hp hγ hw
  have d := profile_of_law (Nat.succ_pos m) (a.sel j).data
  have h₁ := (mul_le_mul_of_nonneg_left hk hA.le)
  rw [← mul_assoc] at h₁
  have h₂ := h₁.trans ((div_le_iff₀ hp).mp hw.le)
  have h₃ := mul_le_mul_of_nonneg_left hj ht.le
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne'] at h₃
  refine (tilted_product_bound d (a.sel j).hx ((half_pos a.hg).le.trans hγ.1) hγ.2
    (any_visit_measurable m δ) (ha hγ.1 hγ.2 d.nn)).trans ?_
  exact (add_le_add h₂ h₃).trans_eq (by rw [← add_mul, add_halves])

end Thermal.Stability.Rate.Leading
