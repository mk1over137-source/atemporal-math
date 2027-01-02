/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingInterpolate

@[expose] public section

/-!
# Escape of the joint entropy under a change of temperature
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure]
    {u g : ℝ} {γ : ℕ → ℝ}

private theorem self_energy_nonneg {ρ : Circle → ℝ} (d : Profile ν ρ) :
    0 ≤ pairing ν ρ ρ := by
  have h : Profile ν (fun _ => 0) :=
    ⟨measurable_const, fun _ => le_rfl, integrable_const _, by simp⟩
  have hk := differenceEnergy_nonneg h d
  simpa [differenceEnergy, pairing] using hk

/-- At a fixed interior temperature retain a positive fraction of the
marginal-entropy and energy contributions to joint entropy. -/
theorem joint_transfer (hν : ν.real univ = 2 * π) (hn : 0 < n)
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} (d : CircleData ν P ρ)
    (hg : 0 < g) (hg' : g < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    min g (1 - g) * (Stability.joint ν u P - deficit ν u P ρ) ≤ Stability.joint ν g P := by
  have h := d.nonneg hν hg hg' hn
  have hD := self_energy_nonneg (profile_of_law hn d)
  have hM := d.marginal_nonneg hν hn
  let c := min g (1 - g)
  have hc : 0 ≤ c := le_min hg.le (sub_nonneg.mpr hg'.le)
  have h₁ : c * u ≤ g := (mul_le_of_le_one_right hc hu').trans (min_le_left _ _)
  have h₂ : c * (1 - u) ≤ 1 - g :=
    (mul_le_of_le_one_right hc (sub_le_self _ hu)).trans (min_le_right _ _)
  rw [deficit_eq ν g hn] at h
  rw [deficit_eq ν u hn]
  unfold pairing at hD
  change c * _ ≤ _
  linarith only [h, mul_le_mul_of_nonneg_right h₁ hD, mul_le_mul_of_nonneg_right h₂ hM]

/-- Escape for the moving parameter implies escape at the limit, so the
fixed-parameter annulus argument applies without changing its constants. -/
theorem joint_at_limit (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hg : 0 < g) (hg' : g < 1) (hl : Tendsto γ atTop (𝓝 g))
    {P : ℕ → (Fin n → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, CircleData ν (P j) (ρ j))
    (hf : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold n (γ j))
    (hj : Tendsto (fun j => Stability.joint ν (γ j) (P j)) atTop atTop) :
    Tendsto (fun j => Stability.joint ν g (P j)) atTop atTop := by
  have ht := (threshold_continuousAt n hg.le).tendsto.comp hl
  have hc := lt_min hg (sub_pos.mpr hg')
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [hl.eventually (Ioo_mem_nhds hg hg'), ht.eventually (gt_mem_nhds
    (lt_add_one (threshold n g))), hj.eventually (eventually_ge_atTop
    (B / min g (1 - g) + (threshold n g + 1)))] with j h h₁ h₂
  refine le_trans ?_ (joint_transfer hν hn (d j) hg hg' h.1.le h.2.le)
  rw [mul_comm, ← div_le_iff₀ hc]
  change threshold n (γ j) < _ at h₁
  linarith only [h₁, h₂, hf j]

end Thermal.Stability.Rate.Leading
