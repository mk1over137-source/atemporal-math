/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingLogPotential

@[expose] public section

/-!
# Vanishing potential error uniform over the Poisson family
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {ε : ℝ}

private theorem cutoff_budget (N M : ℝ) (hε : 0 < ε) :
    ∃ A δ : ℝ, 2 ≤ A ∧ 0 < δ ∧
      2 * (A * √(4 * N * δ) + 2 * δ + 2 * (N / (2 * π)) * exp (-A / 2) * M) ≤ ε := by
  have ht : Tendsto (fun x : ℝ => exp (-x / 2)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have hs : Tendsto (fun x : ℝ => 2 * (2 * (N / (2 * π)) * exp (-x / 2) * M))
      atTop (𝓝 0) := by
    simpa using (((ht.const_mul (2 * (N / (2 * π)))).mul_const M).const_mul 2)
  obtain ⟨A, hA, he⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hs.eventually (gt_mem_nhds hε))).exists
  let f (δ : ℝ) := 2 * (A * √(4 * N * δ) + 2 * δ + 2 * (N / (2 * π)) * exp (-A / 2) * M)
  have h : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < ε := by simpa [f] using he
  obtain ⟨δ, hp, hδ⟩ := (eventually_mem_nhdsWithin.and
    ((h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (gt_mem_nhds h₀))).exists
  exact ⟨A, δ, hA, hp, hδ.le⟩

theorem small_potential (hν : ν.real univ = 2 * π) (hn : 0 < n) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {u : Circle → ℝ} {a : ℂ}, ‖a‖ < 1 → Profile ν u →
      (∫ z, u z ∂ν) = n → relative ν u (fun z => n * poissonP a z) ≤ δ →
      ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (fun z => n * poissonP a z) z| ≤ ε := by
  obtain ⟨A, δ, hA, hd, hb⟩ := cutoff_budget n (chordMass ν) hε
  refine ⟨δ, hd, ?_⟩
  intro u a ha d hm h
  let v z := n * poissonP a z
  have hv : Continuous v := continuous_const.mul (poissonP_continuous ha)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have e : Profile ν v := profile_continuous ν hv (fun z => (mul_pos hp (poissonP_pos ha z)).le)
  have he : (∫ z, u z ∂ν) = ∫ z, v z ∂ν := by
    unfold v
    rw [hm, integral_const_mul, poissonP_mass ν hν ha, mul_one]
  have hs : movedDensity ha v = fun _ => n / (2 * π) := reference_move ha n
  have ht := potential_remainder (d.moved ha) (div_pos hp two_pi_pos)
    (by rw [← hs, (piece_shift ha d.meas d.mass).2, (piece_shift ha e.meas e.mass).2, he]) hA
  have hd' := moved_distance ν ha d.meas e.meas
  rw [hs] at hd'
  rw [← hs, hd', relative_moved ha d.meas e.meas] at ht
  have hp' : 0 < ν.real univ := hν.symm ▸ two_pi_pos
  filter_upwards [signed_transfer hp' ha d e he ht] with z hz
  have hk := Real.le_sqrt_of_sq_le ((fit_pinsker hν hn ha d hm).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))
  exact hz.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left hk (by linarith only [hA]))
    (mul_le_mul_of_nonneg_left h (by norm_num))) _) (by norm_num)) hb)

end Thermal.Stability.Rate.Leading
