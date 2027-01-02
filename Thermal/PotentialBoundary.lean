/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialCost
public import Thermal.PoissonL1
public import Thermal.PoissonEvolution
public import Thermal.RateBound
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Boundary data for an arbitrary density of finite entropy

Start with the L¹ convergence of the Poisson averages. The partition
inequality only needs a sequence at the initial endpoint, so the
convergence in measure theorem gives the required pointwise convergence
on a full-measure set without any extra differentiation hypothesis.
-/

open MeasureTheory Filter Topology Real Set

noncomputable section

namespace Thermal.Poisson

private theorem sample {ν : Measure Circle} {f : ℝ → Circle → ℝ} {g : Circle → ℝ}
    (hf : ∀ s, Integrable (f s) ν) (hg : Integrable g ν)
    (ht : Tendsto (fun s => ∫ x, |f s x - g x| ∂ν) (𝓝[>] 0) (𝓝 0)) :
    ∃ τ : ℝ → ℝ, (∀ s, 0 < τ s) ∧ Tendsto τ (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᵐ x ∂ν, Tendsto (fun s => f (τ s) x) (𝓝[>] 0) (𝓝 (g x)) := by
  have hm : TendstoInMeasure ν f (𝓝[>] 0) g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun s => ?_
    have hi := (hf s).sub hg
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    rfl
  obtain ⟨a, ha, hx⟩ := hm.exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually self_mem_nhdsWithin)
  let b (s : ℝ) := ⌊s⁻¹⌋₊ + N
  have hb : Tendsto b (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun s => Nat.le_add_right ⌊s⁻¹⌋₊ N)
      (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero)
  exact ⟨a ∘ b, fun s => hN _ (Nat.le_add_left _ _), ha.comp hb, hx.mono fun _ h => h.comp hb⟩

/-- All boundary inputs along a sampled path, with no regularity of the
density beyond measurability and finite entropy. -/
theorem boundary (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {ρ : Circle → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν)
    (hn : 0 < n) (hmass : ∫ x, ρ x ∂ν = n) :
    let hi := Integrable.of_integral_ne_zero (hmass.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
    Nonempty (Along (evolution ν hν hγ hγ' (finite hi h0 he)
      (fun _ => p_positive ν h0 hn hmass))) := by
  have hi := Integrable.of_integral_ne_zero (hmass.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi h0 he
  have hL := p_L1 ν hν hi hn hmass
  have hp (s : ℝ) : Integrable (p n (circleModes ν ρ) s) ν :=
    (p_continuous ht n s).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨τ, hτ, hlim, hpt⟩ := sample (f := fun s y => p n (circleModes ν ρ) s y / (2 * π))
    (fun s => (hp s).div_const _) (hi.div_const (n : ℝ)) hL
  have hw := Weighted.continuous_weight (n := n) hγ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨A, hA, hA'⟩ := V_bounded hi h0 he
  exact ⟨⟨τ, fun s _ => hτ s, hlim, {
    lower := hγ
    upper := hγ'
    vandermonde := hw.measurable
    bounded := ⟨B, fun x => hB x (mem_univ x)⟩
    potential := measurable_circlePotential ν hρ
    approximant := fun s => (V_continuous ht (τ s)).measurable
    potentialBound := ⟨A, fun s x => le_of_abs_le (hA (τ s) x), fun x => le_of_abs_le (hA' x)⟩
    potentialLimit := ae_of_all _ fun x => (V_tendsto hi h0 he x).comp hlim
    density := hρ
    approxDensity := fun s => (p_continuous ht n (τ s)).measurable
    nonneg := h0
    approxNonneg := fun s x => (p_positive ν h0 hn hmass (hτ s) x).le
    finite := hi
    approxFinite := fun s => hp (τ s)
    densityLimit := hpt
    normLimit := hL.comp hlim
    reference := rfl }⟩⟩

end Thermal.Poisson
