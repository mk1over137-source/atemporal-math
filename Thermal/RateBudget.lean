/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnvelope

@[expose] public section

/-!
# The two-reference Gibbs identity on the circle

The potential and the density in the weight can come from different
profiles. Pair each logarithm only on the support of the joint law.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} {s σ v : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- The reference of the comparison identity. The product uses s itself
and the prefactor includes the full Dyson cost. -/
def weight (ν : Measure Circle) (γ : ℝ) (σ s : Circle → ℝ) (x : Fin n → Circle) : ℝ :=
  exp (-dysonCost n γ - γ * pairing ν σ σ) * chordProduct x ^ (2 * γ) *
    ∏ i, exp (2 * γ * circlePotential ν σ (x i)) * s (x i) ^ (1 - γ)

theorem weight_nonneg (ν : Measure Circle) (γ : ℝ) (σ : Circle → ℝ)
    (hs : ∀ z, 0 ≤ s z) (x : Fin n → Circle) : 0 ≤ weight ν γ σ s x :=
  mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (chordProduct_nonneg x) _))
    (Finset.prod_nonneg fun _ _ => mul_nonneg (exp_pos _).le (rpow_nonneg (hs _) _))

private theorem weight_log (ν : Measure Circle) (γ : ℝ) (σ : Circle → ℝ)
    {x : Fin n → Circle} (hx : Function.Injective x) (hs : ∀ i, 0 < s (x i)) :
    0 < weight ν γ σ s x ∧
      log (weight ν γ σ s x) = -dysonCost n γ - γ * pairing ν σ σ - 2 * γ * pairSum x +
        2 * γ * (∑ i, circlePotential ν σ (x i)) + (1 - γ) * ∑ i, log (s (x i)) := by
  have hd := chordProduct_pos hx
  have hp (i : Fin n) := rpow_pos_of_pos (hs i) (1 - γ)
  have hi (i : Fin n) := mul_pos (exp_pos (2 * γ * circlePotential ν σ (x i))) (hp i)
  have hc := rpow_pos_of_pos hd (2 * γ)
  have hπ := Finset.prod_pos (s := Finset.univ) fun i _ => hi i
  unfold weight
  refine ⟨mul_pos (mul_pos (exp_pos _) hc) hπ, ?_⟩
  rw [log_mul (mul_pos (exp_pos _) hc).ne' hπ.ne', log_mul (exp_pos _).ne' hc.ne',
    log_exp, log_rpow hd, log_prod (fun i _ => (hi i).ne'), pairSum_eq hx]
  simp_rw [log_mul (exp_pos _).ne' (hp _).ne', log_exp, log_rpow (hs _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

variable [ν.IsHaarMeasure]

private theorem weight_integral (γ : ℝ) (hn : 0 < n) (d : CircleData ν P v)
    (a : Profile ν σ) (r : LogReference ν v s) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let J := weight (n := n) ν γ σ s
    (∀ᵐ x ∂μ, 0 < P x → 0 < J x) ∧ Integrable (fun x => P x * log (J x)) μ ∧
    (∫ x, P x * log (J x) ∂μ) = -dysonCost n γ - γ * pairing ν σ σ -
      2 * γ * (∫ x, P x * pairSum x ∂μ) + 2 * γ * pairing ν v σ +
      (1 - γ) * ∫ z, v z * log (s z) ∂ν := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let _ := Weighted.haar_nullSingleton ν
  have hv := profile_of_law hn d
  have hP := Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  have h := d.hm.positive d.hP d.hp d.hρ d.h0
  have hs : ∀ᵐ x ∂μ, 0 < P x → ∀ i, 0 < s (x i) := by
    filter_upwards [h] with x hx hp i using r.support _ (hx hp i)
  obtain ⟨hU, eU⟩ := d.hm.integrate d.hP d.hp d.hρ d.h0
    (Poisson.measurable_circlePotential ν a.meas) (hv.pair_integrable a)
  obtain ⟨hL, eL⟩ := d.hm.integrate d.hP d.hp d.hρ d.h0 r.meas.log r.cross
  let c := -dysonCost n γ - γ * pairing ν σ σ
  have eq : (fun x => P x * log (weight ν γ σ s x)) =ᵐ[μ]
      fun x => P x * c - 2 * γ * (P x * pairSum x) +
        2 * γ * (P x * ∑ i, circlePotential ν σ (x i)) +
        (1 - γ) * (P x * ∑ i, log (s (x i))) := by
    filter_upwards [hs, distinct_ae ν] with x hx hx'
    rcases (d.hp x).eq_or_lt with h0 | hp
    · simp [← h0]
    rw [(weight_log ν γ σ hx' (hx hp)).2]
    unfold c
    ring
  have hi := (hP.mul_const c).sub' (d.hH.const_mul (2 * γ))
  have hj := hi.add (hU.const_mul (2 * γ))
  refine ⟨?_, (hj.add (hL.const_mul (1 - γ))).congr eq.symm, ?_⟩
  · filter_upwards [hs, distinct_ae ν] with x hx hx' hp using
      (weight_log ν γ σ hx' (hx hp)).1
  rw [integral_congr_ae eq]
  erw [integral_add hj (hL.const_mul (1 - γ)), integral_add hi (hU.const_mul _),
    integral_sub (hP.mul_const _) (d.hH.const_mul _), integral_mul_const, d.h1, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, eU, eL]
  rfl

/-- Exact comparison. Neither reference needs to equal the actual intensity.
The signed energy and the relative entropy have their full coefficients. -/
theorem gibbs_identity (γ : ℝ) (hn : 0 < n) (d : CircleData ν P v)
    (a : Profile ν σ) (r : LogReference ν v s) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let J := weight (n := n) ν γ σ s
    (∀ᵐ x ∂μ, 0 < P x → 0 < J x) ∧
    Integrable (fun x => P x * log (P x / J x)) μ ∧
    relative μ P J = deficit ν γ P v + γ * differenceEnergy ν v σ +
      (1 - γ) * relative ν v s := by
  obtain ⟨hs, hc, he⟩ := weight_integral γ hn d a r
  obtain ⟨hi, eq⟩ := relative_eq d.hp hs d.hE hc
  refine ⟨hs, hi, ?_⟩
  rw [eq, he, (relative_eq d.h0 (ae_of_all _ r.support) d.hS r.cross).2]
  unfold deficit differenceEnergy pairing
  ring

variable {γ : ℝ}

/-- Finite reference mass requires only integrability of s. -/
theorem weight_integrable (n : ℕ) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (a : Profile ν σ)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    Integrable (weight (n := n) ν γ σ s) (Measure.pi fun _ => ν) := by
  obtain ⟨A, -, hb⟩ := Poisson.V_bounded a.mass a.nn a.ent
  let t z := exp (2 * γ * circlePotential ν σ z)
  have ht : Measurable t :=
    (measurable_const.mul (Poisson.measurable_circlePotential ν a.meas)).exp
  have h (z) : |t z| ≤ exp (2 * γ * A) := by
    unfold t
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hb z)) (by positivity))
  have hf := integrable_tilt_power (sub_nonneg.mpr hg) (sub_le_self 1 hγ) hs h hi hm ht
  have hp := Integrable.fintype_prod (f := fun _ : Fin n => fun z => t z * s z ^ (1 - γ))
    (μ := fun _ => ν) fun _ => hf
  have hc : Continuous (fun x : Fin n → Circle =>
      exp (-dysonCost n γ - γ * pairing ν σ σ) * chordProduct x ^ (2 * γ)) :=
    continuous_const.mul (Weighted.continuous_weight hγ)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hp.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun x => hB x (Set.mem_univ _))

private theorem restrict_log {X : Type*} [MeasurableSpace X] {μ : Measure X} {f J : X → ℝ}
    {E : Set X} (hf : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1)
    (he : Integrable (fun x => f x * log (f x)) μ)
    (hJ : Integrable J μ) (hj : ∀ x, 0 ≤ J x) (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < J x)
    (hc : Integrable (fun x => f x * log (J x)) μ)
    (hm : MeasurableSet E) (hE : ∀ᵐ x ∂μ, 0 < f x → x ∈ E) :
    0 < (∫ x in E, J x ∂μ) ∧ -log (∫ x in E, J x ∂μ) ≤ relative μ f J := by
  have hW := hJ.indicator hm
  have hw : 0 ≤ᵐ[μ] E.indicator J :=
    ae_of_all _ fun _ => Set.indicator_nonneg (fun x _ => hj x) _
  have hp : 0 ≤ᵐ[μ] f := ae_of_all _ hf
  have ha : ∀ᵐ x ∂μ, 0 < f x → 0 < E.indicator J x := by
    filter_upwards [hs, hE] with x hx hx' h
    rw [Set.indicator_of_mem (hx' h)]
    exact hx h
  have eq : (fun x => f x * log (J x)) =ᵐ[μ] fun x => f x * log (E.indicator J x) := by
    filter_upwards [hE] with x hx
    rcases (hf x).eq_or_lt with h | h
    · simp [← h]
    rw [Set.indicator_of_mem (hx h)]
  rw [← integral_indicator hm, (relative_eq hf hs he hc).2, integral_congr_ae eq]
  have h := (gibbs (Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero))
    hW hp hw h1 ha he (hc.congr eq)).1
  exact ⟨mass_pos_of_support hW hp hw h1 ha, by linarith only [h]⟩

/-- The lower bound for a law confined to an exceptional event. -/
theorem gibbs_restricted (hn : 0 < n) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (d : CircleData ν P v)
    (a : Profile ν σ) (r : LogReference ν v s) (hi : Integrable s ν)
    {E : Set (Fin n → Circle)} (hm : MeasurableSet E)
    (hE : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x → x ∈ E) :
    let Z := ∫ x in E, weight ν γ σ s x ∂Measure.pi (fun _ => ν)
    0 < Z ∧ -log Z ≤ deficit ν γ P v + γ * differenceEnergy ν v σ +
      (1 - γ) * relative ν v s := by
  obtain ⟨hs, hc, -⟩ := weight_integral γ hn d a r
  have h := restrict_log d.hp d.h1 d.hE
    (weight_integrable n hγ hg a r.meas r.nn hi) (weight_nonneg ν γ σ r.nn) hs hc hm hE
  rw [(gibbs_identity γ hn d a r).2.2] at h
  exact h

private theorem relative_upper {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f J : X → ℝ} {Z : ℝ} (hZ : 0 < Z) (hf : ∀ x, 0 ≤ f x)
    (h1 : ∫ x, f x ∂μ = 1) (hi : Integrable (fun x => f x * log (f x / J x)) μ)
    (h : ∀ᵐ x ∂μ, Z * f x ≤ J x) : relative μ f J ≤ -log Z := by
  have ht := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have he : (fun x => f x * log (f x / J x)) ≤ᵐ[μ] fun x => f x * (-log Z) := by
    filter_upwards [h] with x hx
    rcases (hf x).eq_or_lt with h0 | hp
    · simp [← h0]
    have hj := (mul_pos hZ hp).trans_le hx
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [← log_inv]
    apply log_le_log (div_pos hp hj)
    rw [div_le_iff₀ hj, ← div_eq_inv_mul, le_div_iff₀ hZ, mul_comm]
    exact hx
  exact (integral_mono_ae hi (ht.mul_const _) he).trans_eq
    (by rw [integral_mul_const, h1, one_mul])

/-- Subdensity test for the *uncentred* trial law. If the trial is W/Z,
the premise on the weight says precisely W ≤ J almost everywhere. -/
theorem subdensity_test (hn : 0 < n) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (d : CircleData ν P v)
    (a : Profile ν σ) (r : LogReference ν v s) (hi : Integrable s ν)
    (hm : (∫ z, v z ∂ν) = ∫ z, s z ∂ν) {Z : ℝ} (hZ : 0 < Z)
    (h : ∀ᵐ x ∂Measure.pi (fun _ => ν), Z * P x ≤ weight ν γ σ s x) :
    deficit ν γ P v ≤ -log Z := by
  obtain ⟨-, hJ, he⟩ := gibbs_identity γ hn d a r
  have hv := profile_of_law hn d
  have hu := relative_upper hZ d.hp d.h1 hJ h
  rw [he] at hu
  exact (le_add_of_nonneg_right
    (mul_nonneg hγ (differenceEnergy_nonneg hv a))).trans
      ((le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hg) (r.nonneg hv hi hm))).trans hu)

/-- Transport the gain to a centred law. The map is retained for estimates
on the transformed entropy, which is not asserted to be invariant. -/
theorem centred_gain (hn : 0 < n) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (d : CircleData ν P v)
    (a : Profile ν σ) (r : LogReference ν v σ)
    (hm : (∫ z, v z ∂ν) = ∫ z, σ z ∂ν) {Z : ℝ} (hZ : 0 < Z)
    (h : ∀ᵐ x ∂Measure.pi (fun _ => ν), Z * P x ≤ weight ν γ σ σ x) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    ∃ (b : ℂ) (hb : ‖b‖ < 1) (Q : (Fin n → Circle) → ℝ) (u : Circle → ℝ),
      admissible ν Q u ∧
      (μ.withDensity fun x => ENNReal.ofReal (P x)).map (Mobius.shifts hb) =
        μ.withDensity (fun x => ENNReal.ofReal (Q x)) ∧
      exp (threshold n γ) * Z ≤ exp (threshold n γ - deficit ν γ Q u) := by
  obtain ⟨b, hb, Q, u, e, he, hQ, h0⟩ := d.center hn γ
  refine ⟨b, hb, Q, u, ⟨e, ?_⟩, hQ, ?_⟩
  · have hh := circle_moment ν u 0
    simpa [Complex.real_smul, h0] using hh.symm
  · rw [he, ← exp_log hZ, ← exp_add, exp_le_exp]
    linarith only [subdensity_test hn hγ hg d a r a.mass hm hZ h]

end Thermal.Stability.Rate
