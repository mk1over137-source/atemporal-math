/-
Authors: Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
AI-assisted proof development and formalisation by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Gibbs
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Free energy from a weighted partition bound

The marginal calculation adapts the pushforward argument of the LogGas.Circle
lemma `sum_integral_marginal` by Mohan Kolli with Claude. The reference measures are
arbitrary. The joint law is allowed to have unequal coordinate marginals.
-/

open MeasureTheory Filter Real

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {N : ℕ}
  {μ : Measure (Fin N → X)} {ν : Measure X}
  {P Δ : (Fin N → X) → ℝ} {ρ U : X → ℝ}

/-- The one-body density is the sum, rather than the average, of the marginal laws. -/
def HasSummedMarginal (μ : Measure (Fin N → X)) (ν : Measure X)
    (P : (Fin N → X) → ℝ) (ρ : X → ℝ) : Prop :=
  ∑ i, (μ.withDensity fun x ↦ ENNReal.ofReal (P x)).map (fun x ↦ x i) =
    ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)

/-- Integration against a summed marginal, with both densities expressed relative to
the original reference measures. -/
theorem HasSummedMarginal.integrate (hm : HasSummedMarginal μ ν P ρ)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (hr : Measurable ρ) (hr' : ∀ y, 0 ≤ ρ y)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable (fun y ↦ ρ y * f y) ν) :
    Integrable (fun x ↦ P x * ∑ i, f (x i)) μ ∧
    (∫ x, P x * ∑ i, f (x i) ∂μ) = ∫ y, ρ y * f y ∂ν := by
  let M := μ.withDensity fun x ↦ ENNReal.ofReal (P x)
  let L := ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)
  have hM : ∑ i, M.map (fun x ↦ x i) = L := hm
  have hfL : Integrable f L := by
    unfold L
    rw [integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hr' _), smul_eq_mul] using hi
  have hpush := integrable_finsetSum_measure.mp (hM ▸ hfL :
    Integrable f (∑ i, M.map (fun x ↦ x i)))
  have hcoord : ∀ i ∈ Finset.univ, Integrable (fun x ↦ f (x i)) M := fun i h ↦
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hpush i h)
  have hint := integrable_finsetSum Finset.univ hcoord
  have he : (∫ x, ∑ i, f (x i) ∂M) = ∫ y, f y ∂L := by
    rw [integral_finsetSum _ hcoord, ← hM, integral_finsetSum_measure hpush]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  unfold M at hint he
  unfold L at he
  rw [integrable_withDensity_iff_integrable_smul' hP.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  rw [integral_withDensity_eq_integral_toReal_smul hP.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at he
  simpa only [ENNReal.toReal_ofReal (hp _), ENNReal.toReal_ofReal (hr' _), smul_eq_mul]
    using And.intro hint he

/-- The coordinate densities are positive almost everywhere that the joint density
is positive, even when the marginal vanishes on a set of positive measure. -/
theorem HasSummedMarginal.positive (hm : HasSummedMarginal μ ν P ρ)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (hr : Measurable ρ) (hr' : ∀ y, 0 ≤ ρ y) :
    ∀ᵐ x ∂μ, 0 < P x → ∀ i, 0 < ρ (x i) := by
  let f : X → ℝ := fun y ↦ if ρ y = 0 then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const measurable_const
  have hf' : ∀ y, 0 ≤ f y := by
    intro y
    simp only [f]
    split <;> norm_num
  have hz : (fun y ↦ ρ y * f y) = fun _ ↦ (0 : ℝ) := by
    funext y
    by_cases h : ρ y = 0 <;> simp [f, h]
  obtain ⟨hi, he⟩ := hm.integrate hP hp hr hr' hf (hz.symm ▸ integrable_zero _ _ _)
  rw [hz, integral_zero] at he
  have hn : 0 ≤ᵐ[μ] fun x ↦ P x * ∑ i, f (x i) :=
    ae_of_all _ fun x ↦ mul_nonneg (hp x) (Finset.sum_nonneg fun _ _ ↦ hf' _)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  filter_upwards [hzero] with x hx hpos i
  have hs : ∑ j, f (x j) = 0 := (mul_eq_zero.mp hx).resolve_left hpos.ne'
  have hfi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf' (x j)).mp hs i
    (Finset.mem_univ i)
  exact (hr' _).lt_of_ne fun h ↦ by simp [f, h.symm] at hfi

/-- Unnormalised weight from (8), with `Δ` the absolute Vandermonde. -/
noncomputable def gibbsWeight {X : Type*} {N : ℕ} (γ : ℝ) (Δ : (Fin N → X) → ℝ)
    (ρ U : X → ℝ) (x : Fin N → X) : ℝ :=
  Δ x ^ (2 * γ) * ∏ i, exp (2 * γ * U (x i)) * (ρ (x i) / N) ^ (1 - γ)

omit [MeasurableSpace X] in
private theorem weight_formula {γ : ℝ} (hN : 0 < N) {x : Fin N → X}
    (hd : 0 < Δ x) (hs : ∀ i, 0 < ρ (x i)) :
    0 < gibbsWeight γ Δ ρ U x ∧
    log (gibbsWeight γ Δ ρ U x) =
      2 * γ * log (Δ x) + 2 * γ * (∑ i, U (x i)) +
        (1 - γ) * ((∑ i, log (ρ (x i))) - N * log N) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr (i : Fin N) := div_pos (hs i) hn
  have hq (i : Fin N) := rpow_pos_of_pos (hr i) (1 - γ)
  have hf (i : Fin N) := mul_pos (exp_pos (2 * γ * U (x i))) (hq i)
  have hd' := rpow_pos_of_pos hd (2 * γ)
  have hp := Finset.prod_pos (s := Finset.univ) fun i _ ↦ hf i
  refine ⟨mul_pos hd' hp, ?_⟩
  unfold gibbsWeight
  rw [log_mul hd'.ne' hp.ne', log_rpow hd, log_prod (fun i _ ↦ (hf i).ne')]
  simp_rw [log_mul (exp_pos _).ne' (hq _).ne', log_exp, log_rpow (hr _),
    log_div (hs _).ne' hn.ne']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [add_assoc]

/-- Evaluate the cross entropy by the two one-body integrals. The logarithm of
the weight need only be expanded where the joint density is positive. -/
theorem HasSummedMarginal.pairing (hm : HasSummedMarginal μ ν P ρ)
    (γ : ℝ) (hN : 0 < N) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hr : Measurable ρ) (hr' : ∀ y, 0 ≤ ρ y) (hu : Measurable U)
    (hd : ∀ᵐ x ∂μ, 0 < P x → 0 < Δ x) (hPI : Integrable P μ) (h1 : ∫ x, P x ∂μ = 1)
    (hH : Integrable (fun x ↦ P x * (-log (Δ x))) μ)
    (hU : Integrable (fun y ↦ ρ y * U y) ν)
    (hS : Integrable (fun y ↦ ρ y * log (ρ y)) ν) :
    let W := gibbsWeight γ Δ ρ U
    (∀ᵐ x ∂μ, 0 < P x → 0 < W x) ∧ Integrable (fun x ↦ P x * log (W x)) μ ∧
    (∫ x, P x * log (W x) ∂μ) =
      -(2 * γ) * (∫ x, P x * (-log (Δ x)) ∂μ) + 2 * γ * (∫ y, ρ y * U y ∂ν) +
        (1 - γ) * ((∫ y, ρ y * log (ρ y) ∂ν) - N * log N) := by
  have hs := hm.positive hP hp hr hr'
  obtain ⟨hA, hA'⟩ := hm.integrate hP hp hr hr' hu hU
  obtain ⟨hB, hB'⟩ := hm.integrate hP hp hr hr' hr.log hS
  let L x := -(2 * γ) * (P x * (-log (Δ x))) + 2 * γ * (P x * ∑ i, U (x i))
  let R x := (1 - γ) * (P x * (∑ i, log (ρ (x i))) - P x * (N * log N))
  have he : (fun x ↦ P x * log (gibbsWeight γ Δ ρ U x)) =ᵐ[μ] fun x ↦ L x + R x := by
    filter_upwards [hs, hd] with x hx hx'
    dsimp only [L, R]
    rcases (hp x).eq_or_lt with h | h
    · simp [← h]
    rw [(weight_formula (γ := γ) (U := U) hN (hx' h) (hx h)).2]
    ring
  have hL : Integrable L μ := (hH.const_mul _).add (hA.const_mul _)
  have hR : Integrable R μ := (hB.sub (hPI.mul_const _)).const_mul _
  refine ⟨?_, ((hL.add hR).congr he.symm), ?_⟩
  · filter_upwards [hs, hd] with x hx hx' hxP using
      (weight_formula hN (hx' hxP) (hx hxP)).1
  rw [integral_congr_ae he, integral_add hL hR]
  unfold L R
  rw [integral_add (hH.const_mul _) (hA.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hB (hPI.mul_const _),
    integral_mul_const, h1, one_mul, hA', hB']

/-- Free-energy inequality and exact equality criterion from the partition estimate.
Here `Δ` is the modulus of the Vandermonde, `U` the potential of the summed marginal
and `C` the constant term of the bound on the logarithmic partition function.
No restriction on `γ` is needed for the reduction itself. -/
theorem HasSummedMarginal.freeEnergy (hm : HasSummedMarginal μ ν P ρ)
    {γ C : ℝ} (hN : 0 < N) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hr : Measurable ρ) (hr' : ∀ y, 0 ≤ ρ y) (hu : Measurable U)
    (hΔ : ∀ x, 0 ≤ Δ x) (hd : ∀ᵐ x ∂μ, 0 < P x → 0 < Δ x)
    (hPI : Integrable P μ) (h1 : ∫ x, P x ∂μ = 1)
    (hE : Integrable (fun x ↦ P x * log (P x)) μ)
    (hH : Integrable (fun x ↦ P x * (-log (Δ x))) μ)
    (hU : Integrable (fun y ↦ ρ y * U y) ν)
    (hS : Integrable (fun y ↦ ρ y * log (ρ y)) ν)
    (hW : Integrable (gibbsWeight γ Δ ρ U) μ)
    (hdual : log (∫ x, gibbsWeight γ Δ ρ U x ∂μ) ≤ C + γ * ∫ y, ρ y * U y ∂ν) :
    let lhs := 2 * γ * (∫ x, P x * (-log (Δ x)) ∂μ) + ∫ x, P x * log (P x) ∂μ
    let rhs := γ * (∫ y, ρ y * U y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      (C + (1 - γ) * N * log N)
    let W := gibbsWeight γ Δ ρ U
    rhs ≤ lhs ∧ (rhs = lhs ↔ log (∫ x, W x ∂μ) = C + γ * (∫ y, ρ y * U y ∂ν) ∧
      P =ᵐ[μ] fun x ↦ W x / ∫ y, W y ∂μ) := by
  obtain ⟨hs, hL, hpair⟩ := hm.pairing γ hN hP hp hr hr' hu hd hPI h1 hH hU hS
  have hw : 0 ≤ᵐ[μ] gibbsWeight γ Δ ρ U := by
    refine ae_of_all _ fun x ↦ mul_nonneg (rpow_nonneg (hΔ x) _) ?_
    refine Finset.prod_nonneg fun i _ ↦ mul_nonneg (exp_pos _).le ?_
    exact rpow_nonneg (div_nonneg (hr' _) (Nat.cast_nonneg N)) _
  exact freeEnergy_of_dual hPI hW (ae_of_all _ hp) hw h1 hs hE hL hpair hdual

end Thermal
