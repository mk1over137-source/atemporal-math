/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Identification of the density in the weak lattice limit

For the characteristic function in cycles per unit, the density uses
Mathlib's forward Fourier transform. Test it against smooth cutoffs
before proving its integrability. Two Fourier integral exchanges give
the test identity, and positive cutoffs show that the transform is
real, nonnegative and integrable. Fourier inversion then identifies
the measure from its characteristic function.

The general inversion theorem in Tau Ceti, in a different normalization,
is `MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun`.
The present argument uses the pinned Mathlib alone.
-/

open Filter MeasureTheory Topology
open scoped FourierTransform Real ContDiff SchwartzMap

noncomputable section

namespace LatticeLimit

private lemma inner_flip : (innerₗ ℝ).flip = innerₗ ℝ := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  exact real_inner_comm x y

private lemma cont_inner : Continuous fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2 :=
  continuous_fst.inner continuous_snd

variable {ν : ProbabilityMeasure ℝ}

private lemma cyclicChar_integral (ν : ProbabilityMeasure ℝ) :
    cyclicChar ν = VectorFourier.fourierIntegral 𝐞 (ν : Measure ℝ)
      (-innerₗ ℝ) (fun _ => (1 : ℂ)) := by
  funext s
  rw [cyclicChar, charFun_eq_fourierIntegral']
  have h : -(2 * π)⁻¹ • (2 * π * s) = -s := by
    rw [smul_eq_mul, neg_mul, inv_mul_cancel_left₀ (by positivity)]
  rw [h]
  simp [VectorFourier.fourierIntegral]

/-- The pairing against a Schwartz test function has the correct value
before any integrability assumption on the density itself. -/
theorem cyclicChar_test (h : Integrable (cyclicChar ν)) (f : 𝓢(ℝ, ℂ)) :
    ∫ x, 𝓕 (cyclicChar ν) x * f x = ∫ x, f x ∂(ν : Measure ℝ) := by
  have hi : Integrable (𝓕 (⇑f)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have h₁ := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar cont_inner h (f.integrable (μ := volume))
  rw [inner_flip] at h₁
  have h₂ := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ ℝ) Real.continuous_fourierChar cont_inner.neg
    (integrable_const (μ := (ν : Measure ℝ)) (1 : ℂ)) hi
  have e : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact congrArg Neg.neg (real_inner_comm x y)
  rw [e, ← cyclicChar_integral] at h₂
  refine h₁.trans (h₂.trans ?_)
  simp only [one_smul]
  exact congrArg (fun g : ℝ → ℂ => ∫ x, g x ∂(ν : Measure ℝ))
    (f.continuous.fourierInv_fourier_eq f.integrable hi)

/-- Real candidate for the density in the local limit law. -/
def density (ν : ProbabilityMeasure ℝ) (x : ℝ) : ℝ := (𝓕 (cyclicChar ν) x).re

private lemma zero_transform (h : ¬ Integrable (cyclicChar ν)) :
    𝓕 (cyclicChar ν) = 0 := by
  funext x
  rw [Real.fourier_eq]
  exact integral_undef (mt (Real.fourierIntegral_convergent_iff x).mp h)

private lemma continuous_transform (ν : ProbabilityMeasure ℝ) :
    Continuous (𝓕 (cyclicChar ν)) := by
  by_cases h : Integrable (cyclicChar ν)
  · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar cont_inner h
  · rw [zero_transform h]
    exact continuous_const

private lemma bump_pairing (h : Integrable (cyclicChar ν))
    {c : ℝ} (b : ContDiffBump c) (L : ℂ →L[ℝ] ℝ) :
    ∫ x, b x * L (𝓕 (cyclicChar ν) x) =
      (∫ x, b x ∂(ν : Measure ℝ)) * L 1 := by
  have hs := b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (Complex.ofReal ∘ ⇑b) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have htest := cyclicChar_test h (hs.toSchwartzMap hd)
  change ∫ x, 𝓕 (cyclicChar ν) x * (b x : ℂ) =
    ∫ x, (b x : ℂ) ∂(ν : Measure ℝ) at htest
  have hi : Integrable (fun x => b x • 𝓕 (cyclicChar ν) x) :=
    (b.continuous.smul (continuous_transform ν)).integrable_of_hasCompactSupport
      b.hasCompactSupport.smul_right
  calc
    _ = ∫ x, L (b x • 𝓕 (cyclicChar ν) x) := by
      simp only [map_smul, smul_eq_mul]
    _ = L (∫ x, 𝓕 (cyclicChar ν) x * (b x : ℂ)) := by
      rw [L.integral_comp_comm hi]
      simp only [Complex.real_smul, mul_comm]
    _ = L ((∫ x, b x ∂(ν : Measure ℝ)) • (1 : ℂ)) := by
      rw [htest, ← integral_smul_const]
      simp only [Complex.real_smul, mul_one]
    _ = _ := by rw [map_smul, smul_eq_mul]

private lemma nonneg_by_test {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ c (b : ContDiffBump (c : ℝ)), 0 ≤ ∫ x, b x * g x) (x : ℝ) : 0 ≤ g x := by
  by_contra! hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) x hx
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hn : 0 ≤ -(⇑b * g) := by
    intro y
    change 0 ≤ -(b y * g y)
    by_cases hy : b y = 0
    · simp [hy]
    have hmem : y ∈ Metric.ball x r := b.support_eq ▸
      (show y ∈ Function.support ⇑b from hy)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b.nonneg (show g y < 0 from hb hmem).le)
  have hx' : (-(⇑b * g)) x ≠ 0 := by
    have e : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simpa only [Pi.neg_apply, Pi.mul_apply, e, one_mul, neg_ne_zero] using hx.ne
  have hpos := (b.continuous.mul hc).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) b.hasCompactSupport.mul_right.neg hn hx'
  simp only [Pi.neg_apply, Pi.mul_apply, integral_neg, neg_pos] at hpos
  exact hpos.not_ge (h _ b)

private lemma transform_nonneg (ν : ProbabilityMeasure ℝ)
    (L : ℂ →L[ℝ] ℝ) (hL : 0 ≤ L 1) (x : ℝ) : 0 ≤ L (𝓕 (cyclicChar ν) x) := by
  by_cases h : Integrable (cyclicChar ν)
  swap
  · simp [zero_transform h]
  apply nonneg_by_test (L.continuous.comp (continuous_transform ν)) _ x
  intro c b
  rw [Function.comp_def, bump_pairing h]
  exact mul_nonneg (integral_nonneg fun _ => b.nonneg) hL

theorem density_nonneg (ν : ProbabilityMeasure ℝ) (x : ℝ) :
    0 ≤ density ν x :=
  transform_nonneg ν Complex.reCLM (by simp) x

/-- The imaginary part of the transform vanishes at every point. -/
theorem ofReal_density (ν : ProbabilityMeasure ℝ) (x : ℝ) :
    (density ν x : ℂ) = 𝓕 (cyclicChar ν) x := by
  have hi := transform_nonneg ν Complex.imCLM (by simp) x
  have hi' := transform_nonneg ν (-Complex.imCLM) (by simp) x
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  exact le_antisymm hi (neg_nonneg.mp hi')

private lemma continuous_density (ν : ProbabilityMeasure ℝ) : Continuous (density ν) :=
  Complex.continuous_re.comp (continuous_transform ν)

private lemma integral_ball_le (ν : ProbabilityMeasure ℝ) (r : ℝ) :
    ∫ x in Metric.closedBall 0 r, density ν x ≤ 1 := by
  by_cases h : Integrable (cyclicChar ν)
  swap
  · simp [density, zero_transform h]
  let b : ContDiffBump (0 : ℝ) := ⟨max 1 r, max 1 r + 1, by positivity, by linarith⟩
  have hi : Integrable (fun x => b x * density ν x) :=
    (b.continuous.mul (continuous_density ν)).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right
  calc
    _ = ∫ x in Metric.closedBall 0 r, b x * density ν x :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => by
        rw [b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_right 1 r) hx), one_mul]
    _ ≤ ∫ x, b x * density ν x :=
      setIntegral_le_integral hi (Eventually.of_forall fun x =>
        mul_nonneg b.nonneg (density_nonneg ν x))
    _ = ∫ x, b x ∂(ν : Measure ℝ) := by
      simpa only [density, Complex.reCLM_apply, Complex.one_re, mul_one] using
        (bump_pairing h b Complex.reCLM)
    _ ≤ ∫ _x, (1 : ℝ) ∂(ν : Measure ℝ) :=
      integral_mono (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
        (integrable_const _) fun _ => b.le_one
    _ = 1 := by simp

/-- Integrability follows from the uniform mass bound on nested closed balls. -/
theorem integrable_density (ν : ProbabilityMeasure ℝ) : Integrable (density ν) := by
  have hc := aecover_closedBall (μ := volume) (x := (0 : ℝ))
    (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id)
  refine hc.integrable_of_integral_bounded_of_nonneg_ae 1 ?_
    (Eventually.of_forall (density_nonneg ν)) ?_
  · intro r
    exact (continuous_density ν).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · exact Eventually.of_forall (integral_ball_le ν)

private lemma integrable_transform (ν : ProbabilityMeasure ℝ) :
    Integrable (𝓕 (cyclicChar ν)) :=
  (integrable_density ν).ofReal.congr (Eventually.of_forall (ofReal_density ν))

/-- With integrable scaled characteristic function, Fourier inversion recovers
the full measure, including on arbitrary Borel sets. -/
theorem eq_withDensity (h : Integrable (cyclicChar ν)) :
    (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (density ν x)) := by
  have hc : Continuous (cyclicChar ν) :=
    continuous_charFun.comp (continuous_const.mul continuous_id)
  have hf := hc.fourierInv_fourier_eq h (integrable_transform ν)
  have := isFiniteMeasure_withDensity_ofReal (integrable_density ν).hasFiniteIntegral
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨s,rfl⟩ : ∃ s, t = 2 * π * s :=
    ⟨t / (2 * π), by rw [mul_div_cancel₀ _ (by positivity)]⟩
  change cyclicChar ν s = _
  rw [← congrFun hf s, Real.fourierInv_eq', charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (continuous_density ν).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (density_nonneg ν x), Complex.real_smul, ofReal_density ν x,
    smul_eq_mul, Real.inner_apply, Real.inner_apply, mul_left_comm, mul_comm]

/-- Integrate the density over any measurable event to obtain its probability. -/
theorem probability_eq_integral (h : Integrable (cyclicChar ν)) (S : Set ℝ) :
    (ν : Measure ℝ).real S = ∫ x in S, density ν x := by
  rw [eq_withDensity h, withDensity_real_apply',
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (density_nonneg ν))
      (continuous_density ν).aestronglyMeasurable]

theorem integral_density (h : Integrable (cyclicChar ν)) : ∫ x, density ν x = 1 := by
  simpa using (probability_eq_integral h Set.univ).symm

/-- The eventual finite-period bound passes to every frequency of the
weak limit. The zero-th moment of the envelope gives integrability. -/
theorem integrable_cyclicChar_of_weak {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (μ : ℕ → ProbabilityMeasure ℤ) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ T n / 2 →
      ‖charFun (scaled (μ n) (T n)) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a)) :
    Integrable (cyclicChar ν) := by
  have hi : Integrable (fun s : ℝ => C * Real.exp (-c * ‖s‖ ^ a)) := by
    simpa using integrable_envelope ha hc C 0
  have hf : Continuous (cyclicChar ν) :=
    continuous_charFun.comp (continuous_const.mul continuous_id)
  refine hi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  apply le_of_tendsto (tendsto_series_of_weak hw s).norm
  filter_upwards [hd, hT.eventually (eventually_ge_atTop (2 * |s|))] with n hn ht
  rw [series_eq_charFun]
  exact hn s (by linarith)

/-- Full density and finite-difference conclusion at any diverging scales.
The derivative is taken on the complex inclusion of the real density, so
the mass normalization agrees with `weak_lattice`. -/
theorem weak_lattice_density {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (μ : ℕ → ProbabilityMeasure ℤ) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ T n / 2 →
      ‖charFun (scaled (μ n) (T n)) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a)) :
    ContDiff ℝ ∞ (density ν) ∧
    (∀ x, (density ν x : ℂ) = 𝓕 (cyclicChar ν) x) ∧
    (∀ x, 0 ≤ density ν x) ∧ Integrable (density ν) ∧
    (∫ x, density ν x) = 1 ∧
    (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (density ν x)) ∧
    (∀ S : Set ℝ, (ν : Measure ℝ).real S = ∫ x in S, density ν x) ∧
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      ‖(T n : ℂ) ^ (j + 1) * difference^[j] (mass (μ n)) k -
        iteratedDeriv j (fun x => (density ν x : ℂ)) (k / T n)‖ < ε := by
  have hi := integrable_cyclicChar_of_weak hT μ ν hw ha hc hd
  obtain ⟨hs,hj⟩ := weak_lattice hT μ ν hw ha hc hd
  refine ⟨Complex.reCLM.contDiff.comp hs, ofReal_density ν, density_nonneg ν,
    integrable_density ν, integral_density hi, eq_withDensity hi, probability_eq_integral hi, ?_⟩
  rwa [funext (ofReal_density ν)]

end LatticeLimit
