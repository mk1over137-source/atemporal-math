/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Fourier criteria for uniform lattice limits

The negative sign in Mathlib's real Fourier transform inverts the positive sign
in the characteristic function. We use a half-open period to match interval integrals.
-/

open Filter MeasureTheory Topology
open scoped FourierTransform Real ContDiff

noncomputable section

namespace LatticeLimit

/-- A dominating function and pointwise convergence imply uniform Fourier convergence. -/
theorem uniform_fourier {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {b : ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) volume) (hb : Integrable b)
    (hdom : ∀ n, ∀ᵐ s, ‖F n s‖ ≤ b s)
    (hlim : ∀ᵐ s, Tendsto (fun n => F n s) atTop (𝓝 (f s))) :
    TendstoUniformly (fun n => 𝓕 (F n)) (𝓕 f) atTop := by
  have hle : ∀ᵐ s, ‖f s‖ ≤ b s := by
    filter_upwards [hlim, ae_all_iff.mpr hdom] with s hs h
    exact le_of_tendsto hs.norm (Eventually.of_forall h)
  have hf := hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hlim) hle
  have hF (n) := hb.mono' (hm n) (hdom n)
  have hconv : Tendsto (fun n => ∫ s, ‖f s - F n s‖) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n s => ‖f s - F n s‖) (f := fun _ => (0 : ℝ)) (b + b)
      (fun n => (hf.sub (hF n)).norm.aestronglyMeasurable) (hb.add hb)
    suffices Tendsto (fun n => ∫ s, ‖f s - F n s‖) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) by
      simpa using this
    apply h
    · intro n
      filter_upwards [hle, hdom n] with s hs ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add hs ht)
    · filter_upwards [hlim] with s hs
      simpa using ((tendsto_const_nhds (x := f s)).sub hs).norm
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hconv.eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [dist_eq_norm]
  have heq : 𝓕 f x - 𝓕 (F n) x = 𝓕 (f - F n) x := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact (integral_sub ((Real.fourierIntegral_convergent_iff x).mpr hf)
      ((Real.fourierIntegral_convergent_iff x).mpr (hF n))).symm
  rw [heq]
  exact (Real.norm_fourier_le_integral_norm _ _).trans_lt hn

/-- The positive-sign characteristic series in a period of length `T`. -/
def series (T : ℝ) (p : ℤ → ℂ) (s : ℝ) : ℂ :=
  ∑' k : ℤ, AddCircle.fourier k (s : AddCircle T) • p k

/-- Keep one fundamental frequency interval. -/
def window (T : ℝ) (p : ℤ → ℂ) : ℝ → ℂ :=
  (Set.Ioc (-T / 2) (T / 2)).indicator (series T p)

/-- Fourier inversion on the rescaled lattice, valid for complex summable rows. -/
theorem inversion {T : ℝ} (hT : 0 ≤ T) {p : ℤ → ℂ} (hp : Summable (‖p ·‖)) (k : ℤ) :
    𝓕 (window T p) (k / T) = (T : ℂ) * p k := by
  rcases hT.eq_or_lt with hT | hT
  · subst T
    simp [window, Real.fourier_real_eq]
  let : Fact (0 < T) := ⟨hT⟩
  have hc := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := T) hp) k
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-T / 2),
    show -T / 2 + T = T / 2 by ring,
    intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2)] at hc
  have he (s : ℝ) : (𝐞 (-(s * (k / T))) : ℂ) =
      AddCircle.fourier (-k) (s : AddCircle T) := by
    rw [Real.fourierChar_apply, AddCircle.fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [Real.fourier_real_eq, window, ← Set.indicator_smul, integral_indicator measurableSet_Ioc]
  simp_rw [Circle.smul_def, he]
  rw [← hc, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, ← mul_assoc,
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]
  rfl

/-- One forward difference on the integer lattice. -/
def difference (p : ℤ → ℂ) (k : ℤ) : ℂ := p (k + 1) - p k

/-- The symbol of one forward difference, scaled by the period. -/
def symbol (T s : ℝ) : ℂ := (T : ℂ) * ((𝐞 (-(s / T)) : ℂ) - 1)

/-- The chord is no longer than its arc. -/
theorem norm_symbol_le (T s : ℝ) : ‖symbol T s‖ ≤ (2 * π) * ‖s‖ := by
  by_cases hT : T = 0
  · rw [hT, symbol, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  rw [symbol, norm_mul, Complex.norm_real, Real.fourierChar_apply, mul_comm _ Complex.I]
  refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg T)).trans ?_
  rw [norm_mul, norm_neg, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  exact le_of_eq (by field_simp)

/-- The difference quotient converges pointwise to the derivative multiplier. -/
theorem tendsto_symbol {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (s : ℝ) :
    Tendsto (fun n => symbol (T n) s) atTop (𝓝 (-2 * π * Complex.I * s)) := by
  have hd : HasDerivAt (fun t : ℝ => (𝐞 (-(s * t)) : ℂ)) (-2 * π * Complex.I * s) 0 := by
    have h := (Real.hasDerivAt_fourierChar (-(s * 0))).scomp (0 : ℝ) (h := fun t : ℝ => -(s * t))
      (((hasDerivAt_id' (0 : ℝ)).const_mul s).neg)
    simpa [Function.comp_def, Complex.real_smul, mul_comm, mul_assoc, mul_left_comm] using h
  have hinv : Tendsto (fun n => (T n)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hT.inv_tendsto_atTop, ?_⟩
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    exact inv_ne_zero hn.ne'
  simpa [Function.comp_def, symbol, div_eq_mul_inv, Complex.real_smul] using
    hd.tendsto_slope_zero.comp hinv

/-- Every weighted window has a finite absolute integral. -/
theorem integrable_window_pow (T : ℝ) (p : ℤ → ℂ) (j : ℕ) :
    Integrable (fun s => symbol T s ^ j * window T p s) := by
  have hc : Continuous (series T p) := by
    by_cases hp : Summable (‖p ·‖)
    · unfold series
      refine continuous_tsum (fun i => ?_) hp (fun k s => ?_)
      · simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
        fun_prop
      · rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have he : series T p = fun _ => 0 := by
      funext s
      apply tsum_eq_zero_of_not_summable
      intro h
      apply hp
      simpa only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul] using h.norm
    rw [he]
    exact continuous_const
  have hs : Continuous (symbol T) := by
    unfold symbol
    simp only [Real.fourierChar_apply]
    fun_prop
  have he : (fun s => symbol T s ^ j * window T p s) =
      (Set.Ioc (-T / 2) (T / 2)).indicator (fun s => symbol T s ^ j * series T p s) := by
    funext s
    exact (Set.indicator_mul_right _ (fun t => symbol T t ^ j) (series T p)).symm
  rw [he, integrable_indicator_iff measurableSet_Ioc]
  exact ((hs.pow j).mul hc).integrableOn_Ioc

/-- Multiplication by the symbol computes a forward difference in Fourier space. -/
theorem shift {g : ℝ → ℂ} (hg : Integrable g) (T : ℝ) (k : ℤ) :
    𝓕 (fun s => symbol T s * g s) (k / T) =
      (T : ℂ) * (𝓕 g (((k + 1 : ℤ) : ℝ) / T) - 𝓕 g (k / T)) := by
  have hi (x : ℝ) : Integrable (fun s => 𝐞 (-(s * x)) • g s) := by
    simpa only [Real.inner_apply, mul_comm x] using
      (Real.fourierIntegral_convergent_iff x).mpr hg
  rw [Real.fourier_real_eq, Real.fourier_real_eq, Real.fourier_real_eq,
    ← integral_sub (hi _) (hi _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [show -(s * (((k + 1 : ℤ) : ℝ) / T)) = -(s / T) + -(s * (k / T)) by
    push_cast
    ring]
  simp only [symbol, Circle.smul_def, AddChar.map_add_eq_mul, Circle.coe_mul, smul_eq_mul]
  ring

/-- Exact lattice inversion at every difference order. -/
theorem inversion_difference {T : ℝ} (hT : 0 ≤ T) {p : ℤ → ℂ}
    (hp : Summable (‖p ·‖)) (j : ℕ) (k : ℤ) :
    𝓕 (fun s => symbol T s ^ j * window T p s) (k / T) =
      (T : ℂ) ^ (j + 1) * difference^[j] p k := by
  induction j generalizing k with
  | zero => simpa using inversion hT hp k
  | succ j ih =>
    simp only [pow_succ' _ j, mul_assoc]
    rw [shift (integrable_window_pow T p j), ih, ih, Function.iterate_succ_apply']
    unfold difference
    ring

/-- Stretched exponentials on the line have finite absolute moments of all orders. -/
theorem integrable_envelope {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (C : ℝ) (j : ℕ) :
    Integrable (fun s : ℝ => ‖s‖ ^ j * (C * Real.exp (-c * ‖s‖ ^ a))) := by
  have hr : IntegrableOn (fun s : ℝ => ‖s‖ ^ j * (C * Real.exp (-c * ‖s‖ ^ a)))
      (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < (j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j]) ha hc
    refine IntegrableOn.congr_fun (h.const_mul C) (fun s hs => ?_) measurableSet_Ioi
    rw [Real.rpow_natCast, Real.norm_of_nonneg (Set.mem_Ioi.mp hs).le]
    ring
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hr⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using hr

/-- The moving window eventually contains every fixed frequency. -/
theorem tendsto_window {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {p : ℕ → ℤ → ℂ} {φ : ℝ → ℂ}
    (hlim : ∀ᵐ s, Tendsto (fun n => series (T n) (p n) s) atTop (𝓝 (φ s))) :
    ∀ᵐ s, Tendsto (fun n => window (T n) (p n) s) atTop (𝓝 (φ s)) := by
  filter_upwards [hlim] with s hs
  refine hs.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (2 * s)),
    hT.eventually (eventually_gt_atTop (-2 * s))] with n hn hn'
  exact (Set.indicator_of_mem (show s ∈ Set.Ioc (-(T n) / 2) (T n / 2) from
    ⟨by linarith, by linarith⟩) _).symm

/-- Smooth Fourier limit under domination by a function with finite moments. -/
theorem integrable_limit_weights {F : ℕ → ℝ → ℂ} {φ : ℝ → ℂ} {b : ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hdom : ∀ n, ∀ᵐ s, ‖F n s‖ ≤ b s)
    (hlim : ∀ᵐ s, Tendsto (fun n => F n s) atTop (𝓝 (φ s)))
    (j : ℕ) (hb : Integrable (fun s => ‖s‖ ^ j * b s)) :
    Integrable (fun s => s ^ j • φ s) := by
  have hφ := aestronglyMeasurable_of_tendsto_ae _ hm hlim
  refine hb.mono' ((continuous_id.pow j).aestronglyMeasurable.smul hφ) ?_
  filter_upwards [hlim, ae_all_iff.mpr hdom] with s hs h
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto hs.norm (Eventually.of_forall h))
    (by positivity)

/-- Convergence of Fourier transforms after taking the scaled difference multiplier. -/
theorem uniform_weighted {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {p : ℕ → ℤ → ℂ} {φ : ℝ → ℂ} {b : ℝ → ℝ}
    (hdom : ∀ n, ∀ᵐ s, ‖window (T n) (p n) s‖ ≤ b s)
    (hlim : ∀ᵐ s, Tendsto (fun n => window (T n) (p n) s) atTop (𝓝 (φ s)))
    (j : ℕ) (hb : Integrable (fun s => ‖s‖ ^ j * b s)) :
    TendstoUniformly
      (fun n => 𝓕 (fun s => symbol (T n) s ^ j * window (T n) (p n) s))
      (𝓕 (fun s : ℝ => (-2 * π * Complex.I * s) ^ j • φ s)) atTop := by
  refine uniform_fourier (fun n => (integrable_window_pow (T n) (p n) j).1)
    (hb.const_mul ((2 * π) ^ j)) ?_ ?_
  · intro n
    filter_upwards [hdom n] with s hs
    rw [norm_mul, norm_pow, ← mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_symbol_le _ _) j) hs
      (norm_nonneg _) (by positivity)
  · filter_upwards [hlim] with s hs
    exact ((tendsto_symbol hT s).pow j).mul hs

/-- Uniform local limit for all scaled differences at any scale tending to infinity.
The characteristic series need only converge almost everywhere. -/
theorem uniform_lattice {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {p : ℕ → ℤ → ℂ} (hp : ∀ n, Summable (‖p n ·‖)) {φ : ℝ → ℂ}
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdom : ∀ n, ∀ᵐ s, ‖window (T n) (p n) s‖ ≤ C * Real.exp (-c * ‖s‖ ^ a))
    (hlim : ∀ᵐ s, Tendsto (fun n => series (T n) (p n) s) atTop (𝓝 (φ s))) :
    ContDiff ℝ ∞ (𝓕 φ) ∧
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      ‖(T n : ℂ) ^ (j + 1) * difference^[j] (p n) k -
        iteratedDeriv j (𝓕 φ) (k / T n)‖ < ε := by
  have hw := tendsto_window hT hlim
  have hm (n : ℕ) : AEStronglyMeasurable (window (T n) (p n)) volume := by
    simpa using (integrable_window_pow (T n) (p n) 0).1
  have hi (j : ℕ) := integrable_limit_weights hm hdom hw j (integrable_envelope ha hc C j)
  constructor
  · apply Real.contDiff_fourier
    exact fun i _ => by simpa only [norm_smul, norm_pow] using (hi i).norm
  intro j ε hε
  have he := Real.iteratedDeriv_fourier (N := j) (n := j) (fun i _ => hi i) le_rfl
  rw [he]
  have h := uniform_weighted hT hdom hw j (integrable_envelope ha hc C j)
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε,
    hT.eventually (eventually_gt_atTop 0)] with n hn ht
  intro k
  rw [← inversion_difference ht.le (hp n)]
  simpa only [dist_eq_norm, norm_sub_rev] using hn (k / T n)

/-- At the scale `n²` the difference of order `j` has normalization `n^(2+2j)`. -/
theorem quadratic_lattice {p : ℕ → ℤ → ℂ} (hp : ∀ n, Summable (‖p n ·‖)) {φ : ℝ → ℂ}
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdom : ∀ n : ℕ, ∀ᵐ s,
      ‖window ((n : ℝ) ^ 2) (p n) s‖ ≤ C * Real.exp (-c * ‖s‖ ^ a))
    (hlim : ∀ᵐ s, Tendsto (fun n : ℕ => series ((n : ℝ) ^ 2) (p n) s) atTop (𝓝 (φ s))) :
    ContDiff ℝ ∞ (𝓕 φ) ∧
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      ‖(n : ℂ) ^ (2 + 2 * j) * difference^[j] (p n) k -
        iteratedDeriv j (𝓕 φ) (k / (n : ℝ) ^ 2)‖ < ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa only [Complex.ofReal_pow, Complex.ofReal_natCast, ← pow_mul, mul_add, mul_one,
    add_comm (2 * _)] using uniform_lattice ht hp ha hc hdom hlim

/-- Complex coefficients of an integer probability law. -/
def mass (μ : ProbabilityMeasure ℤ) (k : ℤ) : ℂ := (μ : Measure ℤ).real {k}

/-- The law of the integer divided by a real scale. -/
def scaled (μ : ProbabilityMeasure ℤ) (T : ℝ) : ProbabilityMeasure ℝ :=
  μ.map (fun k => (k : ℝ) / T)

/-- Absolute summability follows from the finite total mass. -/
theorem summable_mass (μ : ProbabilityMeasure ℤ) : Summable (‖mass μ ·‖) := by
  simp only [mass, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, measureReal_def]
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (f := fun k : ℤ => {k}) (fun _ _ h => Set.disjoint_singleton.mpr h)
    (fun _ => measurableSet_singleton _)]
  exact measure_ne_top _ _

/-- The circle series is the characteristic function in the paper's frequency convention. -/
theorem series_eq_charFun (μ : ProbabilityMeasure ℤ) (T s : ℝ) :
    series T (mass μ) s = charFun (scaled μ T) (2 * π * s) := by
  have hi : Integrable (fun k : ℤ =>
      Complex.exp (((2 * π * s : ℝ) : ℂ) * (((k : ℝ) / T : ℝ) : ℂ) * Complex.I))
      (μ : Measure ℤ) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with k
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [scaled, charFun_apply_real, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop), integral_countable hi]
  unfold series
  refine tsum_congr (fun k => ?_)
  rw [AddCircle.fourier_coe_apply, mass, Complex.real_smul, smul_eq_mul, mul_comm]
  push_cast
  congr 2
  ring

/-- A bound on a closed period controls the extension by zero. -/
theorem norm_window_mass_le (μ : ProbabilityMeasure ℤ) {T a c C : ℝ}
    (hd : ∀ s : ℝ, |s| ≤ T / 2 →
      ‖charFun (scaled μ T) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a))
    (hT : 0 ≤ T) (s : ℝ) :
    ‖window T (mass μ) s‖ ≤ C * Real.exp (-c * ‖s‖ ^ a) := by
  have hC : 0 ≤ C := by
    have h := hd 0 (by rw [abs_zero]; positivity)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
  unfold window
  by_cases hs : s ∈ Set.Ioc (-T / 2) (T / 2)
  · rw [Set.indicator_of_mem hs, series_eq_charFun]
    exact hd s (abs_le.mpr ⟨by simpa only [neg_div] using hs.1.le, hs.2⟩)
  · rw [Set.indicator_of_notMem hs, norm_zero]
    exact mul_nonneg hC (Real.exp_pos _).le

/-- Weak convergence of rescaled laws gives convergence at each frequency. -/
theorem tendsto_series_of_weak {μ : ℕ → ProbabilityMeasure ℤ} {ν : ProbabilityMeasure ℝ}
    {T : ℕ → ℝ} (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν)) (s : ℝ) :
    Tendsto (fun n => series (T n) (mass (μ n)) s) atTop (𝓝 (charFun ν (2 * π * s))) := by
  simp only [series_eq_charFun]
  exact (ProbabilityMeasure.tendsto_iff_tendsto_charFun (μ₀ := ν)
    (μ := fun n => scaled (μ n) (T n))).mp hw (2 * π * s)

/-- A probability law's characteristic function in cycles per unit. -/
def cyclicChar (μ : ProbabilityMeasure ℝ) (s : ℝ) : ℂ := charFun μ (2 * π * s)

/-- Weak convergence and stretched-exponential decay imply the quadratic local limit.
No independence assumption on the random variables is needed. -/
theorem weak_quadratic_lattice (μ : ℕ → ProbabilityMeasure ℤ) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto (fun n : ℕ => scaled (μ n) ((n : ℝ) ^ 2)) atTop (𝓝 ν))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ (n : ℕ) (s : ℝ), |s| ≤ (n : ℝ) ^ 2 / 2 →
      ‖charFun (scaled (μ n) ((n : ℝ) ^ 2)) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a)) :
    ContDiff ℝ ∞ (𝓕 (cyclicChar ν)) ∧
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      ‖(n : ℂ) ^ (2 + 2 * j) * difference^[j] (mass (μ n)) k -
        iteratedDeriv j (𝓕 (cyclicChar ν)) (k / (n : ℝ) ^ 2)‖ < ε :=
  @quadratic_lattice (fun n => mass (μ n)) (fun n => summable_mass (μ n))
    (cyclicChar ν) a c C ha hc
    (fun n => Filter.Eventually.of_forall
      (@norm_window_mass_le (μ n) ((n : ℝ) ^ 2) a c C (hd n) (sq_nonneg _)))
    (Filter.Eventually.of_forall
      (@tendsto_series_of_weak μ ν (fun n => (n : ℝ) ^ 2) hw))

/-- The probabilistic criterion along arbitrary diverging scales, including
subsequences of sizes. Only the tail needs a common decay estimate. -/
theorem weak_lattice {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (μ : ℕ → ProbabilityMeasure ℤ) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ T n / 2 →
      ‖charFun (scaled (μ n) (T n)) (2 * π * s)‖ ≤ C * Real.exp (-c * ‖s‖ ^ a)) :
    ContDiff ℝ ∞ (𝓕 (cyclicChar ν)) ∧
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      ‖(T n : ℂ) ^ (j + 1) * difference^[j] (mass (μ n)) k -
        iteratedDeriv j (𝓕 (cyclicChar ν)) (k / T n)‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.and (hT.eventually (eventually_ge_atTop 0)))
  have htail (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have h := uniform_lattice (hT.comp (tendsto_add_atTop_nat N))
    (p := fun n => mass (μ (n + N))) (φ := cyclicChar ν)
    (fun n => summable_mass _) ha hc (C := C)
    (fun n => Eventually.of_forall (norm_window_mass_le _ (htail n).1 (htail n).2))
    (Eventually.of_forall fun s => (tendsto_series_of_weak hw s).comp (tendsto_add_atTop_nat N))
  refine ⟨h.1, fun j ε hε => ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact h.2 j ε hε

end LatticeLimit
