import PetalPermutation

/-!
# Powers of the invariant and convergence of moments

A power of an invariant of finite type is of finite type. This bounds all moments of the scaled
invariant, and the moments converge together with the law.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

variable {V V' : ∀ n, Choice (2 * n + 1) → ℝ} {m m' : ℕ}

theorem IsFiniteType.mobius_flip_eq_zero (hV : IsFiniteType m V) (n : ℕ) (c : Choice (2 * n + 1))
    {E : Finset (Crossing (2 * n + 1))} (hE : m < E.card) :
    mobius (fun T ↦ V n (flip c T)) E = 0 :=
  mobius_eq_zero_of_lt (hV.mobius_flip n c) hE

/-- The product of two invariants of finite type is of finite type. -/
theorem IsFiniteType.mul (hV : IsFiniteType m V) (hV' : IsFiniteType m' V') :
    IsFiniteType (m + m') fun n c ↦ V n c * V' n c where
  alternating n c S hS := by
    have := mobius_mul_eq_zero (E := S) (fun A _ ↦ hV.mobius_flip_eq_zero n c (E := A))
      (fun A _ ↦ hV'.mobius_flip_eq_zero n c (E := A)) (by omega)
    simp only [mobius, pow_add, mul_assoc] at this
    rw [← mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (by simp)
  rotate n h h' hh i top bottom rest := by
    rw [hV.rotate n h h' hh i top bottom rest, hV'.rotate n h h' hh i top bottom rest]
  remove n h hh i hi between := by
    rw [hV.remove n h hh i hi between, hV'.remove n h hh i hi between]

theorem isFiniteType_one : IsFiniteType 0 fun _ _ ↦ 1 where
  alternating n c S hS := by
    obtain ⟨p, rfl⟩ := card_eq_one.1 hS
    rw [← insert_empty_eq, sum_powerset_insert (notMem_empty p)]
    simp
  rotate _ _ _ _ _ _ _ _ := rfl
  remove _ _ _ _ _ _ := rfl

/-- The powers of an invariant of finite type are of finite type. -/
theorem IsFiniteType.pow (hV : IsFiniteType m V) (k : ℕ) :
    IsFiniteType (k * m) fun n c ↦ V n c ^ k := by
  induction k with
  | zero => simpa using isFiniteType_one
  | succ k ih => simpa only [pow_succ, add_mul, one_mul] using ih.mul hV

/-! ### Convergence of means -/

/-- Cut a number off at `R` and `-R`. -/
noncomputable def clip (R y : ℝ) : ℝ := max (-R) (min y R)

theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |clip R y| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_sub_clip_le {R : ℝ} (hR : 0 < R) (y : ℝ) : |y - clip R y| ≤ y ^ 2 / R := by
  rw [le_div_iff₀ hR]
  unfold clip
  rcases le_total y R with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-R) y with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero, zero_mul]
      positivity
    · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
      nlinarith
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- Cutting off changes the mean of a square integrable variable by little. -/
theorem abs_integral_sub_clip_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y Q)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) Q) {C : ℝ} (hYC : ∫ ω, Y ω ^ 2 ∂Q ≤ C) {R : ℝ}
    (hR : 0 < R) : Integrable Y Q ∧ |∫ ω, Y ω ∂Q - ∫ ω, clip R (Y ω) ∂Q| ≤ C / R := by
  have hY1 : Integrable Y Q := by
    refine ((integrable_const (1 : ℝ)).add hY2).mono' hY (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs (Y ω), sq_nonneg (|Y ω| - 1), abs_nonneg (Y ω)]
  have hcl : Integrable (fun ω ↦ clip R (Y ω)) Q := by
    refine .of_bound ?_ R (.of_forall fun ω ↦ abs_clip_le hR.le _)
    exact (by unfold clip; fun_prop : Continuous (clip R)).comp_aestronglyMeasurable hY
  refine ⟨hY1, ?_⟩
  rw [← integral_sub hY1 hcl]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hY1.sub hcl).abs (hY2.div_const R) fun ω ↦
    abs_sub_clip_le hR (Y ω)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hYC hR.le

/-- The second moment of the limit is at most the bound for the sequence. -/
theorem lintegral_sq_le_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ₀ : Measure ℝ) ≤ ENNReal.ofReal C :=
  (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n ↦ (μ n : Measure ℝ)) (hf.pow 2) (fun _ ↦ sq_nonneg _)
    fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans
      (liminf_le_of_frequently_le' hC.frequently)

/-- A bound for the second moments passes to the limit law. -/
theorem integral_sq_le_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ n, Integrable (fun x ↦ f x ^ 2) (μ n : Measure ℝ)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ x, f x ^ 2 ∂(μ n : Measure ℝ) ≤ C) :
    Integrable (fun x ↦ f x ^ 2) (μ₀ : Measure ℝ) ∧ ∫ x, f x ^ 2 ∂(μ₀ : Measure ℝ) ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans hn
  have fatou : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ₀ : Measure ℝ) ≤ ENNReal.ofReal C := by
    refine lintegral_sq_le_of_tendsto hμ hf ?_
    filter_upwards [hC] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn
  have hf2 := (hf.pow 2).aestronglyMeasurable (μ := (μ₀ : Measure ℝ))
  refine ⟨⟨hf2, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact fatou.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hf2]
    exact ENNReal.toReal_le_of_le_ofReal hC0 fatou

/-- Means converge if the laws converge and the second moments are bounded. -/
theorem tendsto_integral_of_sq_le {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ n, Integrable (fun x ↦ f x ^ 2) (μ n : Measure ℝ)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ x, f x ^ 2 ∂(μ n : Measure ℝ) ≤ C) :
    Integrable f μ₀ ∧
      Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂μ₀)) := by
  obtain ⟨hf2, hf2C⟩ := integral_sq_le_of_tendsto hμ hf hint hC
  refine ⟨(abs_integral_sub_clip_le hf.aestronglyMeasurable hf2 hf2C one_pos).1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := 3 * C / ε + 1
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans hf2C
  have hR : 0 < R := by positivity
  have hCR : C / R < ε / 3 := by
    rw [div_lt_iff₀ hR]
    have : ε / 3 * R = C + ε / 3 := by simp only [R]; field_simp
    linarith
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ clip R (f x))
    (by unfold clip; fun_prop) R fun x ↦ abs_clip_le hR.le _
  have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) F
  filter_upwards [hC, Metric.tendsto_nhds.1 hF (ε / 3) (by positivity)] with n hn hFn
  have h1 := (abs_integral_sub_clip_le hf.aestronglyMeasurable (hint n) hn hR).2
  have h2 := (abs_integral_sub_clip_le hf.aestronglyMeasurable hf2 hf2C hR).2
  change dist (∫ x, clip R (f x) ∂(μ n : Measure ℝ)) (∫ x, clip R (f x) ∂(μ₀ : Measure ℝ)) < _
    at hFn
  rw [Real.dist_eq, abs_lt] at hFn ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hFn.1, hFn.2]

end Petal
