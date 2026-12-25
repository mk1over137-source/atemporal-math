import PetalMoments

/-!
# The limit law for random petal diagrams

This is part (a) of Theorem 1 of the paper for one invariant and petal diagrams. The convergence in
law is Conjecture 5 of Even-Zohar, Hass, Linial and Nowik. The only facts about knots that the proof
uses are those in `IsFiniteType`.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

variable {V : ∀ n, Choice (2 * n + 1) → ℝ} {m : ℕ}

/-- The mean of `f` over all petal diagrams with `2 n + 1` petals. -/
noncomputable def mean (n : ℕ) (f : Choice (2 * n + 1) → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin (2 * n + 1)), f (petal π)) / (2 * n + 1).factorial

/-- **Theorem 1(a) for petal diagrams.** Let `v` be a knot invariant of finite type and order at most
`m`, with the value `V n c` on the star diagram with crossing choice `c`. For a uniformly random
petal diagram with `2 n + 1` petals, the law of `v / n ^ m` converges weakly, and all moments
converge to those of the limit. -/
theorem petal_limit_law (hV : IsFiniteType m V) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ mean n fun c ↦ f (V n c / (n : ℝ) ^ m)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ)))) ∧
      ∀ k : ℕ, Integrable (fun x ↦ x ^ k) (μ : Measure ℝ) ∧
        Tendsto (fun n ↦ mean n fun c ↦ (V n c / (n : ℝ) ^ m) ^ k) atTop
          (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))) := by
  obtain ⟨μ, hμ⟩ := hV.isOrderKernel.exists_tendsto_total
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ total (loopSum V) n ω / (n : ℝ) ^ m) law :=
    hμ.forall_aemeasurable n
  let ν (n : ℕ) : ProbabilityMeasure ℝ := ⟨_, Measure.isProbabilityMeasure_map (hm n)⟩
  have hν : Tendsto ν atTop (𝓝 μ) := by
    convert! hμ.tendsto using 2
    exact congrArg 𝓝 (Subtype.ext Measure.map_id).symm
  have e (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
      mean n (fun c ↦ g (V n c / (n : ℝ) ^ m)) = ∫ x, g x ∂(ν n : Measure ℝ) :=
    (hV.mean_petal fun x ↦ g (x / (n : ℝ) ^ m)).trans
      (integral_map (hm n) hg.aestronglyMeasurable).symm
  refine ⟨μ, fun f ↦ ?_, fun k ↦ ?_⟩
  · simpa only [e _ f.continuous] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) f
  · simp only [e _ (continuous_pow k)]
    have hb (n : ℕ) (ω) : |total (loopSum V) n ω / (n : ℝ) ^ m|
        ≤ (range n).powerset.card * sizeBound V m / (n : ℝ) ^ m :=
      hV.isOrderKernel.abs_sum_div_le _ n m ω
    refine tendsto_integral_of_sq_le hν (continuous_pow k) (fun n ↦ ?_)
      (C := errConst (sizeBound (fun n c ↦ V n c ^ k) (k * m)) (k * m)) ?_
    · change Integrable _ (law.map _)
      rw [integrable_map_measure (by fun_prop) (hm n)]
      refine .of_bound (((hm n).pow_const k).pow_const 2).aestronglyMeasurable
        ((((range n).powerset.card * sizeBound V m / (n : ℝ) ^ m) ^ k) ^ 2)
        (.of_forall fun ω ↦ ?_)
      rw [Function.comp_apply, norm_pow, norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hb n ω) k) 2
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h1 := (hV.pow k).isOrderKernel.integral_total_sq_le hn
      have h2 := (hV.pow k).mean_petal (n := n) fun x ↦ (x / (n : ℝ) ^ (k * m)) ^ 2
      rw [← e n (by fun_prop : Continuous fun x : ℝ ↦ (x ^ k) ^ 2)]
      rw [← h2] at h1
      refine (Eq.le ?_).trans h1
      simp only [mean, div_pow, ← pow_mul, mul_comm m k]

end Petal
