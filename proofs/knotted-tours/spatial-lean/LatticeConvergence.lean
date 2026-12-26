/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticePeak

/-! # Convergence of moments from uniform higher moments -/

open Filter MeasureTheory Topology
namespace LatticeLimit
noncomputable section

private def clip (M x : ℝ) := max (-M) (min M x)

private theorem ends {M : ℝ} (hM : 0 < M) (x : ℝ) : -M ≤ clip M x ∧ clip M x ≤ M :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private def truncatePower (k : ℕ) (M : ℝ) (hM : 0 < M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => clip M (x^k),by unfold clip; fun_prop⟩
    (2*M) (by
      intro x y
      rw [Real.dist_eq,abs_le]
      change -(2*M) ≤ clip M (x^k) - clip M (y^k) ∧ clip M (x^k) - clip M (y^k) ≤ 2*M
      constructor <;> linarith [ends hM (x^k),ends hM (y^k)])

private theorem error {M : ℝ} (hM : 0 < M) (x : ℝ) :
    |x - clip M x| ≤ x^2/M := by
  rw [le_div_iff₀ hM]
  rcases le_total x (-M) with h|h
  · rw [clip,max_eq_left ((min_le_right _ _).trans h), abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ -M-x by linarith) (show 0 ≤ -x by linarith)]
  rcases le_total x M with g|g
  · rw [clip,min_eq_right g,max_eq_right h,sub_self,abs_zero,zero_mul]
    exact sq_nonneg _
  · rw [clip,min_eq_left g,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr g) (by linarith : 0 ≤ x)]

variable {ν : ProbabilityMeasure ℝ}

private theorem integral_error {M : ℝ} (hM : 0 < M) (k : ℕ)
    (hf : ∀ j : ℕ, Integrable (fun x => x^j) (ν : Measure ℝ)) :
    |(∫ x, x^k ∂(ν : Measure ℝ)) - ∫ x, truncatePower k M hM x ∂(ν : Measure ℝ)| ≤
      (∫ x, x^(k*2) ∂(ν : Measure ℝ)) / M := by
  rw [← integral_sub (hf k) (BoundedContinuousFunction.integrable _ _), ← integral_div]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hf k).sub (BoundedContinuousFunction.integrable _ _)).abs ((hf _).div_const _) ?_)
  intro x
  simpa only [pow_mul] using! error hM (x^k)

/-- All moments for the finite laws and a uniform bound at each even order. -/
def Controlled (ρ : ℕ → ProbabilityMeasure ℝ) : Prop :=
  (∀ n, ∀ k : ℕ, Integrable (fun x => x^k) (ρ n : Measure ℝ)) ∧
  ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, (∫ x, x^(k*2) ∂(ρ n : Measure ℝ)) ≤ B

theorem Controlled.moments {ρ : ℕ → ProbabilityMeasure ℝ} (h : Controlled ρ)
    (hw : Tendsto ρ atTop (𝓝 ν))
    (hf : ∀ j : ℕ, Integrable (fun x => x^j) (ν : Measure ℝ)) (k : ℕ) :
    Tendsto (fun n => ∫ x, x^k ∂(ρ n : Measure ℝ)) atTop (𝓝 (∫ x, x^k ∂(ν : Measure ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := h.2 k
  let b := ∫ x, x^(k*2) ∂(ν : Measure ℝ)
  obtain ⟨M,hM,hM'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_const_nhds (x := B+b)).div_atTop tendsto_id |>.eventually
      (gt_mem_nhds (half_pos hε)))).exists
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (truncatePower k M hM)
  filter_upwards [hB,Metric.tendsto_nhds.mp hu (ε/2) (half_pos hε)] with n hn he
  have h₁ := (integral_error hM k (h.1 n)).trans (div_le_div_of_nonneg_right hn hM.le)
  have h₂ := integral_error hM k hf
  change (B+b)/M < ε/2 at hM'
  rw [add_div] at hM'
  dsimp only [b] at hM'
  rw [Real.dist_eq,abs_lt] at he ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

end
end LatticeLimit
