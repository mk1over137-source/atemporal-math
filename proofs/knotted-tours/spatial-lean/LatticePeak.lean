/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeEnvelope

/-! # Attainment and convergence of the peak and point probabilities -/

namespace LatticeLimit
open Filter MeasureTheory Topology
noncomputable section

variable {T : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℤ} {f : ℝ → ℝ}

theorem maximum_of_upper (hf : Continuous f) (h₀ : 0 < f 0) {c C : ℝ}
    (hc : 0 < c) (h : ∀ x, f x ≤ C * Real.exp (-c * Real.sqrt |x|)) :
    ∃ x, ∀ y, f y ≤ f x := by
  have ht : Tendsto (fun r : ℝ => C * Real.exp (-c * Real.sqrt r)) atTop (𝓝 0) := by
    have hr := tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hc) Real.tendsto_sqrt_atTop
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hr).const_mul C
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h₀))
  let r := max 0 b
  have hz : (0:ℝ) ∈ Set.Icc (-r) r :=
    abs_le.mp (by rw [abs_zero]; exact le_max_left _ _)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  rcases le_total |y| r with hy | hy
  · exact hx (abs_le.mp hy)
  · exact (h y).trans ((hb _ ((le_max_right _ _).trans hy)).le.trans (hx hz))

/-- Maximum atom, expressed as a supremum over all integer values. -/
def largest (μ : ProbabilityMeasure ℤ) : ℝ := ⨆ k, atom μ k

private theorem atom_le (μ : ProbabilityMeasure ℤ) (k : ℤ) : atom μ k ≤ largest μ := by
  apply le_ciSup _ k
  refine ⟨1,?_⟩
  rintro _ ⟨j,rfl⟩
  exact measureReal_le_one

theorem LocalApprox.peak (h : LocalApprox T μ f) (hf : Continuous f)
    (hT : Tendsto T atTop atTop) {x : ℝ} (hx : ∀ y, f y ≤ f x) :
    Tendsto (fun n => T n * largest (μ n)) atTop (𝓝 (f x)) := by
  have ht := h.along (fun n => ⌊x*T n⌋) (grid_limit hT x) hf.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₂ := half_pos hε
  filter_upwards [hT.eventually (eventually_gt_atTop 0), h (ε/2) h₂,
    Metric.tendsto_nhds.mp ht ε hε] with n hn h₁ h₃
  rw [Real.dist_eq] at h₃ ⊢
  have hu : largest (μ n) ≤ (f x + ε/2) / T n := by
    apply ciSup_le
    intro k
    rw [le_div_iff₀ hn,mul_comm]
    linarith [(abs_lt.mp (h₁ k)).2,hx (k / T n)]
  have hl := mul_le_mul_of_nonneg_left (atom_le (μ n) ⌊x*T n⌋) hn.le
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.mp h₃).1]
  · linarith [(le_div_iff₀ hn).mp hu]

end
end LatticeLimit
