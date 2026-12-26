/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeWindow
import LatticeLocal

/-! # Joint square-root envelope and moment control at quadratic scale -/
open MeasureTheory Real Filter Topology
namespace LatticeLimit
noncomputable section
variable {K L c C : ℝ} {μ : ℕ → ProbabilityMeasure ℤ}

theorem high_control {T : ℕ → ℝ} (hh : ∀ n, High (μ n) (T n) K) :
    Controlled (fun n => scaled (μ n) (T n)) := by
  constructor
  · intro n k
    simp only []
    rw [scaled, ProbabilityMeasure.toMeasure_map]
    apply (integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable).mpr
    refine (((hh n k).1).add (integrable_const (1:ℝ))).mono' (by fun_prop) ?_
    filter_upwards with i
    simp only [Function.comp_apply, norm_pow, Real.norm_eq_abs, Pi.add_apply, pow_mul']
    nlinarith [sq_nonneg (|(i:ℝ)/T n|^k - 1/2)]
  intro k
  refine ⟨(K * (k:ℝ)^2)^(2*k), Eventually.of_forall fun n => ?_⟩
  simp only []
  rw [scaled, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop), Nat.mul_comm k 2]
  simpa only [(even_two_mul k).pow_abs] using (hh n k).2

theorem shape (hc : 0 < c) (hC : 0 < C) (hL : 0 < L) (hK : 0 < K)
    (hg : ∀ n : ℕ, Gradient (μ n) ((n:ℝ)^2) L)
    (hh : ∀ n, High (μ n) ((n:ℝ)^2) K)
    (hi : ∀ᶠ n in atTop, Smoothed (μ n) n c C) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ (n : ℕ) (k : ℤ), (n:ℝ)^2 * atom (μ n) k ≤ b * exp (-a * √|(k:ℝ)/(n:ℝ)^2|)) ∧
      Window (fun n : ℕ => (n:ℝ)^2) (fun n => (log n / (40*C))^2) μ a b := by
  let a := min (c/10) (1/(2*√(4*K)))
  let b := max C (√(4*L) * exp (1/2))
  have hu (n : ℕ) (k : ℤ) :
      (n:ℝ)^2 * atom (μ n) k ≤ b * exp (-a * √|(k:ℝ)/(n:ℝ)^2|) := by
    refine ((hh n).upper (hg n) hK hL k).trans ?_
    have hx : 0 < b := lt_of_lt_of_le hC (le_max_left _ _)
    exact mul_le_mul (le_max_right _ _) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (sqrt_nonneg _))) (exp_pos _).le hx.le
  refine ⟨a,b,by unfold a; positivity, lt_of_lt_of_le hC (le_max_left _ _),hu,?_⟩
  filter_upwards [hi, tendsto_natCast_atTop_atTop.eventually (central hc hC hL.le)]
    with n hs hl k hk
  refine ⟨le_trans ?_ (hl (μ n) hs (hg n) k hk), hu n k⟩
  exact mul_le_mul (min_le_left _ _) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_max_left _ _)) (sqrt_nonneg _))) (exp_pos _).le (by positivity)

end
end LatticeLimit
