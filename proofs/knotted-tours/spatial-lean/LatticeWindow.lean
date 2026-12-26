/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeTail
import LatticeBand
import LatticeEnvelope

/-! # Uniform absorption on a logarithmically growing central interval -/
open MeasureTheory Real Filter Topology
namespace LatticeLimit
noncomputable section
variable {μ : ProbabilityMeasure ℤ} {L c C n : ℝ}

/-- The smoothing width n^(-1/20). -/
def width (n : ℝ) := exp (-log n /20)

/-- The interval lower estimate obtained before discretizing to one lattice site. -/
def Smoothed (μ : ProbabilityMeasure ℤ) (n c C : ℝ) : Prop :=
  ∀ k : ℤ, width n * (c * exp (-C * √|(k:ℝ)/n^2|)) - C * exp (-log n/4) / (width n)^3 ≤
    (μ : Measure ℤ).real {i : ℤ | |(i:ℝ)/n^2 - k/n^2| ≤ 2 * width n}

theorem width_pow (n : ℝ) : (width n)^5 = exp (-log n /4) := by
  unfold width
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

private theorem mesh (hn : 1 ≤ n) : 1/n^2 ≤ width n := by
  have hp : 0 < n := by linarith
  unfold width
  rw [one_div, ← exp_log (pow_pos hp 2), ← exp_neg, log_pow, exp_le_exp]
  push_cast
  linarith [log_nonneg hn]

theorem Smoothed.discrete (h : Smoothed μ n c C) (g : Gradient μ (n^2) L)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (k : ℤ) :
    c/5 * exp (-C * √|(k:ℝ)/n^2|) - (C/5+2*L)*width n ≤ n^2 * atom μ k := by
  have hp : 0 < width n := exp_pos _
  have hpos : 0 < n := by linarith
  refine le_trans ?_ (g.atom_lower (by positivity) hL hp (mesh hn) k _ _ (h k))
  rw [← width_pow]
  apply le_of_eq
  field_simp
  ring

private theorem eventually_small (hc : 0 < c) (C L : ℝ) :
    ∀ᶠ n : ℝ in atTop, (C/5+2*L) * exp (-log n/40) ≤ c/10 := by
  have ht : Tendsto (fun n : ℝ => -log n/40) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_log_atTop).atBot_div_const (by norm_num)
  have hm := (tendsto_exp_atBot.comp ht).const_mul (C/5+2*L)
  rw [mul_zero] at hm
  exact hm.eventually (ge_mem_nhds (by positivity : (0:ℝ) < c/10))

theorem central (hc : 0 < c) (hC : 0 < C) (hL : 0 ≤ L) :
    ∀ᶠ n : ℝ in atTop, ∀ ν : ProbabilityMeasure ℤ, Smoothed ν n c C →
    Gradient ν (n^2) L → ∀ k : ℤ, |(k:ℝ)/n^2| ≤ (log n / (40*C))^2 →
      c/10 * exp (-C * √|(k:ℝ)/n^2|) ≤ n^2 * atom ν k := by
  filter_upwards [eventually_small hc C L, eventually_ge_atTop (1:ℝ)] with n hs hn ν h g k hk
  have hr : 0 ≤ log n := log_nonneg hn
  have hx := sqrt_le_iff.mpr ⟨by positivity, hk⟩
  have hy : exp (-log n/40) ≤ exp (-C * √|(k:ℝ)/n^2|) := by
    rw [exp_le_exp]
    linarith [(le_div_iff₀ (by positivity : 0 < 40*C)).mp hx]
  have ht : (C/5+2*L) * width n ≤ c/10 * exp (-C * √|(k:ℝ)/n^2|) := by
    rw [show width n = exp (-log n/40) * exp (-log n/40) by
      unfold width; rw [← exp_add]; ring_nf, ← mul_assoc]
    exact mul_le_mul hs hy (exp_pos _).le (by positivity)
  linarith [h.discrete g hL hn k]

end
end LatticeLimit
