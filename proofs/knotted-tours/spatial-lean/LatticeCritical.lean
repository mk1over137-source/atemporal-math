/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticePeriod
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Critical residue classes with moving representative and modulus -/
open MeasureTheory Filter Real Topology
namespace LatticeLimit
noncomputable section

theorem LocalApprox.periodized {T : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℤ} {f : ℝ → ℝ}
    (h : LocalApprox T μ f) (hf : Continuous f) (hT : ∀ᶠ n in atTop, 0 < T n) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hu : ∀ᶠ n in atTop, ∀ k : ℤ, T n * atom (μ n) k ≤ b * exp (-a * √|(k:ℝ)/T n|))
    {q u : ℕ → ℤ} {d x : ℝ} (hd : 0 < d)
    (hq : Tendsto (fun n => (q n:ℝ)/T n) atTop (𝓝 d))
    (hx : Tendsto (fun n => (u n:ℝ)/T n) atTop (𝓝 x)) :
    Summable (fun j : ℤ => f (x + j*d)) ∧
    Tendsto (fun n => (q n:ℝ) * (μ n : Measure ℤ).real {k | u n ≡ k [ZMOD q n]})
      atTop (𝓝 (d * ∑' j : ℤ, f (x+j*d))) := by
  let v (n : ℕ) (j : ℤ) := T n * atom (μ n) (u n + q n*j)
  have hv (j : ℤ) : Tendsto (fun n => v n j) atTop (𝓝 (f (x + j*d))) := by
    apply h.along (fun n => u n + q n*j) _ hf.continuousAt
    apply (hx.add (hq.const_mul (j:ℝ))).congr'
    filter_upwards with n
    push_cast
    ring
  have ht := hq.eventually (Ioi_mem_nhds (half_lt_self hd))
  let B := (1 + 2*(1+(|x|+1)^2)/(d/2)^2)*b*(1+24/a^4)
  have hm : ∀ᶠ n in atTop, ∀ j : ℤ, ‖v n j‖ ≤ B / (1 + (j:ℝ)^2) := by
    filter_upwards [hu,hT,ht,hx.abs.eventually (Iio_mem_nhds (lt_add_one |x|))]
      with n hn hp hq' hx' j
    rw [Real.norm_of_nonneg (by exact mul_nonneg hp.le measureReal_nonneg : 0 ≤ v n j)]
    apply (hn _).trans
    apply weight_bound ha hb (half_pos hd) (le_of_lt hq') (le_of_lt hx')
    push_cast
    ring
  have hs := summable_weight B
  refine ⟨Summable.of_norm_bounded_eventually hs (Eventually.of_forall fun j =>
    le_of_tendsto (hv j).norm (hm.mono fun n hn => hn j)), ?_⟩
  refine (hq.mul (tendsto_tsum_of_dominated_convergence hs hv hm)).congr' ?_
  filter_upwards [ht,hT] with n hn hp
  have hn' : q n ≠ 0 := by
    intro he
    have : 0 < (q n:ℝ)/T n := lt_trans (half_pos hd) hn
    simp [he] at this
  rw [progression _ _ _ hn']
  unfold v
  rw [tsum_mul_left, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

end
end LatticeLimit
