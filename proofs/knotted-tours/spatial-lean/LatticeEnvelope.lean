/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMoments

/-! # Passing scaled local bounds to a limiting density -/

namespace LatticeLimit
open Filter MeasureTheory Topology
open scoped Real

noncomputable section

variable {T : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℤ} {ν : ProbabilityMeasure ℝ}

/-- Uniform local approximation with all lattice points on the same scale. -/
def LocalApprox (T : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure ℤ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ, |T n * atom (μ n) k - f (k / T n)| < ε

theorem local_approx (hT : Tendsto T atTop atTop)
    (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, Decay (μ n) (T n) a c C) : LocalApprox T μ (density ν) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := weak_lattice_density hT μ ν hw ha hc hd
  intro ε hε
  filter_upwards [h 0 ε hε] with n hn k
  simpa [iteratedDeriv_zero,mass, atom, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Real.norm_eq_abs] using hn k

/-- Round down to a lattice point at a diverging real scale. -/
theorem grid_limit (hT : Tendsto T atTop atTop) (x : ℝ) :
    Tendsto (fun n => (⌊x*T n⌋ : ℝ) / T n) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x - 1/T n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith [Int.lt_floor_add_one (x*T n)]
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

variable {f : ℝ → ℝ}

theorem LocalApprox.along (h : LocalApprox T μ f) (k : ℕ → ℤ) {x : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ) / T n) atTop (𝓝 x)) (hf : ContinuousAt f x) :
    Tendsto (fun n => T n * atom (μ n) (k n)) atTop (𝓝 (f x)) := by
  have he : Tendsto (fun n => T n * atom (μ n) (k n) - f (k n/T n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h ε hε] with n hn
    simpa only [Real.dist_eq,sub_zero] using hn (k n)
  simpa [Function.comp_def] using he.add (hf.tendsto.comp hk)

/-- The lower bound only needs to hold in a growing central window.
The variable R is measured in rescaled coordinates. -/
def Window (T R : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure ℤ) (c C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ k : ℤ, |(k:ℝ)/T n| ≤ R n →
    c * Real.exp (-C * Real.sqrt |k/T n|) ≤ T n * atom (μ n) k ∧
    T n * atom (μ n) k ≤ C * Real.exp (-c * Real.sqrt |k/T n|)

theorem LocalApprox.envelope (h : LocalApprox T μ f) (hf : Continuous f)
    (hT : Tendsto T atTop atTop) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {c C : ℝ} (hh : Window T R μ c C) (x : ℝ) :
    c * Real.exp (-C * Real.sqrt |x|) ≤ f x ∧ f x ≤ C * Real.exp (-c * Real.sqrt |x|) := by
  have h₀ := grid_limit hT x
  have h₁ := h.along (fun n => ⌊x*T n⌋) h₀ hf.continuousAt
  have w := (h₀.abs.eventually (gt_mem_nhds (show |x| < |x|+1 by linarith))).and
    (hR.eventually (eventually_ge_atTop (|x|+1)))
  have cont (b d : ℝ) : Continuous (fun t : ℝ => b * Real.exp (-d * Real.sqrt |t|)) := by
    fun_prop
  constructor
  · refine le_of_tendsto_of_tendsto (((cont c C).tendsto x).comp h₀) h₁ ?_
    filter_upwards [hh,w] with n hn hw
    exact (hn _ (hw.1.le.trans hw.2)).1
  · refine le_of_tendsto_of_tendsto h₁ (((cont C c).tendsto x).comp h₀) ?_
    filter_upwards [hh,w] with n hn hw
    exact (hn _ (hw.1.le.trans hw.2)).2

end
end LatticeLimit
