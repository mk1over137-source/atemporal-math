/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import BlockTaylor

/-! # One symmetric replacement and telescoping the fourth powers -/

open MeasureTheory Complex Filter
namespace DensityEstimate
noncomputable section

/-- Average over both signs of the linear perturbation. -/
def paired (t r z a d : ℝ) : ℂ :=
  exp (↑(t*z) * I) * (↑(Real.cos (t*r*a)) * exp (↑(t*r^2*d) * I))

/-- The three terms whose integrals need to agree across the replacement. -/
def leading (t r z a d : ℝ) : ℂ :=
  exp (↑(t*z) * I) * (1 - (↑(t*r*a) : ℂ)^2/2 + ↑(t*r^2*d)*I)

theorem paired_eq (t r z a d : ℝ) :
    paired t r z a d =
      (exp (↑(t*(z + r*a + r^2*d))*I) + exp (↑(t*(z - r*a + r^2*d))*I))/2 := by
  unfold paired
  rw [Complex.ofReal_cos,Complex.cos]
  push_cast
  have he : ∀ u v w : ℂ,
      exp u * ((exp v + exp (-v)) / 2 * exp w) =
      (exp (u + v + w) + exp (u - v + w))/2 := by
    intro u v w
    simp only [sub_eq_add_neg,exp_add]
    ring
  rw [neg_mul, he]
  ring_nf

theorem paired_error (t r z a d : ℝ) :
    ‖paired t r z a d - leading t r z a d‖ ≤
      r^4 * (t^4 * a^4 + t^2 * d^2) := by
  unfold paired leading
  rw [← mul_sub,norm_mul,norm_exp_ofReal_mul_I,one_mul]
  exact (block_error _ _).trans_eq (by ring)

/-- A representation at one frequency. The odd part of the mixed term
has been removed using sign symmetry. The expected value of the retained
polynomial is shared between the two laws that will be compared. -/
def Block (K t r : ℝ) (z e : ℂ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z A D : Ω → ℝ),
    IsProbabilityMeasure μ ∧
    Integrable (fun w => paired t r (Z w) (A w) (D w)) μ ∧
    Integrable (fun w => leading t r (Z w) (A w) (D w)) μ ∧
    Integrable (fun w => A w ^ 4) μ ∧ Integrable (fun w => D w ^ 2) μ ∧
    (∫ w, A w ^ 4 ∂μ) ≤ K ∧ (∫ w, D w ^ 2 ∂μ) ≤ K ∧
    z = (∫ w, paired t r (Z w) (A w) (D w) ∂μ) ∧
    e = ∫ w, leading t r (Z w) (A w) (D w) ∂μ

theorem block_bound {K t r : ℝ} {z e : ℂ} (h : Block K t r z e) :
    ‖z - e‖ ≤ r^4 * ((t^4 + t^2) * K) := by
  obtain ⟨Ω,m,μ,Z,A,D,_,hp,hl,ha,hd,hA,hD,rfl,rfl⟩ := h
  rw [← integral_sub hp hl]
  have hi := ((ha.const_mul (t^4)).add (hd.const_mul (t^2))).const_mul (r^4)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun w =>
    paired_error t r (Z w) (A w) (D w))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (ha.const_mul _) (hd.const_mul _),
    integral_const_mul,integral_const_mul,add_mul]
  gcongr

/-- Replace a finite list of blocks. Both sides of each step share
the expected Taylor polynomial, and each has the two moment bounds. -/
theorem replace_finite {K t U : ℝ} (hK : 0 ≤ K) {m : ℕ} (z : ℕ → ℂ) (r : ℕ → ℝ)
    (hu : ∑ i ∈ Finset.range m, r i ^ 4 ≤ U)
    (h : ∀ i < m, ∃ e, Block K t (r i) (z i) e ∧ Block K t (r i) (z (i+1)) e) :
    ‖z m - z 0‖ ≤ U * (2 * (t^4+t^2) * K) := by
  have hi (i : ℕ) (hm : i ∈ Finset.range m) :
      ‖z (i+1) - z i‖ ≤ r i ^ 4 * (2 * (t^4+t^2) * K) := by
    obtain ⟨e,h₁,h₂⟩ := h i (Finset.mem_range.mp hm)
    refine (norm_sub_le_norm_sub_add_norm_sub _ e _).trans ?_
    rw [norm_sub_rev e]
    exact (add_le_add (block_bound h₂) (block_bound h₁)).trans_eq (by ring)
  rw [← Finset.sum_range_sub z]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hi)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- Approximation at a single frequency by a sequence of finite replacements.
The initial and final characteristic functions can converge along a diagonal. -/
def Replacement (K t U : ℝ) (x y : ℂ) : Prop :=
  ∃ (m : ℕ → ℕ) (z : ℕ → ℕ → ℂ) (r : ℕ → ℕ → ℝ),
    Tendsto (fun n => z n 0) atTop (nhds x) ∧
    Tendsto (fun n => z n (m n)) atTop (nhds y) ∧
    ∀ n, (∑ i ∈ Finset.range (m n), (r n i)^4) ≤ U ∧
      ∀ i < m n, ∃ e, Block K t (r n i) (z n i) e ∧ Block K t (r n i) (z n (i+1)) e

theorem replacement_bound {K t U : ℝ} {x y : ℂ} (hK : 0 ≤ K)
    (h : Replacement K t U x y) : ‖y - x‖ ≤ U * (2 * (t^4+t^2) * K) := by
  obtain ⟨m,z,r,hx,hy,hr⟩ := h
  exact le_of_tendsto (hy.sub hx).norm (Eventually.of_forall fun n =>
    replace_finite hK (z n) (r n) (hr n).1 (hr n).2)

end
end DensityEstimate
