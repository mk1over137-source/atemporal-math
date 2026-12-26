/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeLaplace

/-! # An explicit nonzero perturbation with vanishing polynomial moments -/

namespace LatticeLimit
open MeasureTheory Set
noncomputable section

/-- Even signed function used to perturb the limiting density. -/
def wave (a x : ℝ) := Real.exp (-a*Real.sqrt |x|) * Real.cos (a*Real.sqrt |x|)

theorem wave_bound (a x : ℝ) : |wave a x| ≤ Real.exp (-a*Real.sqrt |x|) := by
  rw [wave,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem wave_integrable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ => x^k * wave a x) := by
  have hi := integrable_envelope (by norm_num : (0:ℝ) < 1/2) ha 1 k
  apply hi.mono' (by unfold wave; fun_prop)
  filter_upwards with x
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (wave_bound _ _) (by positivity)

private def rate (a : ℝ) : ℂ := ⟨-a,a⟩

private theorem rate_even (a : ℝ) (j : ℕ) :
    ((-rate a)^(4*j+2)).re = 0 := by
  have h : (-rate a)^4 = ((-4*a^4 : ℝ) : ℂ) := by
    rw [show 4 = (2:ℕ)+2 by decide,pow_add]
    apply Complex.ext <;> simp only [pow_two, rate, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im] <;> ring
  rw [pow_add, pow_mul, h, ← Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.ofReal_im]
  simp [pow_two,rate]

private theorem half_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x in Ioi (0:ℝ), x^k * wave a x) =
      2 * (∫ x in Ioi 0, laplaceTerm (rate a) (2*k+1) x).re := by
  have hi : (rate a).re < 0 := neg_neg_of_pos ha
  have he := integral_re (integrable_laplace hi (2*k+1))
  change (∫ x in Ioi 0, (laplaceTerm (rate a) (2*k+1) x).re) =
    (∫ x in Ioi 0, laplaceTerm (rate a) (2*k+1) x).re at he
  rw [← he, ← integral_const_mul, ← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have hx' : 0 < x := hx
  simp only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul,
    wave, abs_of_nonneg (sq_nonneg x), Real.sqrt_sq hx'.le, laplaceTerm,
    ← Complex.ofReal_pow, Complex.exp_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, rate]
  ring_nf

private theorem reflect (a : ℝ) (k : ℕ) :
    (∫ x in Iio (0:ℝ), x^k * wave a x) = (-1:ℝ)^k * ∫ x in Ioi 0, x^k * wave a x := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding, ← integral_const_mul]
  have he : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by ext; simp
  rw [he]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x _
  change (-x)^k * wave a (-x) = _
  rw [neg_pow]
  simp only [wave, abs_neg, mul_assoc]

/-- Every moment vanishes. The sign kills odd powers, while the phase kills even powers. -/
theorem wave_zero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x : ℝ, x^k * wave a x) = 0 := by
  rw [← integral_add_compl (measurableSet_Ioi (a := 0)) (wave_integrable ha k),
    compl_Ioi, integral_Iic_eq_integral_Iio, reflect]
  rcases Nat.even_or_odd k with h|h
  · obtain ⟨j,rfl⟩ := h
    have hz : (rate a).re < 0 := neg_neg_of_pos ha
    rw [half_moment ha, laplace_integral hz, Complex.div_re,
      show 2*(j+j)+1+1 = 4*j+2 by omega, rate_even]
    simp
  · rw [h.neg_one_pow]
    ring

end
end LatticeLimit
