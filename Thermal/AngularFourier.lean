/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.OuterDefs
public import Thermal.PoissonFields
public import Thermal.DysonEndpoint

@[expose] public section

/-!
# Positive Fourier coefficients of an outer modulus
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Thermal.Poisson

private theorem integrate_series {ι : Type*} [Countable ι] (ν : Measure Circle) [IsFiniteMeasure ν]
    {F : ι → Circle → ℂ} {g : Circle → ℂ} {a : ι → ℝ}
    (h : ∀ z, HasSum (fun k => F k z) (g z)) (hc : ∀ k, Continuous (F k))
    (ha : Summable a) (hb : ∀ k z, ‖F k z‖ ≤ a k) :
    HasSum (fun k => ∫ z, F k z ∂ν) (∫ z, g z ∂ν) := by
  have hi (k : ι) : Integrable (F k) ν :=
    (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun k => ∫ z, ‖F k z‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (ha.mul_left (ν.real Set.univ))
    simpa using integral_mono (hi k).norm (integrable_const (a k)) (hb k)
  simpa only [fun z => (h z).tsum_eq] using hasSum_integral_of_summable_integral_norm hi hs

variable (ν : Measure Circle) [ν.IsHaarMeasure]

private theorem coeff_sum {f : Circle → ℂ} (a : Series f) (l : ℕ) :
    HasSum (fun j : ℕ => conj (a.coeff j) * a.coeff (j+l))
      ((∫ z, conj ((z : ℂ)^l) * (conj (f z) * f z) ∂ν) / ν.real Set.univ) := by
  let F (t : ℕ × ℕ) (z : Circle) :=
    conj ((z : ℂ)^l) * (conj (a.coeff t.1 * (z : ℂ)^t.1) * (a.coeff t.2 * (z : ℂ)^t.2))
  have hs := a.finite.mul_of_nonneg a.finite (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hb (t : ℕ × ℕ) (z : Circle) : ‖F t z‖ ≤ ‖a.coeff t.1‖ * ‖a.coeff t.2‖ := by
    simp [F, norm_pow, Circle.norm_coe]
  have hz (z : Circle) : HasSum (fun t => F t z) (conj ((z : ℂ)^l) * (conj (f z) * f z)) := by
    have h := a.eval z
    have ht : HasSum (fun j : ℕ => conj (a.coeff j * (z : ℂ)^j)) (conj (f z)) :=
      Complex.conjCLE.toContinuousLinearMap.hasSum h
    have hh : Summable (fun t : ℕ × ℕ =>
        conj (a.coeff t.1 * (z : ℂ)^t.1) * (a.coeff t.2 * (z : ℂ)^t.2)) :=
      Summable.of_norm_bounded hs fun t => by simp [norm_pow, Circle.norm_coe]
    exact (ht.mul h hh).mul_left _
  have h := integrate_series ν hz (fun k => by unfold F; fun_prop) hs hb
  have hm : (ν.real Set.univ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  apply (h.div_const (ν.real Set.univ : ℂ)).prod_fiberwise
  intro j
  refine (hasSum_ite_eq (j+l) (conj (a.coeff j) * a.coeff (j+l))).congr_fun fun k => ?_
  have he (z : Circle) : F (j,k) z = (conj (a.coeff j) * a.coeff k) *
      (conj ((z : ℂ)^(j+l)) * (z : ℂ)^k) := by
    simp only [F, pow_add, map_mul]
    ring
  simp_rw [he, integral_const_mul, Dyson.mixed_moment]
  by_cases hk : k = j+l
  · simp [hk, hm]
  · simp [hk, Ne.symm hk]

private def harm (w : ℂ) (j : ℕ) (z : Circle) :=
  w * (z : ℂ)^(j+1) + conj (w * (z : ℂ)^(j+1))

private theorem harm_moment (w : ℂ) (j k : ℕ) :
    (∫ z, conj ((z : ℂ)^(k+1)) * harm w j z ∂ν) =
      if j = k then w * ν.real Set.univ else 0 := by
  have he (z : Circle) : conj ((z : ℂ)^(k+1)) * harm w j z =
      w * (conj ((z : ℂ)^(k+1)) * (z : ℂ)^(j+1)) +
      conj w * (conj ((z : ℂ)^(k+1+(j+1))) * (z : ℂ)^0) := by
    simp only [harm, pow_add, pow_zero, map_mul]
    ring
  simp_rw [he]
  rw [integral_add, integral_const_mul, integral_const_mul, Dyson.mixed_moment,
    Dyson.mixed_moment]
  · simp [eq_comm]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

private theorem harm_sum (w : ℕ → ℂ) (hw : Summable fun k => ‖w k‖) (z : Circle) :
    HasSum (fun k => harm (w k) k z)
      ((2 * ∑' k : ℕ, (w k * (z : ℂ)^(k+1)).re : ℝ) : ℂ) := by
  have h : Summable fun k => (w k * (z : ℂ)^(k+1)).re := by
    refine Summable.of_norm_bounded hw fun k => ?_
    simpa [norm_pow, Circle.norm_coe] using Complex.abs_re_le_norm (w k * (z : ℂ)^(k+1))
  exact (Complex.hasSum_ofReal.mpr (h.hasSum.mul_left 2)).congr_fun
    fun k => Complex.add_conj _

private theorem full_harm (w : ℕ → ℂ) (hw : Summable fun k => ‖w k‖) (k : ℕ) :
    (∫ z, conj ((z : ℂ)^(k+1)) *
      ((2 * ∑' j : ℕ, (w j * (z : ℂ)^(j+1)).re : ℝ) : ℂ) ∂ν) = w k * ν.real Set.univ := by
  let F := fun j (z : Circle) => conj ((z : ℂ)^(k+1)) * harm (w j) j z
  have hb (j : ℕ) (z : Circle) : ‖F j z‖ ≤ ‖w j‖ + ‖w j‖ := by
    simp only [F, harm, norm_mul, Complex.norm_conj, norm_pow, Circle.norm_coe,
      one_pow, one_mul]
    simpa [norm_pow, Circle.norm_coe] using norm_add_le
      (w j * (z : ℂ)^(j+1)) (conj (w j * (z : ℂ)^(j+1)))
  have h := integrate_series ν (F := F) (fun z => (harm_sum w hw z).mul_left _)
    (fun j => by unfold F harm; fun_prop) (hw.add hw) hb
  refine h.unique ((hasSum_ite_eq k _).congr_fun fun j => ?_)
  simp only [F, harm_moment]
  split <;> simp_all only

variable {t : ℕ → ℂ} {s : ℝ}

private theorem poisson_moment (hn : 0 < n) (hs : 0 < s)
    (hw : Summable fun k => ‖radialMode t s k‖) (k : ℕ) :
    (∫ z, conj ((z : ℂ)^(k+1)) * (p n t s z : ℂ) ∂ν) / ν.real Set.univ =
      radialMode t s k / n := by
  let W := fun z : Circle => ((2 * ∑' j : ℕ,
    (radialMode t s j * (z : ℂ)^(j+1)).re : ℝ) : ℂ)
  have hp (z : Circle) : conj ((z : ℂ)^(k+1)) * (p n t s z : ℂ) =
      conj ((z : ℂ)^(k+1)) * (z : ℂ)^0 + conj ((z : ℂ)^(k+1)) * W z / n := by
    simp only [p, ite_eq_left hs, W, pow_zero, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hw' : Integrable (fun z : Circle => conj ((z : ℂ)^(k+1)) * W z) ν := by
    have hW : Continuous W := by
      have hle (j : ℕ) (z : Circle) : ‖(radialMode t s j * (z : ℂ)^(j+1)).re‖ ≤
          ‖radialMode t s j‖ := by
        simpa [norm_pow, Circle.norm_coe] using
          Complex.abs_re_le_norm (radialMode t s j * (z : ℂ)^(j+1))
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_tsum (fun _ => by fun_prop) hw hle))
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [hp]
  rw [integral_add _ (hw'.div_const _), Dyson.mixed_moment, integral_div, full_harm ν _ hw]
  · have hm : (ν.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
    simp
    field_simp
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

/-- The positive-frequency autocorrelation of the outer factor. -/
theorem factor_coeff (hn : 0 < n) (hs : 0 < s)
    (hw : Summable fun k => ‖radialMode t s k‖) (B : Factor (p n t s)) (k : ℕ) :
    HasSum (fun j : ℕ => conj (B.b.coeff j) * B.b.coeff (j+(k+1)))
      (radialMode t s k / n) := by
  have h := coeff_sum Measure.haar B.b (k+1)
  have he (z : Circle) : conj (Complex.exp (B.g z)) * Complex.exp (B.g z) =
      (p n t s z : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.modulus]
  simp_rw [he, poisson_moment Measure.haar hn hs hw] at h
  exact h

end Thermal.Angle
