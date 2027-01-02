/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.WeightSwap
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Rotation, polynomial differentiation and the integral of an angular derivative
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

/-- Evaluation at a torus point. -/
def val (p : MvPolynomial (Fin n) ℂ) (x : Fin n → Circle) :=
  eval (fun i => (x i : ℂ)) p

theorem val_cont (p : MvPolynomial (Fin n) ℂ) : Continuous (val p) := by
  unfold val
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, eval_X]
    exact hp.mul (continuous_subtypeVal.comp (continuous_apply i))

theorem rot_zero (i : Fin n) (x : Fin n → Circle) : rot i 0 x = x := by
  simp [rot]

theorem rot_add (i : Fin n) (s t : ℝ) (x : Fin n → Circle) :
    rot i (s + t) x = rot i s (rot i t x) := by
  simp only [rot, Circle.exp_add, Pi.mulSingle_mul, mul_assoc]

private theorem rot_coord (i j : Fin n) (x : Fin n → Circle) :
    HasDerivAt (fun t => (rot i t x j : ℂ))
      (I * (x i : ℂ) * eval (fun k => (x k : ℂ)) (pderiv i (X j))) 0 := by
  by_cases h : j = i
  · subst j
    have hd : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) I 0 := by
      refine (show HasDerivAt (fun t : ℂ => Complex.exp (t * I)) I (0 : ℝ) from ?_).comp_ofReal
      simpa using ((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I).cexp
    simpa [rot] using hd.mul_const (x i : ℂ)
  · simpa [rot, h, pderiv_X, Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h] using
      (hasDerivAt_const (0 : ℝ) (x j : ℂ))

theorem val_deriv (p : MvPolynomial (Fin n) ℂ) (i : Fin n) (x : Fin n → Circle) :
    HasDerivAt (fun t => val p (rot i t x)) (I * val (X i * pderiv i p) x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [val] using (hasDerivAt_const (0 : ℝ) c)
  | add p q hp hq =>
    simpa [val, mul_add, Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    have h := hp.mul (rot_coord i j x)
    simp only [Pi.mul_def, rot_zero, val, map_mul, eval_X, Derivation.leibniz,
      smul_eq_mul, map_add] at h ⊢
    convert h using 1
    ring

theorem int_cont {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    {f : (Fin n → Circle) → ℂ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private theorem rot_deriv_all {f g : (Fin n → Circle) → ℂ} {i : Fin n}
    (h : ∀ x, HasDerivAt (fun s => f (rot i s x)) (g x) 0)
    (x : Fin n → Circle) (t : ℝ) :
    HasDerivAt (fun s => f (rot i s x)) (g (rot i t x)) t := by
  have ht := h (rot i t x)
  rw [← sub_self t] at ht
  simpa only [← rot_add, sub_add_cancel] using ht.comp_sub_const t t

/-- Differentiate invariance at zero. Compactness bounds the whole derivative orbit. -/
theorem integral_rot_deriv (ν : Measure Circle) [ν.IsHaarMeasure]
    (i : Fin n) {f g : (Fin n → Circle) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, HasDerivAt (fun s => f (rot i s x)) (g x) 0) :
    (∫ x, g x ∂Measure.pi (fun _ => ν)) = 0 := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hc (s : ℝ) : Continuous (rot i s) := continuous_const.mul continuous_id
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => f (rot i s x)) (F' := fun s x => g (rot i s x))
    (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hf.comp (hc s)).aestronglyMeasurable)
    (int_cont (hf.comp (hc 0))) (hg.comp (hc 0)).aestronglyMeasurable
    (ae_of_all μ fun x t _ => hC (rot i t x) (Set.mem_univ _))
    (integrable_const C) (ae_of_all μ fun x t _ => rot_deriv_all h x t)).2
  have hi (s : ℝ) : (∫ x, f (rot i s x) ∂μ) = ∫ x, f x ∂μ :=
    integral_mul_left_eq_self _ _
  simp_rw [hi, rot_zero] at H
  exact H.unique (hasDerivAt_const _ _)

end Thermal.Angle
