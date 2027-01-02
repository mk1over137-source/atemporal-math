/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillSingle

@[expose] public section

/-!
# Integrating a single marked coordinate under the independent law
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [SigmaFinite ν] {n : ℕ} {p f v : Circle → ℝ}

/-- Independent product density. -/
def prodLaw (p : Circle → ℝ) (y : Fin n → Circle) := ∏ j, p (y j)

/-- A test with f at the selected coordinate and v at all other coordinates. -/
def test (p f v : Circle → ℝ) (i : Fin n) (y : Fin n → Circle) :=
  prodLaw p y * ∏ j, if j = i then f (y j) else v (y j)

theorem test_one (p f : Circle → ℝ) (i : Fin n) (y : Fin n → Circle) :
    test p f (fun _ => 1) i y = prodLaw p y * f (y i) := by
  rw [test, Finset.prod_ite_eq' _ i (fun j => f (y j)), ite_eq_left (Finset.mem_univ i)]

private theorem test_eq (p f v : Circle → ℝ) (i : Fin n) :
    test p f v i = fun y => ∏ j, p (y j) * (if j = i then f (y j) else v (y j)) := by
  funext y
  rw [test, prodLaw, Finset.prod_mul_distrib]

theorem test_integrable (hf : Integrable (fun z => p z * f z) ν)
    (hv : Integrable (fun z => p z * v z) ν) (i : Fin n) :
    Integrable (test p f v i) (configBase ν n) := by
  rw [test_eq]
  refine Integrable.fintype_prod (f := fun j z =>
    p z * (if j = i then f z else v z)) ?_
  intro j
  by_cases h : j = i
  · simpa only [ite_eq_left h] using hf
  simpa only [ite_eq_right h] using hv

theorem test_integral (ν : Measure Circle) [SigmaFinite ν] (p f v : Circle → ℝ) (i : Fin n) :
    (∫ y, test p f v i y ∂configBase ν n) =
      (∫ z, p z * f z ∂ν) * (∫ z, p z * v z ∂ν) ^ (n - 1) := by
  rw [test_eq, configBase, integral_fintype_prod_eq_prod (fun j z =>
    p z * (if j = i then f z else v z)), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have ht (j) (hj : j ∈ Finset.univ.erase i) :
      (∫ z, p z * (if j = i then f z else v z) ∂ν) = ∫ z, p z * v z ∂ν := by
    simp only [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  simp

end Thermal.Stability.Rate.Leading.Fill
