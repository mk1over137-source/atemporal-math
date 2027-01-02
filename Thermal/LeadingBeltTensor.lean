/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltProduct

@[expose] public section

/-!
# Product integration with a distinguished coordinate

Every unmarked label receives the same additive envelope. The resulting
mass is an exact power of one plus its integral.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x γ δ : ℝ}
  {M e : Circle → ℝ}

/-- Independent product with factor M at label l and increment e elsewhere. -/
def tensor (i l : Fin (m + 1)) (x : ℝ) (M e : Circle → ℝ) (y : Fin (m + 1) → Circle) :=
  ∏ j, if j = l then base i j x (y j) * M (y j) else base i j x (y j) + e (y j)

theorem tensor_split (i l : Fin (m + 1)) (hx : 0 ≤ x) (M e : Circle → ℝ)
    (y : Fin (m + 1) → Circle) :
    tensor i l x M e y = (∏ j, base i j x (y j)) * M (y l) * expansion i l x e y := by
  have h (j) (hj : j ∈ Finset.univ.erase l) :
      (if j = l then base i j x (y j) * M (y j) else base i j x (y j) + e (y j)) =
        base i j x (y j) * (1 + e (y j) / base i j x (y j)) := by
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), mul_add, mul_one,
      mul_div_cancel₀ _ (base_pos i j hx _).ne']
  unfold tensor expansion
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase _ (fun j => base i j x (y j)) (Finset.mem_univ l),
    Finset.prod_congr rfl h, Finset.prod_mul_distrib, ite_eq_left rfl]
  ring

theorem tensor_base (i l : Fin (m + 1)) (hx : 0 ≤ x) (M : Circle → ℝ)
    (y : Fin (m + 1) → Circle) :
    tensor i l x M 0 y = (∏ j, base i j x (y j)) * M (y l) := by
  rw [tensor_split i l hx]
  simp [expansion]

theorem tensor_int (i l : Fin (m + 1)) (hx : 0 ≤ x)
    (hM : Integrable (fun z => base i l x z * M z) ν) (he : Integrable e ν) :
    Integrable (tensor i l x M e) (configBase ν (m + 1)) := by
  refine Integrable.fintype_prod (f := fun j z =>
    if j = l then base i j x z * M z else base i j x z + e z) ?_
  intro j
  by_cases h : j = l
  · subst j
    simpa using hM
  simp only [ite_eq_right h]
  exact (base_int ν i j hx).add he

theorem tensor_mass (hν : ν.real univ = 2 * π) (i l : Fin (m + 1))
    (hx : 0 ≤ x) (M : Circle → ℝ) (he : Integrable e ν) :
    (∫ y, tensor i l x M e y ∂configBase ν (m + 1)) =
      (∫ z, base i l x z * M z ∂ν) * (1 + ∫ z, e z ∂ν) ^ m := by
  unfold configBase tensor
  rw [integral_fintype_prod_eq_prod (fun j z => if j = l then
      base i j x z * M z else base i j x z + e z), Fin.prod_univ_succAbove _ l]
  simp only [ite_true, ite_eq_right (Fin.succAbove_ne _ _)]
  have ht (j) : (∫ z, base i j x z + e z ∂ν) = 1 + ∫ z, e z ∂ν := by
    rw [integral_add (base_int ν i j hx) he, base_mass hν i j hx]
  simp only [ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tensor_bound (hν : ν.real univ = 2 * π) (i l : Fin (m + 1))
    (hx : 0 ≤ x) (hM : Integrable (fun z => base i l x z * M z) ν) (he : Integrable e ν)
    {P Q : (Fin (m + 1) → Circle) → ℝ}
    (hP : Integrable P (configBase ν (m + 1))) (hQ : Integrable Q (configBase ν (m + 1)))
    (K L ε : ℝ)
    (hp : ∀ᵐ y ∂configBase ν (m + 1),
      |P y - Q y| ≤ K * (ε * tensor i l x M 0 y +
        L * (tensor i l x M e y - tensor i l x M 0 y))) :
    |(∫ y, P y ∂configBase ν (m + 1)) - (∫ y, Q y ∂configBase ν (m + 1))| ≤
      K * (ε + L * ((1 + ∫ z, e z ∂ν) ^ m - 1)) * (∫ z, base i l x z * M z ∂ν) := by
  have h₀ : Integrable (0 : Circle → ℝ) ν := integrable_zero _ _ _
  have hi := tensor_int i l hx hM h₀
  have hj := tensor_int i l hx hM he
  have hd : Integrable (fun y => tensor i l x M e y - tensor i l x M 0 y)
      (configBase ν (m + 1)) := hj.sub hi
  have hg : Integrable (fun y => K * (ε * tensor i l x M 0 y +
      L * (tensor i l x M e y - tensor i l x M 0 y))) (configBase ν (m + 1)) :=
    ((hi.const_mul ε).add (hd.const_mul L)).const_mul K
  rw [← integral_sub hP hQ]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hP.sub hQ).abs hg hp).trans_eq ?_)
  rw [integral_const_mul, integral_add (hi.const_mul _) (hd.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hj hi, tensor_mass hν i l hx M he,
    tensor_mass hν i l hx M h₀]
  simp only [Pi.zero_apply, integral_zero, add_zero, one_pow, mul_one]
  ring

end Thermal.Stability.Rate.Leading.Belt
