/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import TrigapFactor
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.Mul

/-! # Finite expectations for iterated Cauchy–Schwarz

Each slot has its own finite sample space and arbitrary probability weights.
The characteristic functions below use the same unit-period phase as
the trilinear gap lemma. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

/-- Finite probability weights. -/
abbrev Law (X : Type*) := StdSimplex ℝ X

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Product law of two independent draws. -/
def joint (P : Law A) (Q : Law B) : Law (A × B) where
  weights := Finsupp.equivFunOnFinite.symm fun x => P.weights x.1 * Q.weights x.2
  nonneg x := mul_nonneg (P.weights_nonneg _) (Q.weights_nonneg _)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
    change ∑ a, ∑ b, P.weights a * Q.weights b = 1
    simp only [←mul_sum,StdSimplex.total_of_fintype,mul_one]

/-- Uniform law on a nonempty finite set. -/
def uniform (X : Type*) [Fintype X] [Nonempty X] : Law X where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card X : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast (Fintype.card_ne_zero (α := X))

theorem joint_uniform [Nonempty A] [Nonempty B] :
    joint (uniform A) (uniform B) = uniform (A × B) := by
  ext x
  change (Fintype.card A : ℝ)⁻¹ * (Fintype.card B : ℝ)⁻¹ = (Fintype.card (A × B) : ℝ)⁻¹
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv]

section Mean

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The full finite average under the specified law. -/
def mean (P : Law A) (f : A → E) : E := ∑ a, P.weights a • f a

theorem mean_joint (P : Law A) (Q : Law B) (f : A × B → E) :
    mean (joint P Q) f = mean P fun a => mean Q fun b => f (a,b) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  change ∑ a, ∑ b, (P.weights a * Q.weights b) • f (a,b) = _
  simp only [mul_smul,smul_sum]

theorem mean_comm (P : Law A) (Q : Law B) (f : A → B → E) :
    (mean P fun a => mean Q (f a)) = mean Q fun b => mean P fun a => f a b := by
  simp only [mean,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

end Mean

theorem uniform_mean [Nonempty A] (f : A → ℂ) :
    mean (uniform A) f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  change ∑ a, (Fintype.card A : ℝ)⁻¹ • f a = _
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum]

theorem mean_mono (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean P f ≤ mean P g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.weights_nonneg _)

theorem jensen (P : Law A) (f : A → ℂ) (n : ℕ) :
    ‖mean P f‖ ^ n ≤ mean P (fun a => ‖f a‖ ^ n) := by
  have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℂ))).pow
    (fun _ _ => norm_nonneg _) n
  exact h.map_sum_le (p := f) (fun i _ => P.weights_nonneg i) P.total_of_fintype
    (fun _ _ => Set.mem_univ _)

end
end ShuffleCS
