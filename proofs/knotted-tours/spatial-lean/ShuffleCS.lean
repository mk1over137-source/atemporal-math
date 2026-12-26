/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSStep

/-! # Cauchy–Schwarz differencing for heterogeneous finite vectors

The variables are independent, with an arbitrary probability law on
each finite space. The output uses independent pairs in those same spaces.
A common seed for conditioning data can be averaged out afterward. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

/-- Joint law of independent vectors with arbitrary finite laws. -/
def independent {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, Law (X i)) : Law (∀ i, X i) where
  weights := Finsupp.equivFunOnFinite.symm fun x => ∏ i, (P i).weights (x i)
  nonneg x := prod_nonneg fun i _ => (P i).weights_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ x : ∀ i, X i, ∏ i, (P i).weights (x i) = 1
    rw [←Fintype.prod_sum]
    simp

/-- Alternating mixed difference. Each step subtracts the second copy
from the first before moving to the next slot. -/
def cube : {n : ℕ} → {X : Fin n → Type*} →
    ((∀ i, X i) → ℝ) → (∀ i, X i × X i) → ℝ
  | 0, _, f, _ => f (fun i => Fin.elim0 i)
  | _+1, _, f, p =>
    cube (fun y => f (Fin.cons (p 0).1 y) - f (Fin.cons (p 0).2 y)) (Fin.tail p)

private theorem mean_cons {n : ℕ} {X : Fin (n+1) → Type*} [∀ i, Fintype (X i)]
    (P : ∀ i, Law (X i)) (f : (∀ i, X i) → ℂ) :
    mean (independent P) f =
      mean (joint (P 0) (independent (fun i : Fin n => P i.succ))) (fun x => f (Fin.cons x.1 x.2)) := by
  symm
  refine Fintype.sum_equiv (Fin.consEquiv X) _ _ fun x => ?_
  change ((P 0).weights x.1 * ∏ i, (P i.succ).weights (x.2 i)) • f (Fin.cons x.1 x.2) =
    (∏ i, (P i).weights (Fin.cons x.1 x.2 i)) • f (Fin.cons x.1 x.2)
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem mean_one {X : Fin 1 → Type*} [∀ i, Fintype (X i)]
    (P : ∀ i, Law (X i)) (f : (∀ i, X i) → ℂ) :
    mean (independent P) f =
      mean (P 0) (fun a => f (Fin.cons a (fun i => Fin.elim0 i))) := by
  rw [mean_cons,mean_joint]
  have h : (default : ∀ i : Fin 0, X i.succ) = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
  simp only [mean,Fintype.sum_unique,StdSimplex.weights_apply_eq_one,one_smul,h]

/-- The finite version of equation `cs`. Each group may have a different
sample space and distribution. The bound implies the reality and
nonnegativity of the expectation on the right. -/
theorem difference {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] (hn : 0 < n)
    (P : ∀ i, Law (X i)) :
    DifferenceBound n (independent P) (independent fun i => joint (P i) (P i)) cube := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro f t
    rw [mean_one,mean_one]
    simp only [cube,Fin.cons_zero]
    exact single (P 0) (fun a => f (Fin.cons a (fun i => Fin.elim0 i))) t
  | succ n _ ih =>
    intro f t
    rw [mean_cons,mean_cons]
    simp only [cube,Fin.cons_zero,Fin.tail_cons]
    exact (ih (fun i => P i.succ)).step (P 0) (fun x => f (Fin.cons x.1 x.2)) t

theorem independent_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Type*)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    independent (fun i => uniform (X i)) = uniform (∀ i, X i) := by
  ext x
  change (∏ i, (Fintype.card (X i) : ℝ)⁻¹) = (Fintype.card (∀ i, X i) : ℝ)⁻¹
  rw [Fintype.card_pi,Nat.cast_prod,prod_inv_distrib]

/-- Uniform independent slots, averaged over an arbitrary extra uniform
variable for prior conditioning, such as the initial shuffle. -/
theorem decouple {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (hn : 0 < n)
    (f : Ω → (∀ i, X i) → ℝ) (t : ℝ) :
    ∃ r : ℝ, ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ^ (2 ^ n) ≤ r ∧
      (𝔼 ω, 𝔼 p, phase (t * cube (f ω) p)) = (r : ℂ) := by
  have h := (difference hn (fun i => uniform (X i))).average (uniform Ω) f t
  simpa only [joint_uniform,independent_uniform,uniform_mean] using h

end
end ShuffleCS
