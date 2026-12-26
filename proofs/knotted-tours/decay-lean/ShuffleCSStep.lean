/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSLaw

/-! # Iterated differencing, one independent slot at a time

We adapt the argument of JonesOrder.decouple to nonuniform finite laws
on possibly different spaces. Frequencies remain outside the mixed
difference and each application subtracts the second copy from the first. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private theorem phase_sub (t x y : ℝ) :
    phase (t * (x - y)) = phase (t * x) * conj (phase (t * y)) := by
  simp only [phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_sub,Complex.ofReal_sub,sub_mul,mul_neg,←Complex.exp_add,←sub_eq_add_neg]

private theorem mean_real (P : Law A) (f : A → ℝ) :
    ((mean P f : ℝ) : ℂ) = mean P (fun a => (f a : ℂ)) := by
  simp only [mean,Complex.ofReal_sum,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]

theorem square (P : Law A) (f : A → ℝ) (t : ℝ) :
    ((‖mean P (fun a => phase (t * f a))‖ ^ 2 : ℝ) : ℂ) =
      mean (joint P P) fun p => phase (t * (f p.1 - f p.2)) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,mean_joint]
  simp only [phase_sub,mean,Complex.real_smul,map_sum,map_mul,Complex.conj_ofReal,
    sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- One use of Cauchy–Schwarz on the first argument, with the second argument
held fixed in both evaluations. The resulting expectation is real. -/
theorem head (P : Law A) (Q : Law B) (f : A × B → ℝ) (t : ℝ) :
    ∃ r : ℝ, ‖mean (joint P Q) (fun x => phase (t * f x))‖ ^ 2 ≤ r ∧
      (mean (joint P P) fun p => mean Q fun b =>
        phase (t * (f (p.1,b) - f (p.2,b)))) = (r : ℂ) := by
  rw [mean_joint,mean_comm P Q]
  refine ⟨_,jensen Q _ 2,?_⟩
  rw [mean_comm (joint P P) Q,mean_real]
  exact sum_congr rfl fun b _ => congrArg (Q.weights b • ·) (square P (fun a => f (a,b)) t).symm

/-- A bound on the mean on each fibre, also valid after averaging over
independent conditioning data. -/
def DifferenceBound (n : ℕ) (P : Law A) (Q : Law B) (D : (A → ℝ) → B → ℝ) : Prop :=
  ∀ (f : A → ℝ) (t : ℝ), ∃ r : ℝ, ‖mean P (fun a => phase (t * f a))‖ ^ (2 ^ n) ≤ r ∧
    mean Q (fun b => phase (t * D f b)) = (r : ℂ)

theorem DifferenceBound.average {P : Law A} {Q : Law B} {n : ℕ}
    {D : (A → ℝ) → B → ℝ} (h : DifferenceBound n P Q D)
    (R : Law C) (f : C → A → ℝ) (t : ℝ) :
    ∃ r : ℝ, ‖mean R (fun c => mean P fun a => phase (t * f c a))‖ ^ (2 ^ n) ≤ r ∧
      (mean R fun c => mean Q fun b => phase (t * D (f c) b)) = (r : ℂ) := by
  choose s hs he using (fun c => h (f c) t)
  refine ⟨mean R s,(jensen R _ _).trans (mean_mono R hs),?_⟩
  rw [mean_real]
  simp_rw [he]

theorem single (P : Law A) :
    DifferenceBound 1 P (joint P P) (fun f p => f p.1 - f p.2) := by
  intro f t
  refine ⟨_,le_rfl,?_⟩
  rw [pow_one]
  exact (square P f t).symm

/-- Add a further first-minus-second difference in a new independent slot. -/
def prepend (D : (A → ℝ) → B → ℝ) (f : C × A → ℝ) (p : (C × C) × B) : ℝ :=
  D (fun a => f (p.1.1,a) - f (p.1.2,a)) p.2

theorem DifferenceBound.step {P : Law A} {Q : Law B} {n : ℕ}
    {D : (A → ℝ) → B → ℝ} (h : DifferenceBound n P Q D) (R : Law C) :
    DifferenceBound (n+1) (joint R P) (joint (joint R R) Q) (prepend D) := by
  intro f t
  obtain ⟨r,hr,he⟩ := head R P f t
  obtain ⟨s,hs,hf⟩ := h.average (joint R R) (fun p a => f (p.1,a) - f (p.2,a)) t
  refine ⟨s,?_,?_⟩
  · have hp := (sq_nonneg _).trans hr
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hs
    rw [pow_succ',pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hr _).trans hs
  · rw [mean_joint]
    exact hf

end
end ShuffleCS
