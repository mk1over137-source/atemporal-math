/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ObservableCamera
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial tests for simultaneous shear projections -/

namespace TourObservable
open Polynomial

/-- A test that restricts to a real polynomial on every affine line. -/
def PolynomialView (f : Parameters → ℝ) : Prop :=
  ∀ x y : Parameters, ∃ P : Polynomial ℝ,
    ∀ t : ℝ, f (fun i => x i + t * (y i - x i)) = P.eval t

variable {f g : Parameters → ℝ}

theorem PolynomialView.const (a : ℝ) : PolynomialView (fun _ => a) := by
  exact fun _ _ => ⟨C a,fun _ => eval_C.symm⟩

theorem PolynomialView.coord (i : Fin 3) : PolynomialView (fun x => x i) := by
  intro x y
  exact ⟨C (x i) + X * C (y i - x i),fun _ => by simp⟩

theorem PolynomialView.add (hf : PolynomialView f) (hg : PolynomialView g) :
    PolynomialView (fun x => f x + g x) := by
  intro x y
  obtain ⟨P,hP⟩ := hf x y
  obtain ⟨Q,hQ⟩ := hg x y
  exact ⟨P + Q,fun _ => by simp only [eval_add,hP,hQ]⟩

theorem PolynomialView.sub (hf : PolynomialView f) (hg : PolynomialView g) :
    PolynomialView (fun x => f x - g x) := by
  intro x y
  obtain ⟨P,hP⟩ := hf x y
  obtain ⟨Q,hQ⟩ := hg x y
  exact ⟨P - Q,fun _ => by simp only [eval_sub,hP,hQ]⟩

theorem PolynomialView.mul (hf : PolynomialView f) (hg : PolynomialView g) :
    PolynomialView (fun x => f x * g x) := by
  intro x y
  obtain ⟨P,hP⟩ := hf x y
  obtain ⟨Q,hQ⟩ := hg x y
  exact ⟨P * Q,fun _ => by simp only [eval_mul,hP,hQ]⟩

theorem PolynomialView.neg (hf : PolynomialView f) :
    PolynomialView (fun x => -f x) := by
  intro x y
  obtain ⟨P,hP⟩ := hf x y
  exact ⟨-P,fun _ => by simp only [eval_neg,hP]⟩

theorem PolynomialView.pow (hf : PolynomialView f) (n : ℕ) :
    PolynomialView (fun x => f x ^ n) := by
  intro x y
  obtain ⟨P,hP⟩ := hf x y
  exact ⟨P ^ n,fun _ => by simp only [eval_pow,hP]⟩

/-- A single nonzero value makes the nonvanishing set dense. For an
arbitrary neighborhood use the line to that witness and avoid the
finitely many roots of the resulting one-variable polynomial. -/
theorem dense_poly (h : PolynomialView f) (hn : ∃ y, f y ≠ 0) :
    Dense {x | f x ≠ 0} := by
  obtain ⟨y,hy⟩ := hn
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  let line (t : ℝ) : Parameters := fun i => x i + t * (y i - x i)
  have hc : Continuous line := by unfold line; fun_prop
  have h0 : line 0 = x := by ext i; simp [line]
  have h1 : line 1 = y := by ext i; simp [line]
  obtain ⟨P,hP⟩ := h x y
  have hp : P ≠ 0 := by
    intro he
    apply hy
    rw [← h1,show f (line 1) = P.eval 1 from hP 1,he,eval_zero]
  have hd := (finite_setOfPred_isRoot hp).countable.dense_compl ℝ
  have hne : (line ⁻¹' U).Nonempty := ⟨0,show line 0 ∈ U by rwa [h0]⟩
  obtain ⟨t,ht,htU⟩ := hd.exists_mem_open (hU.preimage hc) hne
  refine ⟨line t,htU,?_⟩
  change f (line t) ≠ 0
  rw [show f (line t) = P.eval t from hP t]
  exact ht

end TourObservable
