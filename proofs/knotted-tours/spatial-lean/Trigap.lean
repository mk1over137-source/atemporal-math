/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import TrigapEnergy

/-! # A uniform gap for trilinear forms in independent differences of bits

Contract the first two groups in succession using the clipped energy
bound. The last group contributes the product of squared cosines. -/

namespace Trigap
open Finset
open scoped BigOperators
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Total squared distance of the tensor entries from integers. -/
def mass (t : A → B → C → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, torus (t a b c) ^ 2

/-- Trilinear form on three independent groups. -/
def form (t : A → B → C → ℝ) (x : Bits A) (y : Bits B) (z : Bits C) : ℝ :=
  ∑ a, ∑ b, ∑ c, t a b c * diff (x a) * diff (y b) * diff (z c)

/-- Contract the first two groups. -/
def contract (t : A → B → C → ℝ) (x : Bits A) (y : Bits B) (c : C) : ℝ :=
  lin (fun b => lin (fun a => t a b c) x) y

private theorem sum_reverse (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem form_eq (t : A → B → C → ℝ) (x : Bits A) (y : Bits B) (z : Bits C) :
    form t x y z = lin (contract t x y) z := by
  unfold form
  rw [sum_reverse]
  simp only [contract,lin,sum_mul]

theorem conditioned [DecidableEq C] (t : A → B → C → ℝ) (x : Bits A) (y : Bits B) :
    (𝔼 z, phase (form t x y z)) = (product (contract t x y) : ℂ) := by
  simp only [form_eq,phase_lin]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Expected complex phase of the trilinear form, with all six vectors
of fair bits independent. -/
def expectation (t : A → B → C → ℝ) : ℂ :=
  𝔼 x, 𝔼 y, 𝔼 z, phase (form t x y z)

theorem expectation_eq (t : A → B → C → ℝ) :
    expectation t = ((𝔼 x, 𝔼 y, product (contract t x y) : ℝ) : ℂ) := by
  simp only [expectation,conditioned,Complex.ofReal_expect]

theorem expectation_real (t : A → B → C → ℝ) :
    (expectation t).im = 0 := by
  rw [expectation_eq,Complex.ofReal_im]

theorem expectation_nonneg (t : A → B → C → ℝ) :
    0 ≤ (expectation t).re := by
  rw [expectation_eq,Complex.ofReal_re]
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => product_nonneg _

omit [DecidableEq B] [DecidableEq C] in
private theorem first_contraction (t : A → B → C → ℝ) :
    min 1 (4 * mass t) ≤
      24 * 𝔼 x, min 1 (∑ c, ∑ b, energy (lin (fun a => t a b c) x)) := by
  have h : 4 * mass t ≤ ∑ a, ∑ b, ∑ c, energy (t a b c) := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => torus_energy _
  rw [sum_reverse] at h
  apply (min_le_min le_rfl h).trans
  simpa only [Fintype.sum_prod_type] using collapse (fun j : C × B => fun a => t a j.2 j.1)

omit [DecidableEq A] [DecidableEq C] in
private theorem second_contraction (t : A → B → C → ℝ) (x : Bits A) :
    min 1 (∑ c, ∑ b, energy (lin (fun a => t a b c) x)) ≤
      48 * (1 - 𝔼 y, product (contract t x y)) := by
  have h₁ := collapse (fun c b => lin (fun a => t a b c) x)
  have h₂ := expect_le_expect (s := univ) fun y _ => product_gap (contract t x y)
  rw [←mul_expect,expect_sub_distrib,expect_const univ_nonempty] at h₂
  unfold contract at h₂ ⊢
  linarith only [h₁,h₂]

/-- A quantitative gap valid for every tensor, including empty index sets. -/
theorem trigap_explicit (t : A → B → C → ℝ) :
    (expectation t).re ≤ 1 - min 1 (4 * mass t) / 1152 := by
  have h := expect_le_expect (s := univ) fun x _ => second_contraction t x
  rw [←mul_expect,expect_sub_distrib,expect_const univ_nonempty] at h
  rw [expectation_eq,Complex.ofReal_re]
  linarith only [h,first_contraction t]

/-- Lemma `trigap`. The same positive constant works for all finite
groups and real tensors with the specified mass bound. -/
theorem trigap {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
        [DecidableEq A] [DecidableEq B] [DecidableEq C] (t : A → B → C → ℝ), γ ≤ mass t →
        (expectation t).im = 0 ∧ 0 ≤ (expectation t).re ∧ (expectation t).re ≤ 1 - ε := by
  refine ⟨min 1 (4 * γ) / 1152, by positivity, ?_⟩
  intro A B C _ _ _ _ _ _ t ht
  refine ⟨expectation_real t, expectation_nonneg t, (trigap_explicit t).trans ?_⟩
  gcongr

end
end Trigap
