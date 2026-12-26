/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSMask

/-! # Independent groups with a shared final role

Reindex the two copies of each vector by group. Conditional on the two
copies of the shared vector, the sixfold characteristic function factors
over the groups. The coordinate exchange is the one in JonesOrder.row_mean. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

/-- The groups A, B and C vary with the index in I, while D is shared by
all groups. The last two coordinates are the two order vectors. -/
abbrev Input (A B C D I : Type*) :=
  Six (I → A → Bool) (I → B → Bool) (I → C → Bool) (D → Bool) (I → Bool) (I → Bool)

/-- Independent copies used in the mixed difference. -/
abbrev Sample (A B C D I : Type*) :=
  Copies (I → A → Bool) (I → B → Bool) (I → C → Bool) (D → Bool) (I → Bool) (I → Bool)

variable {A B C D I : Type*}

/-- Reindex two vectors as one vector of pairs. -/
def pairs (p : (D → Bool) × (D → Bool)) : Bits D := fun d => (p.1 d,p.2 d)

/-- Reindex two arrays as one array of pairs. -/
def row (p : (I → A → Bool) × (I → A → Bool)) (i : I) : Bits A :=
  pairs (p.1 i,p.2 i)

private theorem split_mean {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℂ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [←univ_product_univ,expect_product]

private theorem mean_prod [Fintype I] [DecidableEq I] {E : Type*} [Fintype E] (f : I → E → ℂ) :
    (𝔼 x : I → E, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ,Fintype.prod_sum]

/-- All independent variables of one group other than the shared role. -/
abbrev GroupSample (A B C : Type*) :=
  Bits A × Bits B × Bits C × (Bool × Bool) × (Bool × Bool)

/-- The rearrangement is a bijection, with the common vector outside the
array of groups. -/
def gather : Sample A B C D I ≃ Bits D × (I → GroupSample A B C) where
  toFun p :=
    (pairs p.2.2.2.1, fun i =>
      (row p.1 i,row p.2.1 i,row p.2.2.1 i,pairs p.2.2.2.2.1 i,pairs p.2.2.2.2.2 i))
  invFun x :=
    ((fun i a => ((x.2 i).1 a).1, fun i a => ((x.2 i).1 a).2),
     (fun i b => ((x.2 i).2.1 b).1, fun i b => ((x.2 i).2.1 b).2),
     (fun i c => ((x.2 i).2.2.1 c).1, fun i c => ((x.2 i).2.2.1 c).2),
     (fun d => (x.1 d).1, fun d => (x.1 d).2),
     (fun i => (x.2 i).2.2.2.1.1,fun i => (x.2 i).2.2.2.1.2),
     (fun i => (x.2 i).2.2.2.2.1,fun i => (x.2 i).2.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]

/-- A group's signed trilinear term. -/
def term (t : A → B → C → ℝ) (g : GroupSample A B C) : ℝ :=
  diff g.2.2.2.1 * diff g.2.2.2.2 * form t g.1 g.2.1 g.2.2.1

private theorem mean_term (t : A → B → C → ℝ) :
    (𝔼 g, phase (term t g)) = (masked t : ℂ) := by
  have h := masked_eq t
  simp only [←expect_product',univ_product_univ] at h
  exact h

/-- Group sum in equation `six`, with tensor t including the common
difference variables and the frequency. -/
def grouped (t : Bits D → I → A → B → C → ℝ) (p : Sample A B C D I) : ℝ :=
  ∑ i, change p.2.2.2.2.1 i * change p.2.2.2.2.2 i *
    form (t (pairs p.2.2.2.1) i) (row p.1 i) (row p.2.1 i) (row p.2.2.1 i)

/-- Exact factorization under the law of all twelve independent copies. -/
theorem grouped_mean (t : Bits D → I → A → B → C → ℝ) :
    (𝔼 p, phase (grouped t p)) = ((𝔼 d, ∏ i, masked (t d i) : ℝ) : ℂ) := by
  refine (Fintype.expect_equiv gather _ (fun q =>
    phase (∑ i, term (t q.1 i) (q.2 i))) (fun _ => rfl)).trans ?_
  rw [split_mean,Complex.ofReal_expect]
  refine expect_congr rfl fun d _ => ?_
  rw [Complex.ofReal_prod,←funext (fun i => mean_term (t d i))]
  refine Eq.trans ?_ (mean_prod (fun i g => phase (term (t d i) g)))
  simp only [phase,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

/-- Once a mixed-difference identity is known, deliver the order-bound
power and the expected product, including the two conditioning stages. -/
theorem grouped_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Input A B C D I → ℝ) (r : ℝ)
    (t : Ω → Bits D → I → A → B → C → ℝ)
    (h : ∀ ω p, r * mixed (f ω) p = grouped (t ω) p) :
    ‖𝔼 ω, 𝔼 x, phase (r * f ω x)‖ ^ 64 ≤ 𝔼 ω, 𝔼 d, ∏ i, masked (t ω d i) := by
  obtain ⟨s,hs,he⟩ := six f r
  simp only [h,grouped_mean,←Complex.ofReal_expect] at he
  rwa [Complex.ofReal_injective he]

end
end ShuffleCS
