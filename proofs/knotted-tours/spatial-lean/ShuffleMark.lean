/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import MinorFrequency
import ShuffleCSBound

/-! # Triples selected from disjoint role lists in a uniform shuffle -/
open Finset Equiv Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A] {n : ℕ}

/-- One slot in each of three disjoint blocks of the same group. -/
def triple (e : Fin 3 × I × A ↪ Fin n) (s : I × A × A × A) : Fin 3 ↪ Fin n where
  toFun j := e (j,s.1,(![s.2.1,s.2.2.1,s.2.2.2] : Fin 3 → A) j)
  inj' _ _ h := congrArg Prod.fst (e.injective h)

/-- Mark a row if its phase is far enough from the integers. -/
def score (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) (z : Fin 3 → Fin n) : ℝ :=
  if 1 / (4*M) < torus (t (z 0) (z 1) (z 2)) then 1 else 0

/-- Fraction of marked rows in a shuffle. -/
def fraction (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) (e : Fin 3 × I × A ↪ Fin n)
    (x : Perm (Fin n)) : ℝ :=
  𝔼 s, score M t (x ∘ triple e s)

omit [Nonempty I] in
private theorem coord (j : Fin 3) (f : I × A → ℝ) :
    (𝔼 s : I × A × A × A, f (s.1, (![s.2.1,s.2.2.1,s.2.2.2] : Fin 3 → A) j)) =
      𝔼 p : I × A, f p := by
  fin_cases j <;> simp only [← univ_product_univ, expect_product, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fintype.expect_const]

theorem hit_at (e : Fin 3 × I × A ↪ Fin n) (j : Fin 3) (a : Fin n) :
    (𝔼 s, if triple e s j = a then (1 : ℝ) else 0) ≤ 1 / (Fintype.card I * (Fintype.card A:ℝ)) := by
  rw [show (𝔼 s, if triple e s j = a then (1 : ℝ) else 0) =
      𝔼 p : I × A, if e (j,p) = a then (1:ℝ) else 0 from coord j
        (fun p => if e (j,p) = a then 1 else 0)]
  classical
  by_cases h : ∃ p, e (j,p) = a
  · obtain ⟨p,rfl⟩ := h
    simp [e.injective.eq_iff, Fintype.card_prod]
  push Not at h
  simp [h]
  positivity

theorem fraction_mean (M : ℝ) (t : Fin n → Fin n → Fin n → ℝ) (e : Fin 3 × I × A ↪ Fin n) :
    (𝔼 x, fraction M t e x) = 𝔼 z : Fin 3 ↪ Fin n, score M t z := by
  have : Nonempty (Fin 3 ↪ Fin n) := ⟨triple e (Classical.arbitrary _)⟩
  simp only [fraction]
  rw [expect_comm]
  trans 𝔼 _ : I × A × A × A, 𝔼 z : Fin 3 ↪ Fin n, 𝔼 x : Perm (Fin n), score M t (x ∘ z)
  · apply expect_congr rfl
    intro s _
    conv_lhs => rw [← Fintype.expect_const (ι := Fin 3 ↪ Fin n)
      (𝔼 x : Perm (Fin n), score M t (x ∘ triple e s))]
    apply expect_congr rfl
    intro z _
    obtain ⟨δ,hδ⟩ := Perm.exists_extending_pair z (triple e s) z.injective (triple e s).injective
    refine Fintype.expect_equiv (Equiv.mulRight δ) _ _ fun x => ?_
    exact congrArg (score M t) (by ext j; simp [hδ])
  rw [Fintype.expect_const,expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := Perm (Fin n)) (𝔼 z : Fin 3 ↪ Fin n, score M t z)]
  apply expect_congr rfl
  intro x _
  exact Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl _) x) _ _ fun _ => rfl

end
end ShuffleCS
