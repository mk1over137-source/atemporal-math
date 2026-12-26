/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covariance for disjoint samples without replacement

Compose the second sample with an independent random permutation. If its
positions avoid the first sample, an extension of the partial permutation
fixing the first positions leaves the joint expectation unchanged. The
expected overlap controls all other cases. -/

namespace BlockSampling
open Equiv Finset
open scoped BigOperators
noncomputable section

variable {α : Type*}

/-- A statistic of a permutation reads only its entries at the given positions. -/
def Reads (s : Finset α) (f : Perm α → ℝ) : Prop :=
  ∀ σ τ, (∀ i ∈ s, σ i = τ i) → f σ = f τ

private theorem extend_pair {s t : Finset α} (h : Disjoint s t) (δ : Perm α)
    (hd : ∀ i ∈ s, ∀ j ∈ t, δ j ≠ i) :
    ∃ σ : Perm α, (∀ i ∈ s, σ i = i) ∧ (∀ j ∈ t, σ j = δ j) := by
  let a : s → α := Subtype.val
  let b : t → α := Subtype.val
  have ha : Function.Injective a := Subtype.val_injective
  have hb : Function.Injective b := Subtype.val_injective
  have h₁ (i : s) (j : t) : a i ≠ b j := by
    intro e
    have e' : i.val = j.val := e
    exact disjoint_left.mp h i.property (e'.symm ▸ j.property)
  have h₂ (i : s) (j : t) : a i ≠ (δ ∘ b) j := (hd _ i.property _ j.property).symm
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair _ _ (ha.sumElim hb h₁)
    (ha.sumElim (δ.injective.comp hb) h₂)
  exact ⟨σ,fun i hi => hσ (.inl ⟨i,hi⟩),fun j hj => hσ (.inr ⟨j,hj⟩)⟩

variable [Fintype α] [DecidableEq α]

private theorem chance (i j : α) :
    (𝔼 δ : Perm α, if δ j = i then (1:ℝ) else 0) = 1 / Fintype.card α := by
  let f (δ : Perm α) (i : α) : ℝ := if δ j = i then 1 else 0
  have eq (k : α) : (𝔼 δ, f δ k) = (𝔼 δ, f δ i) := by
    apply Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap k i))
    intro δ
    have he : Equiv.swap k i (δ j) = i ↔ δ j = k := by
      rw [← (Equiv.swap k i).injective.eq_iff (a := δ j) (b := k), Equiv.swap_apply_left]
    simp [f, Perm.mul_apply, he]
  have h : (∑ k : α, 𝔼 δ, f δ k) = 1 := by
    rw [← expect_sum_comm]
    simp [f]
  have hs : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  simp_rw [eq] at h
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans h)

private def hits (s t : Finset α) (δ : Perm α) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, if δ j = i then (1:ℝ) else 0

omit [Fintype α] in
private theorem hits_nonneg (s t : Finset α) (δ : Perm α) : 0 ≤ hits s t δ := by
  unfold hits
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

omit [Fintype α] in
private theorem hits_ge {s t : Finset α} {δ : Perm α} {i j : α}
    (hi : i ∈ s) (hj : j ∈ t) (he : δ j = i) : 1 ≤ hits s t δ := by
  have hl (k l : α) : (0:ℝ) ≤ if δ l = k then 1 else 0 := by split <;> simp
  apply le_trans _ (single_le_sum (f := fun k => ∑ l ∈ t, if δ l = k then (1:ℝ) else 0)
    (fun k _ => sum_nonneg fun l _ => hl k l) hi)
  apply le_trans _ (single_le_sum (f := fun l => if δ l = i then (1:ℝ) else 0)
    (fun l _ => hl i l) hj)
  simp [he]

private theorem hits_expect (s t : Finset α) :
    (𝔼 δ, hits s t δ) = (s.card : ℝ)*t.card/Fintype.card α := by
  unfold hits
  simp_rw [expect_sum_comm, chance]
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem joint_eq {s t : Finset α} {f g : Perm α → ℝ}
    (hf : Reads s f) (hg : Reads t g) (h : Disjoint s t)
    (δ : Perm α) (hd : ∀ i ∈ s, ∀ j ∈ t, δ j ≠ i) :
    (𝔼 π, f π * g (π * δ)) = 𝔼 π, f π * g π := by
  obtain ⟨σ,hs,ht⟩ := extend_pair h δ hd
  refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ ?_
  intro π
  change f π * g (π * δ) = f (π * σ) * g (π * σ)
  exact congrArg₂ (· * ·) (hf _ _ fun i hi => by rw [Perm.mul_apply,hs i hi])
    (hg _ _ fun i hi => by rw [Perm.mul_apply,Perm.mul_apply,ht i hi])

private theorem mixed_mean (f g : Perm α → ℝ) :
    (𝔼 δ, 𝔼 π, f π * g (π * δ)) = (𝔼 π, f π) * 𝔼 π, g π := by
  rw [expect_comm, expect_mul]
  refine expect_congr rfl fun π _ => ?_
  rw [mul_expect]
  exact Fintype.expect_equiv (Equiv.mulLeft π) _ _ fun _ => rfl

/-- One-sided covariance bound for two statistics with values in [0,1],
reading disjoint sets of positions of a uniformly random permutation. -/
theorem covariance_perm {s t : Finset α} {f g : Perm α → ℝ}
    (hf : Reads s f) (hg : Reads t g) (h : Disjoint s t)
    (bf : ∀ π, f π ∈ Set.Icc (0:ℝ) 1) (bg : ∀ π, g π ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 π, f π * g π) - (𝔼 π, f π) * (𝔼 π, g π) ≤ (s.card:ℝ)*t.card/Fintype.card α := by
  have hl (δ : Perm α) :
      (𝔼 π, f π * g π) ≤ (𝔼 π, f π * g (π * δ)) + hits s t δ := by
    by_cases hd : ∀ i ∈ s, ∀ j ∈ t, δ j ≠ i
    · rw [joint_eq hf hg h δ hd]
      exact le_add_of_nonneg_right (hits_nonneg s t δ)
    push Not at hd
    obtain ⟨i,hi,j,hj,he⟩ := hd
    have hu : (𝔼 π, f π * g π) ≤ 1 := expect_le univ_nonempty (fun π _ =>
      (mul_le_of_le_one_right (bf π).1 (bg π).2).trans (bf π).2)
    exact (hu.trans (hits_ge hi hj he)).trans (le_add_of_nonneg_left
      (expect_nonneg fun π _ => mul_nonneg (bf π).1 (bg _).1))
  have ht := expect_le_expect (s := univ) (fun δ _ => hl δ)
  rw [expect_const univ_nonempty, expect_add_distrib, mixed_mean, hits_expect] at ht
  exact sub_le_iff_le_add'.mpr ht

end
end BlockSampling
