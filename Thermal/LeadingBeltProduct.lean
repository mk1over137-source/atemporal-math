/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltBranch

@[expose] public section

/-!
# A product bound for all the unmarked replacements

Each ratio error is bounded by a nonnegative increment. The product of
one plus the increments controls the accumulated error. A single label
outside its small neighborhood also costs at least one increment.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ι : Type*} {u v : ι → ℝ}

/-- The multiplicative analogue of a sum of absolute errors. -/
private theorem product_error (s : Finset ι) (h : ∀ j ∈ s, |u j - 1| ≤ v j - 1) :
    |(∏ j ∈ s, u j) - 1| ≤ (∏ j ∈ s, v j) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hh := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have ha := h i (Finset.mem_insert_self _ _)
    let U := ∏ j ∈ t, u j
    let V := ∏ j ∈ t, v j
    have hb : |U| ≤ V := by
      have h' : |U - 1| ≤ V - 1 := hh
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h').1, (abs_le.mp h').2],
        by linarith [(abs_le.mp h').2]⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change |u i * U - 1| ≤ v i * V - 1
    rw [show u i * U - 1 = (u i - 1) * U + (U - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) hh).trans_eq ?_
    unfold V
    ring

private theorem factor_le (s : Finset ι) (hv : ∀ j, 1 ≤ v j) {j : ι} (hj : j ∈ s) :
    v j ≤ ∏ k ∈ s, v k := by
  classical
  rw [← s.mul_prod_erase v hj]
  refine le_mul_of_one_le_right (zero_le_one.trans (hv j)) ?_
  simpa using Finset.prod_le_prod₀ (s := s.erase j) (f := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun i _ => hv i)

variable {m : ℕ} {x r δ γ B ε : ℝ} {s : Circle → ℝ}
  {i l : Fin (m + 1)} {y : Fin (m + 1) → Circle}

/-- Multiplicative inflation factor for every unmarked label. -/
def expansion (i l : Fin (m + 1)) (x : ℝ) (e : Circle → ℝ) (y : Fin (m + 1) → Circle) :=
  ∏ j ∈ Finset.univ.erase l, (1 + e (y j) / base i j x (y j))

/-- The unmarked product, with the cross factors and the cap restrictions. -/
def bulk (i l : Fin (m + 1)) (γ x δ : ℝ) (s : Circle → ℝ) (y : Fin (m + 1) → Circle) :=
  (marked i l δ).indicator (fun z => crossProduct i (poleAt x) (-poleAt x) γ z *
    ∏ j ∈ Finset.univ.erase l, ratio i j γ x s (z j)) y

theorem expansion_large (hm : 0 < m) (hx : 0 ≤ x) (hr : 0 < r)
    (h : ¬ ∀ j, j ≠ l → dist (y j) (signAt i j) < r) (s : Circle → ℝ) :
    2 ≤ expansion i l x (error m x r s) y := by
  push Not at h
  obtain ⟨j,hj,hf⟩ := h
  have h₁ (k) : 1 ≤ 1 + error m x r s (y k) / base i k x (y k) :=
    le_add_of_nonneg_right (div_nonneg (error_nonneg m hx r s _) (base_pos i k hx _).le)
  have h₂ := (one_le_div (base_pos i j hx _)).mpr (error_far hm hx hr s hf)
  refine le_trans ?_ (factor_le (Finset.univ.erase l) h₁ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
  linarith only [h₂]

private theorem product_near (hm : 0 < m) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) (hδ : δ ≤ 1) (hy : y ∈ marked i l δ) (r : ℝ) :
    |(∏ j ∈ Finset.univ.erase l, ratio i j γ x s (y j)) - 1| ≤
      expansion i l x (error m x r s) y - 1 := by
  apply product_error
  intro j hj
  rw [add_sub_cancel_left, le_div_iff₀ (base_pos i j hx _), mul_comm]
  exact error_near hm hx hγ hg hs hδ (hy.2 j (Finset.ne_of_mem_erase hj)) r

private theorem cross_error {X U V : ℝ} (hX : |X| ≤ B) (hU : |U - 1| ≤ V - 1)
    (hε : 0 < ε) (h : |X - 1| ≤ ε ∨ 2 ≤ V) :
    |X * U - 1| ≤ ε + (2 * B + 1) * (V - 1) := by
  have hb := (abs_nonneg _).trans hX
  have hv := (abs_nonneg _).trans hU
  have hh : |X - 1| ≤ ε + (B + 1) * (V - 1) := by
    rcases h with h | h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hv))
    have ht := abs_sub_le X 0 1
    rw [sub_zero, zero_sub, abs_neg, abs_one] at ht
    have hp := le_mul_of_one_le_right (show 0 ≤ B + 1 by positivity)
      (show 1 ≤ V - 1 by linarith)
    linarith
  rw [show X * U - 1 = X * (U - 1) + (X - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul hX hU (abs_nonneg _) hb) hh).trans_eq ?_
  ring

theorem bulk_bound (hm : 0 < m) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) (hδ : δ ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r) (hr' : r ≤ δ)
    (h : ∀ y ∈ marked i l δ, |crossProduct i (poleAt x) (-poleAt x) γ y| ≤ B ∧
      ((∀ j, j ≠ l → dist (y j) (signAt i j) < r) →
        |crossProduct i (poleAt x) (-poleAt x) γ y - 1| ≤ ε))
    (hy : y l ∈ beltG δ) :
    |bulk i l γ x δ s y - 1| ≤ ε + (2 * B + 1) * (expansion i l x (error m x r s) y - 1) := by
  by_cases hv : y ∈ marked i l δ
  · rw [bulk, indicator_of_mem hv]
    refine cross_error (h y hv).1 (product_near hm hx hγ hg hs hδ hv r) hε ?_
    by_cases hw : ∀ j, j ≠ l → dist (y j) (signAt i j) < r
    · exact Or.inl ((h y hv).2 hw)
    exact Or.inr (expansion_large hm hx hr hw s)
  have hw : ¬ ∀ j, j ≠ l → dist (y j) (signAt i j) < r :=
    fun hw => hv ⟨hy, fun j hj => (hw j hj).trans_le hr'⟩
  have he := expansion_large hm hx hr hw s
  rw [bulk, indicator_of_notMem hv, zero_sub, abs_neg, abs_one]
  exact le_add_of_nonneg_of_le hε.le (one_le_mul_of_one_le_of_one_le
    (by linarith only [hB]) (by linarith only [he]))

theorem bulk_identity {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (i l : Fin (m + 1)) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ < 1) (hs : ∀ z, 0 ≤ s z) (δ : ℝ)
    (hy : Function.Injective y) :
    (marked i l δ).indicator (fun z => ((m + 1 : ℕ) : ℝ) * balancedW ν m γ x s z) y =
      branch i hx γ y * markWeight i l γ x δ s (y l) * bulk i l γ x δ s y := by
  by_cases h : y ∈ marked i l δ
  · rw [indicator_of_mem h, bulk, indicator_of_mem h, markWeight, indicator_of_mem h.1,
      branch_identity hν i hx hγ hg hs hy,
      ← Finset.mul_prod_erase _ (fun j => ratio i j γ x s (y j)) (Finset.mem_univ l)]
    ring
  rw [indicator_of_notMem h, bulk, indicator_of_notMem h, mul_zero]

end Thermal.Stability.Rate.Leading.Belt
