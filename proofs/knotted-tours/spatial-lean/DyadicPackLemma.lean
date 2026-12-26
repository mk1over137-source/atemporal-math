/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackLaws

/-! # The dyadic packing lemma for weighted finite row spaces -/

namespace DyadicPack

open Finset Real

variable {I : Type*} [Fintype I] {N r M K h : ℕ} {η δ α A : ℝ}

private theorem scaled (hr : 0 < r) (hm : 0 < M) (hN : 0 < N)
    (hη : 0 < η) (hα : 8*r*η < α/2)
    (ha : Costs (overhead r) (spread r η) h A)
    {d x : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hδ : d^r = δ)
    (hδ' : δ ≤ 1) (hx : 0 < x) (hx' : x = √(log (2/δ)/N))
    (hu : A*x ≤ d) (hv : A*(1+2^K*x^2) ≤ d^2*M)
    {w : Law I} {C : I → Fin N → ℤ} (hC : α ≤ (w.iid r).avg (score C h)) :
    (#(grid (exceptional w C M η δ) K) : ℝ) ≤
      A * (d⁻¹ + (d^4)⁻¹ * (2^K)^2*x^2/M^2) := by
  have hc : 0 < overhead r := lt_of_lt_of_le (by norm_num) (overhead_ge hr)
  have he := spread_pos hr hη
  have hD := div_pos hd hc
  have hD' : d/overhead r ≤ 1 :=
    (div_le_one hc).mpr (hd'.trans (overhead_ge hr))
  have hlog := log_budget hr hη hN hd hδ hδ'
  rw [← hx'] at hlog
  have hh := ha.enough_small hc hx.le hu
  have hj := ha.enough_large hc (by positivity : 0 ≤ (2:ℝ)^K) hv
  exact (parameter_bound K hr hm hN hη.le hα (mul_pos he hx) (by positivity) hlog
    le_rfl ((overhead_cost hr hd).trans_eq hδ) hD hD' hh hj hC).trans
      (ha.conclusion hc hd hm _ _)

private theorem root_form (hr : 0 < r) (hδ : 0 < δ) :
    (δ^((1:ℝ)/r))^r = δ ∧ (δ^((1:ℝ)/r))^2 = δ^((2:ℝ)/r) ∧
    (δ^((1:ℝ)/r))⁻¹ = δ^(-(1:ℝ)/r) ∧ ((δ^((1:ℝ)/r))^4)⁻¹ = δ^(-(4:ℝ)/r) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  constructor
  · rw [← rpow_mul_natCast hδ.le, div_mul_cancel₀ _ hp.ne', rpow_one]
  constructor
  · rw [← rpow_mul_natCast hδ.le]
    congr 1
    push_cast
    ring
  constructor
  · rw [neg_div,rpow_neg hδ.le]
  rw [neg_div,rpow_neg hδ.le,← rpow_mul_natCast hδ.le]
  congr 2
  push_cast
  ring

/-- Dyadic packing with constants chosen before the finite row space,
the integer matrix, the number of columns and the power-of-two modulus.
The row law need not be uniform. The power exponent K may be zero. -/
theorem dyadic_packing (r h : ℕ) (α : ℝ) (hr : 0 < r) (ha : 0 < α) :
    ∃ η A : ℝ, 0 < η ∧ 0 < A ∧
      ∀ {J : Type*} [Fintype J] {n : ℕ} (w : Law J) (C : J → Fin n → ℤ),
        0 < n → α ≤ (w.iid r).avg (score C h) →
        ∀ (K M : ℕ) (δ : ℝ), 2 ≤ M → 0 < δ → δ ≤ 1 →
        A * √(log (2/δ)/n) ≤ δ^((1:ℝ)/r) →
        A * (1+(2:ℝ)^K * log (2/δ)/n) ≤ δ^((2:ℝ)/r)*M →
        (#(grid (exceptional w C M η δ) K) : ℝ) ≤
          A * (δ^(-(1:ℝ)/r) + δ^(-(4:ℝ)/r)*(2^K)^2*log (2/δ)/(n*M^2)) := by
  let η := α / (32*r)
  have hη : 0 < η := by unfold η; positivity
  have hs : 8*r*η < α/2 := by
    unfold η
    field_simp
    linarith
  obtain ⟨B,hB⟩ := costs_exist (overhead r) (spread r η) h
  refine ⟨η,B,hη,hB.positive,?_⟩
  intro J _ n w C hn hC K M δ hm hδ hδ' hu hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := root_form hr hδ
  have hh : 0 < log (2/δ) := log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  have hx : 0 < log (2/δ)/n := by positivity
  have hp := rpow_le_one hδ.le hδ' (by positivity : 0 ≤ (1:ℝ)/r)
  rw [← h₂,div_eq_mul_inv, mul_assoc ((2:ℝ)^K),
    ← div_eq_mul_inv,← sq_sqrt hx.le] at hv
  have he := scaled hr (by omega : 0 < M) hn hη hs hB (by positivity) hp
    h₁ hδ' (sqrt_pos_of_pos hx) rfl hu hv hC
  rw [h₃,h₄,sq_sqrt hx.le] at he
  refine he.trans_eq ?_
  ring

end DyadicPack
