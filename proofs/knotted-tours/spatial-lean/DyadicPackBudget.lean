/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Counting Fourier witnesses with bounded total distance -/

namespace DyadicPack

open Trigap Finset Real
open scoped BigOperators
noncomputable section

variable {r M N : ℕ} {θ : ℝ}

/-- Witnesses of large Fourier weight in the signed box. -/
def heavy (θ : ℝ) (M : ℕ) (t : Fin r → Fin N → ℝ) : Finset (Fin r → ℤ) :=
  (box r M).filter (fun u => θ ≤ Trigap.product (form t u))

private theorem from_mass (hθ : 0 < θ) (hm : 0 < M) (t : Fin r → Fin N → ℝ)
    (he : 2*θ*(3*M)^r ≤ ∑ u ∈ box r M, Trigap.product (form t u)) :
    θ * M^r ≤ (#(heavy θ M t) : ℝ) := by
  let B := heavy θ M t
  have hi (u) (hu : u ∈ box r M) :
      Trigap.product (form t u) ≤ θ + (if u ∈ B then (1:ℝ) else 0) := by
    split
    · linarith [Trigap.product_le (form t u)]
    next h =>
      have hh : Trigap.product (form t u) < θ :=
        lt_of_not_ge (fun e => h (mem_filter.mpr ⟨hu,e⟩))
      linarith
  have ht := he.trans (sum_le_sum hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at ht
  have hs : {x ∈ box r M | x ∈ B} = B := by
    ext u
    simp [B,heavy]
  rw [hs,box_card] at ht
  have hl : ((2*M+1:ℕ):ℝ)^r ≤ (3*M)^r :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2*M+1 ≤ 3*M)) _
  have hu : (M:ℝ)^r ≤ (3*M)^r :=
    pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) _
  rw [Nat.cast_pow] at ht
  change θ * M^r ≤ (#B : ℝ)
  linarith [mul_le_mul_of_nonneg_left hu hθ.le,mul_le_mul_of_nonneg_right hl hθ.le]

theorem heavy_size (hr : 0 < r) (hm : 0 < M) (hθ : 0 < θ)
    (t : Fin r → Fin N → ℝ) (he : 8*θ*(6*r)^r ≤ chance M t) :
    θ * M^r ≤ (#(heavy θ M t) : ℝ) := by
  apply from_mass hθ hm t
  refine le_trans ?_ (weighted_total hr hm t)
  have hl := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((M:ℝ)/(2*r))^r)
  rw [mul_assoc,← mul_pow, show (6:ℝ)*r*(M/(2*r)) = 3*M by field_simp; ring] at hl
  linarith

theorem heavy_budget {t : Fin r → Fin N → ℝ} {u : Fin r → ℤ}
    (hθ : 0 < θ) (hu : u ∈ heavy θ M t) :
    4 * (∑ j, torus (form t u j)^2) ≤ -log θ := by
  have hg (a : ℝ) : Trigap.factor a ≤ exp (-(4*torus a^2)) := by
    have hl := torus_energy a
    unfold energy at hl
    linarith [add_one_le_exp (-(4*torus a^2))]
  have hh := (mem_filter.mp hu).2.trans
    (prod_le_prod₀ (fun i _ => factor_nonneg _) (fun i _ => hg _))
  rw [← exp_sum,sum_neg_distrib,← mul_sum,← log_le_iff_le_exp hθ] at hh
  linarith

end
end DyadicPack
