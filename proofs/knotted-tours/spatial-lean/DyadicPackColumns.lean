/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackRows

/-! # Column selection and integer lifts of Fourier witnesses -/

namespace DyadicPack

open Finset Trigap
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} {r N k M : ℕ} {X θ ε : ℝ}

/-- A column retains the given witness. -/
def close (X : ℝ) (t : Fin r → Fin N → ℝ) (u : Fin r → ℤ) (j : Fin N) : Prop :=
  torus (form t u j) ≤ X

theorem column_miss (hN : 0 < N) (hx : 0 < X) (hθ : 0 < θ)
    (hl : -Real.log θ ≤ 4 * X^2 * (ε*N)) {t : Fin r → Fin N → ℝ} {u : Fin r → ℤ}
    (hu : u ∈ heavy θ M t) :
    (Law.uniform N hN).avg (fun j => flag (¬ close X t u j)) ≤ ε := by
  rw [Law.uniform_avg,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_le_iff₀ (by positivity)]
  have hj (j : Fin N) (_ : j ∈ univ) :
      X^2 * flag (¬ close X t u j) ≤ torus (form t u j)^2 := by
    unfold flag close
    split
    next h => rw [mul_one]; exact pow_le_pow_left₀ hx.le (le_of_not_ge h) _
    next => rw [mul_zero]; exact sq_nonneg _
  have hh := sum_le_sum hj
  rw [← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < X^2)
  linarith [heavy_budget hθ hu]

theorem residue_near (p : ZMod (2^k)) (a : ℤ)
    (he : torus (frequency p * a) ≤ X) :
    Near p ⌊2^k * X⌋₊ (a : ZMod (2^k)) := by
  let m := round (frequency p * a)
  let b : ℤ := p.val * a - (2:ℤ)^k * m
  have eq : (b : ℝ) = (2:ℝ)^k * (frequency p * a - (m:ℝ)) := by
    unfold b frequency
    push_cast
    field_simp
  have hh : (b.natAbs : ℝ) ≤ 2^k * X := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,eq,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨b,?_,?_⟩
  · rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Nat.le_floor hh
  · have hz : (((2:ℤ)^k : ℤ) : ZMod (2^k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rw [show b = (p.val : ℤ)*a - 2^k * m from rfl,
      Int.cast_sub,Int.cast_mul,Int.cast_mul,hz,zero_mul,sub_zero,
      Int.cast_natCast,ZMod.natCast_zmod_val]

theorem lift_pool (C : I → Fin N → ℤ) (s : Fin r → I) (b : Fin r → Fin N)
    (p : ZMod (2^k)) (θ X : ℝ) (M : ℕ) :
    let t := restricted C s (frequency p)
    Pool p (submatrix C s b)ᵀ M ⌊2^k * X⌋₊ (kept (heavy θ M t) (close X t) b) := by
  intro t
  constructor
  · exact fun _ hu => box_mem.mp (mem_filter.mp (kept_iff.mp hu).1).1
  intro u hu i
  apply residue_near
  have he : frequency p * (((submatrix C s b)ᵀ.mulVec u i : ℤ) : ℝ) = form t u (b i) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,submatrix,Matrix.of_apply,
      Int.cast_sum, Int.cast_mul,form,t,restricted,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he]
  exact (kept_iff.mp hu).2 i

end
end DyadicPack
