/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Projection
public import Thermal.Shift

@[expose] public section

/-!
# The two projections and the degree

Combine (2) with the scalar tail count (3). All summability and signs of the
projection errors are derived. The operator model and its Taylor estimates
must be supplied, as must the Parseval formula for the scalar outer function.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Thermal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {γ : ℝ}

namespace Compression

variable (a : Compression E F n)

/-- Summability of the moments follows from the collective coefficient
being strictly positive. No bound on the Fourier coefficients is assumed. -/
theorem projected_degree {e t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hs : HasSum (fun k : ℕ => γ * ‖∑ i, (a.B i ^ (k + 1)) a.G‖ ^ 2 +
      (1 - γ) * ∑ i, ‖(a.B i ^ (k + 1)) a.G‖ ^ 2) e)
    (ht : HasSum (fun k : ℕ => ‖(a.T ^ (k + 1)) a.b‖ ^ 2) t) :
    Summable (fun k => ‖a.q k‖ ^ 2) ∧
    HasSum (a.loss γ) (e - (γ * ∑' k, ‖a.q k‖ ^ 2) - (1 - γ) * n * t) := by
  have sq : Summable (fun k => ‖a.q k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (hs.summable.div_const γ)
    intro k
    rw [le_div_iff₀ hγ, mul_comm, a.split]
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hγ') (Nat.cast_nonneg _)) (sq_nonneg _)))
      (a.loss_nonneg hγ.le hγ' _)
  refine ⟨sq, ?_⟩
  apply HasSum.congr_fun ((hs.sub (sq.hasSum.mul_left γ)).sub (ht.mul_left ((1 - γ) * n)))
  intro k
  rw [a.split]
  ring

/-- If the total residual is zero at an interior exponent, both kinds of
backward shifts are exactly the corresponding projections at every mode. -/
theorem exact_of_no_loss (hγ : 0 < γ) (hγ' : γ < 1)
    (h : HasSum (a.loss γ) 0) (k : ℕ) :
    (∑ i, (a.B i ^ (k + 1)) a.G) = a.K (a.q k) ∧
      ∀ i, (a.B i ^ (k + 1)) a.G = a.J i ((a.T ^ (k + 1)) a.b) := by
  have hn := a.loss_nonneg hγ.le hγ'.le
  have hz : a.loss γ k = 0 := by
    refine le_antisymm ?_ (hn k)
    simpa only [Finset.sum_singleton, h.tsum_eq] using
      h.summable.sum_le_tsum {k} (fun j _ => hn j)
  unfold loss at hz
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hγ.le (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hγ'.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hz
  have ha := (mul_eq_zero.mp hz.1).resolve_left hγ.ne'
  have hb := (mul_eq_zero.mp hz.2).resolve_left (sub_pos.mpr hγ').ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hb
  constructor
  · simpa [sub_eq_zero] using ha
  · exact fun i => by simpa [sub_eq_zero] using hb i (Finset.mem_univ i)

end Compression

end Thermal
