/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeMoment

@[expose] public section

/-!
# Joint entropy of a shifted equilibrium
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ} {a : ℂ}

theorem shifted_energy (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1) :
    pairing ν (fun z => n * poissonP a z) (fun z => n * poissonP a z) =
      (n : ℝ) ^ 2 * (-log (1 - ‖a‖ ^ 2)) := by
  have diag : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (numerator ha).le]
  cases n with
  | zero => omega
  | succ m =>
    have hp : pool m a a = fun z => ((m.succ : ℕ) : ℝ) * poissonP a z := by
      funext z
      unfold pool poissonP
      push_cast
      ring
    rw [← hp, pool_energy hν m ha ha, diag]
    push_cast
    ring

theorem shifted_joint (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (ha : ‖a‖ < 1) {P : (Fin n → Circle) → ℝ}
    (d : CircleData ν P (fun z => n * poissonP a z))
    (hf : deficit ν γ P (fun z => n * poissonP a z) = 0) :
    Stability.joint ν γ P = n * (1 - γ + γ * n) * (-log (1 - ‖a‖ ^ 2)) := by
  have he := shifted_energy hν hn ha
  unfold pairing at he
  rw [deficit_eq ν γ hn, shifted_marginal hν hn ha d, he] at hf
  linarith only [hf]

end Thermal.Stability.Rate
