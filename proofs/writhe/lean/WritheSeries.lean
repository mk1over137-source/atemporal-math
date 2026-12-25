import WritheLimit
import WritheBlocks

/-!
# The generating function

Proposition 7, as an identity of formal power series. The denominator has constant coefficient
one, so it determines the series.
-/

namespace Writhe

open Letter PowerSeries

/-- `E`, the sum over the blocks with `m` even. -/
noncomputable def Param.even (p : Param) : ℂ⟦X⟧ :=
  .mk fun k => if 2 ≤ k ∧ Even k then ((2 * Real.cos ((k - 2 : ℝ) * p.μ - p.β) : ℝ) : ℂ) else 0

/-- `O`, the sum over the blocks with `m` odd. -/
noncomputable def Param.odd (p : Param) : ℂ⟦X⟧ :=
  .mk fun k => if 2 ≤ k ∧ Odd k then ((2 * Real.cos ((k - 2 : ℝ) * p.μ - p.β) : ℝ) : ℂ) else 0

/-- The sums over all words, from a given state. -/
noncomputable def Param.series (p : Param) (x : St) : ℂ⟦X⟧ :=
  .mk fun n => 2 ^ n * (avg p)^[n] p.outer x

theorem Param.series_eq (p : Param) (x : St) : p.series x = C (p.outer x)
    + X * (C (cis (p.phase R x)) * p.series (next R x)
      + C (cis (p.phase L x)) * p.series (next L x)) := by
  ext n
  cases n with
  | zero => simp [Param.series]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, Param.series, Param.series,
      Param.series, coeff_mk, coeff_mk, coeff_mk, Function.iterate_succ_apply', avg, act, act,
      coeff_C, if_neg (by omega)]
    ring

/-- The geometric series of `r² X²`. -/
noncomputable def geometric (r : ℂ) : ℂ⟦X⟧ := .mk fun k => if Even k then r ^ k else 0

theorem geometric_eq (r : ℂ) : geometric r * (1 - C (r ^ 2) * X ^ 2) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, show geometric r * (C (r ^ 2) * X ^ 2)
    = C (r ^ 2) * (geometric r * X ^ 2) by ring, coeff_C_mul, coeff_mul_X_pow', geometric,
    coeff_mk, coeff_mk, coeff_one]
  rcases k with _ | _ | k
  · simp
  · simp
  · by_cases hk : Even k <;> simp [Nat.even_add_one, hk, pow_succ]
    ring

theorem cis_natCast_mul (k : ℕ) (r : ℝ) : cis (k * r) = cis r ^ k := by
  rw [cis, cis, ← Complex.exp_nat_mul]; push_cast; ring_nf

theorem two_cos (r : ℝ) : ((2 * Real.cos r : ℝ) : ℂ) = cis r + cis (-r) := (cis_add_cis_neg r).symm

theorem Param.even_eq (p : Param) : p.even = X ^ 2 * (C (cis (-p.β)) * geometric (cis p.μ)
    + C (cis p.β) * geometric (cis (-p.μ))) := by
  ext k
  rw [Param.even, coeff_mk, coeff_X_pow_mul']
  by_cases hk : 2 ≤ k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [if_pos hk, Nat.add_sub_cancel, map_add, coeff_C_mul, coeff_C_mul, geometric, geometric,
      coeff_mk, coeff_mk]
    by_cases h : Even k
    · have h' : Even (k + 2) := by simpa [Nat.even_add_one] using h
      rw [if_pos ⟨hk, h'⟩, if_pos h, if_pos h, two_cos, ← cis_natCast_mul, ← cis_natCast_mul,
        ← cis_add, ← cis_add]
      push_cast
      ring_nf
    · have h' : ¬Even (k + 2) := by simpa [Nat.even_add_one] using h
      rw [if_neg fun h => h' h.2, if_neg h, if_neg h]; ring
  · rw [if_neg hk, if_neg fun h => hk h.1]

theorem Param.odd_eq (p : Param) : p.odd = X ^ 3 * (C (cis (-p.β) * cis p.μ) * geometric (cis p.μ)
    + C (cis p.β * cis (-p.μ)) * geometric (cis (-p.μ))) := by
  ext k
  rw [Param.odd, coeff_mk, coeff_X_pow_mul']
  by_cases hk : 3 ≤ k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [if_pos hk, Nat.add_sub_cancel, map_add, coeff_C_mul, coeff_C_mul, geometric, geometric,
      coeff_mk, coeff_mk]
    by_cases h : Even k
    · have h' : Odd (k + 3) := by
        rw [← Nat.not_even_iff_odd]; simpa [Nat.even_add_one] using h
      rw [if_pos ⟨by omega, h'⟩, if_pos h, if_pos h, two_cos, mul_assoc, mul_assoc, ← pow_succ',
        ← pow_succ', ← cis_natCast_mul, ← cis_natCast_mul, ← cis_add, ← cis_add]
      push_cast
      ring_nf
    · have h' : ¬Odd (k + 3) := by
        rw [Nat.not_odd_iff_even]; simpa [Nat.even_add_one] using h
      rw [if_neg fun h => h' h.2, if_neg h, if_neg h]; ring
  · rw [if_neg hk, if_neg]
    rintro ⟨h1, h2⟩
    have : k = 2 := by omega
    subst this
    exact absurd h2 (by decide)

theorem sgn_not (s : Bool) : sgn (!s) = -sgn s := by cases s <;> rfl

theorem Param.weights (p : Param) (s : Bool) :
    cis (p.phase R (.b, s)) = cis (-p.β / 2) * cis (-(p.γ * sgn s) / 2) ∧
    cis (p.phase R (.c, s)) = cis (-p.β / 2) * cis (-(p.γ * sgn s) / 2) ∧
    cis (p.phase R (.d, s)) = cis (-p.μ) ∧
    cis (p.phase L (.b, s)) = cis p.μ ∧
    cis (p.phase L (.c, s)) = cis (p.β / 2) * cis (-(p.γ * sgn s) / 2) ∧
    cis (p.phase L (.d, s)) = cis (p.β / 2) * cis (-(p.γ * sgn s) / 2) := by
  simp only [← cis_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> simp [Param.phase, dM, dD, dT] <;> ring

theorem C_cis_mul (r t : ℝ) : (C (cis (r + t)) : ℂ⟦X⟧) = C (cis r) * C (cis t) := by
  rw [cis_add, map_mul]

/-- The transfer matrix of the blocks. -/
theorem Param.transfer (p : Param) (s : Bool) : p.series (.c, s) = C (cis (-(p.γ * sgn s) / 2))
    + C (cis (-(p.γ * sgn s))) * p.even * p.series (.c, s) + p.odd * p.series (.c, !s) := by
  have u1 := p.series_eq (.b, s)
  have u2 := p.series_eq (.b, !s)
  have v1 := p.series_eq (.d, s)
  have v2 := p.series_eq (.d, !s)
  have f1 := p.series_eq (.c, s)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := p.weights s
  obtain ⟨b1, -, b3, b4, -, b6⟩ := p.weights !s
  simp only [next, a1, a2, a3, a4, a5, a6, b1, b3, b4, b6, Bool.not_not, sgn_not,
    Param.outer, if_true, map_mul, map_zero, zero_add, reduceCtorEq, if_false] at u1 u2 v1 v2 f1
  have hg : (C (cis (-(p.γ * sgn s) / 2)) : ℂ⟦X⟧)
      * C (cis (-(p.γ * ((-sgn s : ℤ) : ℝ)) / 2)) = 1 := by
    rw [← C_cis_mul]; push_cast; ring_nf; simp [cis_zero]
  have hG := geometric_eq (cis p.μ)
  have hG' := geometric_eq (cis (-p.μ))
  have e1 : (C (cis (-(p.γ * sgn s))) : ℂ⟦X⟧) = C (cis (-(p.γ * sgn s) / 2)) ^ 2 := by
    rw [pow_two, ← C_cis_mul]; ring_nf
  have e2 : (C (cis (-p.β)) : ℂ⟦X⟧) = C (cis (-p.β / 2)) ^ 2 := by
    rw [pow_two, ← C_cis_mul]; ring_nf
  have e3 : (C (cis p.β) : ℂ⟦X⟧) = C (cis (p.β / 2)) ^ 2 := by
    rw [pow_two, ← C_cis_mul]; ring_nf
  rw [p.even_eq, p.odd_eq, e1]
  simp only [map_mul, map_pow] at hG hG' ⊢
  rw [e2, e3]
  generalize (C (cis (-(p.γ * sgn s) / 2)) : ℂ⟦X⟧) = g at *
  generalize (C (cis (-(p.γ * ((-sgn s : ℤ) : ℝ)) / 2)) : ℂ⟦X⟧) = g' at *
  generalize (C (cis (-p.β / 2)) : ℂ⟦X⟧) = h at *
  generalize (C (cis (p.β / 2)) : ℂ⟦X⟧) = h' at *
  generalize (C (cis p.μ) : ℂ⟦X⟧) = m at *
  generalize (C (cis (-p.μ)) : ℂ⟦X⟧) = m' at *
  generalize geometric (cis p.μ) = G at *
  generalize geometric (cis (-p.μ)) = G' at *
  generalize p.series (.c, s) = f at *
  generalize p.series (.c, !s) = f' at *
  generalize p.series (.b, s) = u at *
  generalize p.series (.b, !s) = u' at *
  generalize p.series (.d, s) = v at *
  generalize p.series (.d, !s) = v' at *
  have hu : u = G * (X * (h * g * f) + X ^ 2 * (m * h * g' * f')) := by
    linear_combination G * (u1 + X * m * u2) - u * hG
  have hv : v = G' * (X * (h' * g * f) + X ^ 2 * (m' * h' * g' * f')) := by
    linear_combination G' * (v1 + X * m' * v2) - v * hG'
  linear_combination f1 + X * h * g * hu + X * h' * g * hv
    + X ^ 3 * f' * (h ^ 2 * m * G + h' ^ 2 * m' * G') * hg

theorem Param.series_sum (p : Param) : PowerSeries.mk (charSum p)
    = ∑ s, C (cis (-(p.γ * sgn s) / 2)) * p.series (.c, s) := by
  ext n
  rw [coeff_mk, charSum_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, Param.series, coeff_mk]; ring

/-- Proposition 7. The generating function of `(M, ξ, λ)`. -/
theorem generating_function (p : Param) :
    PowerSeries.mk (charSum p)
        * (1 - 2 * p.even * C (Real.cos p.γ : ℂ) + p.even ^ 2 - p.odd ^ 2)
      = 2 * C (Real.cos p.γ : ℂ) - 2 * p.even + 2 * p.odd := by
  have h1 := p.transfer true
  have h2 := p.transfer false
  have hc : (2 : ℂ⟦X⟧) * C (Real.cos p.γ : ℂ) = C (cis p.γ) + C (cis (-p.γ)) := by
    rw [← map_add, ← two_cos]; push_cast; rw [map_mul]; rfl
  have t1 : (sgn true : ℝ) = 1 := by simp [sgn]
  have t2 : (sgn false : ℝ) = -1 := by simp [sgn]
  have e1 : (C (cis p.γ) : ℂ⟦X⟧) = C (cis (p.γ / 2)) ^ 2 := by
    rw [pow_two, ← C_cis_mul]; ring_nf
  have e2 : (C (cis (-p.γ)) : ℂ⟦X⟧) = C (cis (-p.γ / 2)) ^ 2 := by
    rw [pow_two, ← C_cis_mul]; ring_nf
  have hg : (C (cis (p.γ / 2)) : ℂ⟦X⟧) * C (cis (-p.γ / 2)) = 1 := by
    rw [← C_cis_mul]; ring_nf; simp [cis_zero]
  rw [show (1 : ℂ⟦X⟧) - 2 * p.even * C (Real.cos p.γ : ℂ) + p.even ^ 2 - p.odd ^ 2
    = 1 - p.even * (2 * C (Real.cos p.γ : ℂ)) + p.even ^ 2 - p.odd ^ 2 by ring, hc, e1, e2,
    p.series_sum, Fintype.sum_bool]
  simp only [t1, t2, mul_one, mul_neg, neg_neg, Bool.not_true, Bool.not_false] at h1 h2 ⊢
  rw [e1] at h2
  rw [e2] at h1
  generalize (C (cis (p.γ / 2)) : ℂ⟦X⟧) = g at *
  generalize (C (cis (-p.γ / 2)) : ℂ⟦X⟧) = g' at *
  generalize p.series (.c, true) = f at *
  generalize p.series (.c, false) = f' at *
  generalize p.even = E at *
  generalize p.odd = O at *
  have k1 : f * (1 - E * (g ^ 2 + g' ^ 2) + E ^ 2 - O ^ 2) = g' * (1 - g ^ 2 * E) + O * g := by
    linear_combination (1 - g ^ 2 * E) * h1 + O * h2 - f * E ^ 2 * (g * g' + 1) * hg
  have k2 : f' * (1 - E * (g ^ 2 + g' ^ 2) + E ^ 2 - O ^ 2) = g * (1 - g' ^ 2 * E) + O * g' := by
    linear_combination (1 - g' ^ 2 * E) * h2 + O * h1 - f' * E ^ 2 * (g * g' + 1) * hg
  linear_combination g' * k1 + g * k2 + (2 * O - 2 * E * (g * g' + 1)) * hg

/-- The number of words, as a series. -/
theorem card_series : PowerSeries.mk (fun n => ((W n).card : ℚ)) * ((1 - 2 * X) * (1 + X))
    = 1 - X := by
  have h (n : ℕ) : ((W (n + 2)).card : ℚ) = (W (n + 1)).card + 2 * (W n).card := by
    have a (n : ℕ) : 3 * ((W n).card : ℚ) = 2 ^ n + 2 * (-1) ^ n := by exact_mod_cast card_W n
    linear_combination (1 / 3) * a (n + 2) - (1 / 3) * a (n + 1) - (2 / 3) * a n
  rw [show (1 - 2 * X) * (1 + X) = (1 : ℚ⟦X⟧) - X - C 2 * X ^ 2 by
    rw [show (C 2 : ℚ⟦X⟧) = 2 from rfl]; ring, mul_sub, mul_sub, mul_one,
    show PowerSeries.mk (fun n => ((W n).card : ℚ)) * (C 2 * X ^ 2)
      = C 2 * (PowerSeries.mk (fun n => ((W n).card : ℚ)) * X ^ 2) by ring]
  ext n
  rcases n with _ | _ | n
  · simp [show (W 0).card = 1 by decide]
  · simp [coeff_mul_X_pow', coeff_succ_mul_X, coeff_one, coeff_X, show (W 0).card = 1 by decide,
      show (W 1).card = 0 by decide]
  · simp only [map_sub, coeff_mk, coeff_succ_mul_X, coeff_C_mul, coeff_mul_X_pow', coeff_one,
      coeff_X, h n]
    simp

end Writhe
