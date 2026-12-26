/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude (Anthropic) wrote this Lean proof for the Hamiltonian knots manuscript.
It uses the modules developed by OpenAI Codex that are imported below.
-/

import FourComplete

/-! # The exponent 1/22 from windows above a threshold

The theorem `all_tours` asks for the four-window representation whenever
n²‖t‖ is at least one, for sizes above a bound. The manuscript constructs the
windows only when n²‖t‖ exceeds a large absolute constant. The version here asks
for them only then. Its constants are also chosen before the family of functions,
so they are uniform over embeddings. Use this version for the manuscript.
-/

open Trigap
open scoped BigOperators
namespace FourWalk

/-- The decay bound for any family of complex numbers `φ n t` of modulus at most one
that has the four-window representation `TourWindows` whenever n²‖t‖ ≥ Z, where ‖t‖ is
the distance from t to the integers. The constants depend only on c and Z. No tour and no
knot invariant occurs here. That the characteristic function of a₂ on straight tours has
such a representation is a hypothesis, proved only in the manuscript. -/
theorem all_tours_large {c : ℝ} (hc : 0 < c) (Z : ℝ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ φ : ℕ → ℝ → ℂ, (∀ n t, ‖φ n t‖ ≤ 1) →
      (∀ (n : ℕ) (t : ℝ), 0 < n → 0 < |t - (round t:ℝ)| → Z ≤ (n:ℝ)^2 * |t - (round t:ℝ)| →
        TourWindows c n t (φ n t)) →
      ∀ n t, ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/22:ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := tour_decay hc
  let B := (max Z 1) ^ (1/22:ℝ)
  have hB : 1 ≤ B := Real.one_le_rpow (le_max_right _ _) (by norm_num)
  refine ⟨max C (Real.exp (d * B)), d, lt_max_of_lt_left hC, hd, ?_⟩
  intro φ hφ hw n t
  have h0 : 0 ≤ (n:ℝ)^2 * |t - (round t:ℝ)| := by positivity
  rcases le_or_gt (((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/22:ℝ)) B with hy | hy
  · refine (hφ n t).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hy hd.le]
  · have hz : max Z 1 < (n:ℝ)^2 * |t - (round t:ℝ)| := by
      by_contra! hle
      exact absurd (Real.rpow_le_rpow h0 hle (by norm_num : (0:ℝ) ≤ 1/22)) (not_le.mpr hy)
    have hz1 : 1 < (n:ℝ)^2 * |t - (round t:ℝ)| := lt_of_le_of_lt (le_max_right _ _) hz
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num at hz1
      · exact hn
    have ht : 0 < |t - (round t:ℝ)| := by
      rcases (abs_nonneg (t - (round t:ℝ))).eq_or_lt with he | he
      · rw [← he] at hz1; norm_num at hz1
      · exact he
    obtain ⟨Ω,hΩ,ne,g,m,f,bad,hx,hm,hb,hf,hcost,he⟩ :=
      hw n t hn ht ((le_max_left _ _).trans hz.le)
    have hg : 0 < g := by
      rw [hx]; exact Nat.floor_pos.mpr (hB.trans hy.le)
    rw [he]
    exact (h hn ht hm hg hx f bad hb hf hcost).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end FourWalk
