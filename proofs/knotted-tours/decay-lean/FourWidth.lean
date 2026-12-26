/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choosing the number of differences from the frequency -/
namespace FourWalk
noncomputable section

/-- The number of differences in each of the four windows. -/
def width (u : ℝ) : ℕ := max 1 ⌊Real.sqrt (1/(256*u))⌋₊

theorem width_pos (u : ℝ) : 0 < width u := Nat.succ_le_iff.mp (le_max_left 1 _)

theorem width_unit {u : ℝ} (h : 1/256 ≤ u) : width u = 1 := by
  have hu : 0 < u := by linarith
  have hb : 1/(256*u) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs : Real.sqrt (1/(256*u)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hb
  exact max_eq_left (by exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans hs)

theorem width_bounds {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/256) :
    1/1024 ≤ u*(width u:ℝ)^2 ∧ u*(width u:ℝ)^2 ≤ 1/256 := by
  let a := Real.sqrt (1/(256*u))
  have ha : 1 ≤ a := by
    have h : 1 ≤ 1/(256*u) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    simpa [a] using Real.sqrt_le_sqrt h
  have hm : (width u:ℝ) ≤ a := by
    rw [width,Nat.cast_max,Nat.cast_one]
    exact max_le ha (Nat.floor_le (Real.sqrt_nonneg _))
  have hm' : a ≤ 2*(width u:ℝ) := by
    have hp : 1 ≤ (width u:ℝ) := by exact_mod_cast (show 1 ≤ width u from width_pos u)
    have hq : (⌊a⌋₊ : ℝ) ≤ width u := by exact_mod_cast (le_max_right 1 ⌊a⌋₊)
    linarith [Nat.lt_floor_add_one a]
  have he : u*a^2 = 1/256 := by
    rw [show a^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 1/(256*u))]
    field_simp
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ a) hm' 2) hu.le]
  · linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hu.le]

end
end FourWalk
