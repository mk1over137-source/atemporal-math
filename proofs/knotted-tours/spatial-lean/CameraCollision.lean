/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraDepth
import Mathlib.Tactic.LinearCombination

/-! # Separating intersection times using a polynomial in the projected coordinates -/

open PlaneNull
namespace TourObservable
noncomputable section

/-- Twice the oriented area in the viewing plane. -/
def sideArea (p q r : Point) : ℝ :=
  (q 0 - p 0)*(r 1 - p 1) - (q 1 - p 1)*(r 0 - p 0)

/-- The determinant testing the intersection parameters of CD and EF on AB. -/
def tripleTest (a b c d e f : Point) : ℝ :=
  sideArea c d a * sideArea e f b - sideArea c d b * sideArea e f a

variable {n : ℕ} {x : Fin n → Point} {i j k l : Fin n}

theorem slope_ne (hp : Projected x) (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k) :
    slope (x i,x j) ≠ slope (x k,x l) := by
  intro h
  apply hp.off i j k l hi hj hk
  have hu : slope (x k,x l) * (x l 0 - x k 0) = x l 1 - x k 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hp.distinct.ne hk))
  rw [h,hu]
  abel

private theorem area_cut (a b c d z : Point) (h : slope (a,b) ≠ slope (c,d))
    (hd : d 0 ≠ c 0) (hz : z 1 = slope (a,b)*z 0 + intercept (a,b)) :
    sideArea c d z =
      (d 0 - c 0) * (slope (a,b) - slope (c,d)) * (z 0 - cut (a,b) (c,d)) := by
  have he := div_mul_cancel₀ (intercept (c,d) - intercept (a,b)) (sub_ne_zero.mpr h)
  rw [← cut] at he
  have hl : slope (c,d) * (d 0 - c 0) = d 1 - c 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
  have hi : intercept (c,d) = c 1 - slope (c,d)*c 0 := rfl
  rw [sideArea,hz,← hl]
  linear_combination (d 0 - c 0) * (he + hi)

theorem cut_collision {a b c d e f : Point}
    (hb : b 0 ≠ a 0) (hd : d 0 ≠ c 0) (hf : f 0 ≠ e 0)
    (h : slope (a,b) ≠ slope (c,d)) (g : slope (a,b) ≠ slope (e,f))
    (he : cut (a,b) (c,d) = cut (a,b) (e,f)) :
    tripleTest a b c d e f = 0 := by
  have ha : a 1 = slope (a,b)*a 0 + intercept (a,b) := by
    change _ = _ + (a 1 - slope (a,b)*a 0)
    ring
  have hy : b 1 = slope (a,b)*b 0 + intercept (a,b) := by
    have hs : slope (a,b)*(b 0 - a 0) = b 1 - a 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hb)
    linarith
  rw [tripleTest,area_cut a b c d _ h hd ha,area_cut a b c d _ h hd hy,
    area_cut a b e f _ g hf ha,area_cut a b e f _ g hf hy,he]
  ring

end
end TourObservable
