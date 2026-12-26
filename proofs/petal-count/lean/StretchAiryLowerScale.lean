/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryDefs
import StretchLower
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The scale of the lower bound, and the states that the walk reaches

After `s` steps the width of the queue is measured in units of `scale Θ N s`. This is the natural
scale `(4 (s + 1)) ^ (1/3)` for most of the walk, and it shrinks to a bounded size during the last
steps, because the loss `(2/3) ^ v` at the end would otherwise spoil the constant. The function
`gain` collects the sum of `1 / scale ^ 2`: the natural scale contributes `airyScale * n ^ (1/3)`
and the shrinking part a small multiple of `n ^ (1/3)` if `Θ` is large.
-/

namespace Stretched.Lower

open StretchLower

/-! ## Cube roots -/

/-- The real cube root. -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ ((1:ℝ)/3)

theorem cbrt_cube {x : ℝ} (hx : 0 ≤ x) : cbrt x ^ 3 = x := cube_rpow hx

theorem cbrt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cbrt x := Real.rpow_nonneg hx _

theorem cbrt_pos {x : ℝ} (hx : 0 < x) : 0 < cbrt x := Real.rpow_pos_of_pos hx _

theorem cbrt_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cbrt x ≤ cbrt y :=
  Real.rpow_le_rpow hx h (by norm_num)

theorem cbrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt (x * y) = cbrt x * cbrt y :=
  Real.mul_rpow hx hy

theorem cbrt_pow {x : ℝ} (hx : 0 ≤ x) : cbrt (x ^ 3) = x :=
  (pow_left_inj₀ (cbrt_nonneg (by positivity)) hx three_ne_zero).mp (cbrt_cube (by positivity))

theorem cbrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt (x + y) ≤ cbrt x + cbrt y :=
  Real.rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)

/-- The increment of the cube root over a step of length `d`, from above. -/
theorem cbrt_sub_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    cbrt (a + d) - cbrt a ≤ d / cbrt (a + d) ^ 2 := by
  have h1 := cbrt_cube ha
  have h2 := cbrt_cube (add_nonneg ha hd.le)
  have h3 := cbrt_nonneg ha
  have h4 := cbrt_pos (add_pos_of_nonneg_of_pos ha hd)
  have h5 := cbrt_mono ha (le_add_of_nonneg_right hd.le)
  rw [le_div_iff₀ (by positivity)]
  have h6 : 0 ≤ (cbrt (a + d) - cbrt a) * (cbrt (a + d) * cbrt a + cbrt a ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h5) (by positivity)
  linarith [show (cbrt (a + d) - cbrt a) * cbrt (a + d) ^ 2 +
    (cbrt (a + d) - cbrt a) * (cbrt (a + d) * cbrt a + cbrt a ^ 2) =
      cbrt (a + d) ^ 3 - cbrt a ^ 3 by ring]

/-- The increment of the cube root over a step of length `d`, from below. -/
theorem le_cbrt_sub {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    1 / cbrt (a + d) ^ 2 ≤ 3 / d * (cbrt (a + d) - cbrt a) := by
  have h1 := cbrt_cube ha
  have h2 := cbrt_cube (add_nonneg ha hd.le)
  have h3 := cbrt_nonneg ha
  have h4 := cbrt_pos (add_pos_of_nonneg_of_pos ha hd)
  have h5 := cbrt_mono ha (le_add_of_nonneg_right hd.le)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hd]
  have h6 : cbrt (a + d) * cbrt a + cbrt a ^ 2 ≤ 2 * cbrt (a + d) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr h5),
    show (cbrt (a + d) - cbrt a) * cbrt (a + d) ^ 2 +
      (cbrt (a + d) - cbrt a) * (cbrt (a + d) * cbrt a + cbrt a ^ 2) =
        cbrt (a + d) ^ 3 - cbrt a ^ 3 by ring]

/-- The constant of the natural scale: `(3/4) (12 n) ^ (1/3) = 3 (3/16) ^ (1/3) n ^ (1/3)`. -/
theorem airyScale_eq {x : ℝ} (hx : 0 ≤ x) : 3 / 4 * cbrt (4 * (3 * x)) = airyScale * cbrt x := by
  rw [show 4 * (3 * x) = 4 ^ 3 * (3 / 16 * x) by ring, cbrt_mul (by norm_num) (by positivity),
    cbrt_pow (by norm_num), cbrt_mul (by norm_num) hx, airyScale, cbrt]
  ring

/-! ## The scale -/

/-- The scale after `s` steps. The number `N - s` is the number of remaining steps up to a
constant, and the second branch is active only near the end. -/
noncomputable def scale (Θ N : ℝ) (s : ℕ) : ℝ := min (cbrt (4 * (s + 1))) (cbrt (Θ * (N - s)))

/-- A discrete primitive of `1 / scale ^ 2`. -/
noncomputable def gain (Θ N : ℝ) (s : ℕ) : ℝ := 3 / 4 * cbrt (4 * s) - 3 / Θ * cbrt (Θ * (N - s))

theorem scale_pos {Θ N : ℝ} {s : ℕ} (hΘ : 0 < Θ) (hs : s < N) : 0 < scale Θ N s :=
  lt_min (cbrt_pos (by positivity)) (cbrt_pos (mul_pos hΘ (sub_pos.mpr hs)))

theorem scale_cube_le {Θ N : ℝ} {s : ℕ} (hΘ : 0 < Θ) (hs : s < N) :
    scale Θ N s ^ 3 ≤ 4 * (s + 1) := by
  calc scale Θ N s ^ 3 ≤ cbrt (4 * (s + 1)) ^ 3 := by
        gcongr
        · exact (scale_pos hΘ hs).le
        · exact min_le_left _ _
    _ = _ := cbrt_cube (by positivity)

/-- The scale is large if neither the number of steps nor the number `N - s` is small. -/
theorem le_scale {Θ N a : ℝ} {s : ℕ} (hΘ : 1 ≤ Θ) (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : a ≤ N - s) :
    cbrt a ≤ scale Θ N s :=
  le_min (cbrt_mono ha (by linarith)) (cbrt_mono ha (by nlinarith))

/-- The scale changes slowly. -/
theorem scale_diff {Θ N : ℝ} {s : ℕ} (hΘ : 4 ≤ Θ) (hs : s + 1 ≤ N) :
    |scale Θ N (s + 1) - scale Θ N s| ≤ Θ / scale Θ N s ^ 2 := by
  have hpos := scale_pos (Θ := Θ) (N := N) (s := s) (by linarith) (by linarith)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have h1 := cbrt_sub_le (a := 4 * ((s:ℝ) + 1)) (d := 4) (by positivity) (by norm_num)
    have h2 := cbrt_mono (x := 4 * ((s:ℝ) + 1)) (y := 4 * (s + 1) + 4) (by positivity) (by linarith)
    push_cast
    rw [show 4 * ((s:ℝ) + 1 + 1) = 4 * (s + 1) + 4 by ring, abs_of_nonneg (sub_nonneg.mpr h2)]
    refine h1.trans ?_
    gcongr
    exact (min_le_left _ _).trans h2
  · have h0 : 0 ≤ Θ * (N - (s + 1)) := mul_nonneg (by linarith) (by linarith)
    have h1 := cbrt_sub_le h0 (by linarith : 0 < Θ)
    have h2 := cbrt_mono h0 (by linarith : Θ * (N - (s + 1)) ≤ Θ * (N - (s + 1)) + Θ)
    rw [show Θ * (N - (s + 1)) + Θ = Θ * (N - s) by ring] at h1 h2
    push_cast
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    refine h1.trans ?_
    gcongr
    exact min_le_right _ _

/-- One step of `gain` pays for the loss `1 / scale ^ 2`. -/
theorem gain_step {Θ N : ℝ} {s : ℕ} (hΘ : 0 < Θ) (hs : s + 1 ≤ N) :
    (1 / scale Θ N s) ^ 2 ≤ gain Θ N (s + 1) - gain Θ N s := by
  have h1 := le_cbrt_sub (a := 4 * (s:ℝ)) (d := 4) (by positivity) (by norm_num)
  have h2 := le_cbrt_sub (a := Θ * (N - (s + 1))) (mul_nonneg hΘ.le (by linarith)) hΘ
  rw [show 4 * (s:ℝ) + 4 = 4 * (s + 1) by ring] at h1
  rw [show Θ * (N - (s + 1)) + Θ = Θ * (N - s) by ring] at h2
  have h3 : (1 / scale Θ N s) ^ 2 ≤
      1 / cbrt (4 * ((s:ℝ) + 1)) ^ 2 + 1 / cbrt (Θ * (N - s)) ^ 2 := by
    rw [one_div_pow, scale]
    rcases min_choice (cbrt (4 * ((s:ℝ) + 1))) (cbrt (Θ * (N - s))) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  unfold gain
  push_cast
  linarith

/-! ## Reachable states -/

/-- Closing a slot is one of the ways to continue. -/
theorem refined_close (m j p r : ℕ) : refined m j p r ≤ refined m j (p + 1) r := by
  cases r with
  | zero => simp [refined_zero]
  | succ r => rw [refined_step]; exact Nat.le_add_right _ _

/-- Inserting a pair is one of the ways to continue. -/
theorem refined_insert (m j p r : ℕ) :
    refined m (j + 1) (p + 2) r ≤ refined m j (p + 1) (r + 1) := by
  rw [refined_step]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)

/-- Every number `v` of slots and pairs that satisfies the obvious necessary conditions is reached
from the initial state after `s` steps, with `t` pairs inserted. -/
theorem exists_reachable (s : ℕ) : ∀ t v : ℕ, 3 * t + 1 = s + v → 1 ≤ v → v ≤ 2 * s + 1 →
    ∃ m j p : ℕ, m + j = t ∧ j + (p + 1) = v ∧
      ∀ r : ℕ, refined m j (p + 1) r ≤ refined 0 0 1 (t + r) := by
  induction s with
  | zero =>
    intro t v h h1 h2
    refine ⟨0, 0, 0, by omega, by omega, fun r => ?_⟩
    rw [show t + r = r by omega]
  | succ s ih =>
    intro t v h h1 h2
    by_cases hv : 3 ≤ v
    · obtain ⟨m, j, p, hm, hj, hr⟩ := ih (t - 1) (v - 2) (by omega) (by omega) (by omega)
      refine ⟨m, j + 1, p + 1, by omega, by omega, fun r => (refined_insert m j p r).trans ?_⟩
      rw [show t + r = t - 1 + (r + 1) by omega]
      exact hr (r + 1)
    · obtain ⟨m, j, p, hm, hj, hr⟩ := ih t (v + 1) (by omega) (by omega) (by omega)
      cases p with
      | succ p => exact ⟨m, j, p, hm, by omega, fun r => (refined_close m j _ r).trans (hr r)⟩
      | zero =>
        refine ⟨t, 0, v - 1, by omega, by omega, fun r => ?_⟩
        refine le_trans (le_of_eq ?_) ((refined_close m j 0 r).trans (hr r))
        rw [refined_start, show v - 1 + 1 = j by omega]
        cases r with
        | zero => rw [refined_zero, stageCount_zero_right]
        | succ r => rw [refined_no_slot, hm]

/-- A state from which the comparison starts: `s` is as large as required, and the rescaled width
is close to a given position `x`. -/
theorem exists_start {x δ A : ℝ} (hδ : 0 < δ) (hδx : δ ≤ x) (hA : 0 ≤ A) :
    ∃ s t v : ℕ, 3 * t + 1 = s + v ∧ 1 ≤ v ∧ v ≤ 2 * s + 1 ∧ A ≤ cbrt s ∧
      x - δ < v / cbrt (4 * (s + 1)) ∧ v / cbrt (4 * (s + 1)) ≤ x := by
  have hx : 0 < x := hδ.trans_le hδx
  set B := A + x + 2 + 3 / δ with hB
  have hδ' : 0 < 3 / δ := by positivity
  have hB0 : 0 < B := by positivity
  obtain ⟨s, hs⟩ := exists_nat_ge (B ^ 3)
  have hs1 : B ≤ cbrt s := by
    rw [← cbrt_pow hB0.le]
    exact cbrt_mono (by positivity) hs
  have hsY : cbrt s ≤ cbrt (4 * ((s:ℝ) + 1)) :=
    cbrt_mono (by positivity) (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
  have hY3 := cbrt_cube (x := 4 * ((s:ℝ) + 1)) (by positivity)
  set Y := cbrt (4 * ((s:ℝ) + 1))
  have hY0 : 0 < Y := by linarith
  have h3Y : 3 ≤ δ * Y := by
    calc 3 = δ * (3 / δ) := by field_simp
      _ ≤ δ * Y := by gcongr; linarith
  have hxY : δ * Y ≤ x * Y := by gcongr
  have hs0 : (1:ℝ) ≤ s := by
    have : 1 ≤ B ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- the number of pairs is the largest one that keeps the width below `x * Y`
  set t := ⌊((s:ℝ) - 1 + x * Y) / 3⌋₊ with ht
  have ht1 := Nat.floor_le (a := ((s:ℝ) - 1 + x * Y) / 3) (by positivity [sub_nonneg.mpr hs0])
  have ht2 := Nat.lt_floor_add_one (((s:ℝ) - 1 + x * Y) / 3)
  rw [← ht] at ht1 ht2
  have hst : s < 3 * t + 1 := by
    have : (s:ℝ) < 3 * t + 1 := by linarith
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt hst
  have hv' : 3 * (t:ℝ) + 1 = s + (v + 1 : ℕ) := by
    have : 3 * t + 1 = s + (v + 1) := by omega
    exact_mod_cast this
  refine ⟨s, t, v + 1, by omega, by omega, ?_, by linarith, ?_, ?_⟩
  · have h1 : ((v + 1 : ℕ) : ℝ) ≤ 2 * s + 1 := by
      have h2 : x + 2 ≤ Y := by linarith
      nlinarith [mul_nonneg hY0.le (mul_nonneg hY0.le (sub_nonneg.mpr h2)), mul_pos hx hY0]
    exact_mod_cast h1
  · rw [lt_div_iff₀ hY0]
    linarith
  · rw [div_le_iff₀ hY0]
    linarith

end Stretched.Lower
