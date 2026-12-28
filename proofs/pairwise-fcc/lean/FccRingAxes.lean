module

public import FccRingDefs

/-!
# Coordinates on a contact circle

The two contact vectors and a scaled normal form a basis of three-space.
The inverse chart uses the sign of the normal coordinate to select the semicircle.
-/

@[expose] public section

noncomputable section

open Real
namespace Fcc.Goel.Ring

/-- The coordinate cross product supplies the normal with exactly the required length. -/
theorem makeAxes {v u : E3} (hv : inner ℝ v v = 1) (hu : inner ℝ u u = 1)
    (h : inner ℝ v u = 1/2) : ∃ n, Axes v u n := by
  let n : E3 := !₂[v 1 * u 2 - v 2 * u 1, v 2 * u 0 - v 0 * u 2, v 0 * u 1 - v 1 * u 0]
  refine ⟨n, hv, hu, h, ?_, ?_, ?_⟩
  · simp [inner_three, n]
    ring
  · simp [inner_three, n]
    ring
  · calc
      inner ℝ n n = inner ℝ v v * inner ℝ u u - inner ℝ v u ^ 2 := by
        simp only [inner_three]
        simp [n]
        ring
      _ = 3/4 := by rw [hv, hu, h]; norm_num

/-- Every vector has coordinates on the two contacts and the normal. -/
private theorem Axes.coordinates {v u n : E3} (f : Axes v u n) (p : E3) :
    ∃ c d s : ℝ, c • u + d • v + s • n = p := by
  let L := LinearMap.toSpanSingleton ℝ E3
  let F : (ℝ × ℝ) × ℝ →ₗ[ℝ] E3 := ((L u).coprod (L v)).coprod (L n)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, d⟩, s⟩ he
    change c • u + d • v + s • n = 0 at he
    have hv := congrArg (inner ℝ v) he
    have hu := congrArg (inner ℝ u) he
    have hn := congrArg (inner ℝ n) he
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, real_inner_comm v u,
      real_inner_comm v n, real_inner_comm u n, f.uu, f.vv, f.nn, f.vu, f.vn, f.un] at hv hu hn
    exact Prod.ext (Prod.ext (show c = 0 by linarith) (show d = 0 by linarith))
      (show s = 0 by linarith)
  have hd : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E3 := by
    simp [Module.finrank_prod, E3]
  obtain ⟨⟨⟨c, d⟩, s⟩, he⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj p
  exact ⟨c, d, s, he⟩

/-- Form the inner product from the six Gram equations. -/
private theorem Axes.dot {v u n : E3} (f : Axes v u n) (a b c d e g : ℝ) :
    inner ℝ (a • u + b • v + c • n) (d • u + e • v + g • n) =
      a * d + b * e + (a * e + b * d) / 2 + 3 * c * g / 4 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u, real_inner_comm v n, real_inner_comm u n,
    f.uu, f.vv, f.nn, f.vu, f.vn, f.un]
  ring

/-- Recover an angle in the half-open period from its cosine and signed sine. -/
private theorem signedAngle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 2 * π ∧ cos t = c ∧ sin t = s := by
  have hc := cos_arccos (x := c) (by nlinarith [sq_nonneg s]) (by nlinarith [sq_nonneg s])
  have hs : sin (arccos c) = |s| := by
    rw [sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq_eq_abs]
  rcases le_or_gt 0 s with hp | hn
  · exact ⟨arccos c, arccos_nonneg c, by linarith [arccos_le_pi c, pi_pos], hc,
      hs.trans (abs_of_nonneg hp)⟩
  · have ha : 0 < arccos c := arccos_pos.mpr (by nlinarith [sq_pos_of_neg hn])
    refine ⟨2 * π - arccos c, by linarith [arccos_le_pi c, pi_pos], by linarith, ?_, ?_⟩
    · rw [cos_two_pi_sub, hc]
    · rw [sin_two_pi_sub, hs, abs_of_neg hn, neg_neg]

/-- The chart covers every unit vector at the specified contact angle from the pole. -/
theorem angleExists {v u n p : E3} (f : Axes v u n)
    (hp : inner ℝ p p = 1) (h : inner ℝ v p = 1/2) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 2 * π ∧ turn v u n t = p := by
  obtain ⟨c, d, s, rfl⟩ := f.coordinates p
  simp only [inner_add_right, real_inner_smul_right, f.vu, f.vv, f.vn] at h
  have hd : d = (1 - c) / 2 := by linarith
  rw [f.dot, hd] at hp
  obtain ⟨t, ht, ht', hc, hs⟩ := signedAngle (c := c) (s := s) (by nlinarith)
  exact ⟨t, ht, ht', by rw [turn, hc, hs, hd]⟩

/-- At angle zero the chart returns its base vector. -/
lemma turnZero (v u n : E3) : turn v u n 0 = u := by
  simp [turn]

/-- The inner product is determined by the difference of the angular parameters. -/
theorem turnDot {v u n : E3} (f : Axes v u n) (x y : ℝ) :
    inner ℝ (turn v u n x) (turn v u n y) = (1 + 3 * cos (x-y))/4 := by
  unfold turn
  rw [f.dot, cos_sub]
  ring

/-- Moving the base vector and the tangent together preserves the frame equations. -/
theorem turnAxes {v u n : E3} (f : Axes v u n) (x : ℝ) :
    Axes v (turn v u n x) (turnN v u n x) := by
  refine ⟨f.vv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [turnDot f, sub_self, cos_zero]
    norm_num
  · simp only [turn, inner_add_right, real_inner_smul_right, f.vu, f.vv, f.vn]
    ring
  · simp only [turnN, inner_sub_right, real_inner_smul_right, f.vu, f.vv, f.vn]
    ring
  · simp only [turn, turnN, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v u, real_inner_comm v n, real_inner_comm u n,
      f.uu, f.vv, f.nn, f.vu, f.vn, f.un]
    ring
  · simp only [turnN, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v u, real_inner_comm v n, real_inner_comm u n,
      f.uu, f.vv, f.nn, f.vu, f.vn, f.un]
    linarith [sin_sq_add_cos_sq x]

/-- Successive changes of base add their parameters even for arbitrary input vectors. -/
theorem turnAdd (v u n : E3) (x y : ℝ) :
    turn v (turn v u n x) (turnN v u n x) y = turn v u n (x+y) := by
  ext i
  simp [turn, turnN, cos_add, sin_add]
  ring

end Fcc.Goel.Ring
