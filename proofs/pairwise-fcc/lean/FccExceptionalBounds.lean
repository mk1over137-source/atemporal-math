module

public import FccRingDefs

/-!
# The two corners of an exceptional gap

The neighboring gaps need only satisfy the open ordinary bounds or equal the
exceptional angle. Reflecting the second coordinate in the bisector plane
gives the strict upper bound even when the two neighboring angles coincide.
-/

@[expose] public section

open Real

namespace Fcc.Goel.Ring

/-- Inner product of the two inward turns at the ends of an exceptional gap. -/
noncomputable def cornerDot (x y : ℝ) : ℝ :=
  cos x * cos y + (cos x * (1 - cos y) + cos y * (1 - cos x)) / 4 +
    (1 - cos x) * (1 - cos y) * (1 + 3 * cos exceptional) / 16 +
    3 * sin exceptional * ((1 - cos x) * sin y + (1 - cos y) * sin x) / 8 -
    3 * cos exceptional * sin x * sin y / 4

/-- Coordinate along the horizontal bisector. -/
private noncomputable def bisector (x : ℝ) : ℝ := √2 * (1 - cos x) / 12 + 5 * sin x / 6

/-- Signed coordinate perpendicular to the bisector plane. -/
private noncomputable def transverse (x : ℝ) : ℝ := 5 * (1 - cos x) / 12 - √2 * sin x / 6

/-- Coordinate along the central direction of the original gap. -/
private noncomputable def vertical (x : ℝ) : ℝ := (1 + 3 * cos x) / 4

/-- The second endpoint's transverse coordinate is reflected. -/
private theorem cornerDot_eq (x y : ℝ) :
    cornerDot x y = bisector x * bisector y - transverse x * transverse y +
      vertical x * vertical y := by
  unfold cornerDot bisector transverse vertical
  rw [cos_exceptional, sin_exceptional]
  linear_combination (sin x * sin y / 36 - (1 - cos x) * (1 - cos y) / 144) *
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The three coordinates represent a unit vector at every angle. -/
private theorem corner_unit (x : ℝ) :
    bisector x ^ 2 + transverse x ^ 2 + vertical x ^ 2 = 1 := by
  unfold bisector transverse vertical
  linear_combination (3 / 4) * sin_sq_add_cos_sq x +
    ((1 - cos x) ^ 2 / 144 + sin x ^ 2 / 36) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Rational bounds used in both the ordinary and the mixed case. -/
private theorem corner_sine {x : ℝ} (h : beta < x ∧ x < 2 * π / 3) :
    173 / 200 < sin x ∧ 6 / 5 < √2 * sin x ∧ √2 * sin x < 10 / 7 := by
  obtain ⟨lo, hi⟩ := sin_of_ordinary_range h.1 h.2
  have two : 141 / 100 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have three : 173 / 100 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have sx : 173 / 200 < sin x := by linarith only [lo, three]
  refine ⟨sx, ?_, ?_⟩
  · have prod := mul_le_mul two.le sx.le (by norm_num) (sqrt_nonneg _)
    linarith only [prod]
  · have upper : √2 < 10 / 7 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [upper, mul_le_mul_of_nonneg_left hi (sqrt_nonneg 2)]

/-- Each ordinary endpoint is close to the bisector and on its prescribed side. -/
private theorem corner_coordinates {x : ℝ} (h : beta < x ∧ x < 2 * π / 3) :
    6 / 7 < bisector x ∧ 0 < transverse x ∧ transverse x < 3 / 7 ∧ |vertical x| < 1 / 8 := by
  obtain ⟨lo, hi⟩ := cos_of_ordinary_range h.1 h.2
  obtain ⟨sx, sl, su⟩ := corner_sine h
  have two : 141 / 100 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have prod := mul_le_mul two.le (show 7 / 6 ≤ 1 - cos x by linarith) (by norm_num)
    (sqrt_nonneg _)
  unfold bisector transverse vertical
  rw [abs_lt]
  exact ⟨by linarith only [prod, sx], by linarith only [hi, su], by linarith only [lo, sl],
    by linarith only [lo], by linarith only [hi]⟩

/-- Ordinary endpoints give a product above contact and strictly below coincidence. -/
private theorem both_ordinary {x y : ℝ} (hx : beta < x ∧ x < 2 * π / 3)
    (hy : beta < y ∧ y < 2 * π / 3) : 1 / 2 < cornerDot x y ∧ cornerDot x y < 1 := by
  obtain ⟨bx, tx, ux, vx⟩ := corner_coordinates hx
  obtain ⟨by', ty, uy, vy⟩ := corner_coordinates hy
  rw [cornerDot_eq]
  constructor
  · have hb := mul_le_mul bx.le by'.le (by norm_num) (by linarith only [bx])
    have ht := mul_le_mul ux.le uy.le ty.le (by norm_num)
    have hv := mul_le_mul vx.le vy.le (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hv
    linarith only [hb, ht, hv, neg_le_abs (vertical x * vertical y)]
  · linarith only [corner_unit x, corner_unit y, sq_nonneg (bisector x - bisector y),
      sq_pos_of_pos (add_pos tx ty), sq_nonneg (vertical x - vertical y)]

/-- An exceptional endpoint makes the product affine in the other sine and cosine. -/
private theorem corner_exceptional (x : ℝ) :
    cornerDot x exceptional = (-188 - 64 * cos x + 320 * √2 * sin x) / 648 := by
  unfold cornerDot
  rw [cos_exceptional, sin_exceptional]
  linear_combination (25 * (1 - cos x) / 486) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- With at least one exceptional endpoint the product lies between the thresholds. -/
private theorem one_exceptional {x : ℝ} (h : (beta < x ∧ x < 2 * π / 3) ∨ x = exceptional) :
    1 / 8 < cornerDot x exceptional ∧ cornerDot x exceptional < 1 / 2 := by
  rw [corner_exceptional]
  rcases h with h | rfl
  · obtain ⟨lo, hi⟩ := cos_of_ordinary_range h.1 h.2
    obtain ⟨_, sl, su⟩ := corner_sine h
    constructor <;> linarith only [lo, hi, sl, su]
  · rw [cos_exceptional, sin_exceptional]
    constructor <;> linarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Neighboring noncontact gaps at an exceptional gap yield a product incompatible
with the shell condition, including the possibility of coincident points. -/
theorem cornerBounds {x y : ℝ} (hx : (beta < x ∧ x < 2 * π / 3) ∨ x = exceptional)
    (hy : (beta < y ∧ y < 2 * π / 3) ∨ y = exceptional) :
    1 / 8 < cornerDot x y ∧ cornerDot x y < 1 ∧ cornerDot x y ≠ 1 / 2 := by
  rcases hy with hy | rfl
  · rcases hx with hx | rfl
    · obtain ⟨lo, hi⟩ := both_ordinary hx hy
      exact ⟨lt_trans (by norm_num) lo, hi, lo.ne'⟩
    · rw [show cornerDot exceptional y = cornerDot y exceptional by unfold cornerDot; ring]
      obtain ⟨lo, hi⟩ := one_exceptional (Or.inl hy)
      exact ⟨lo, hi.trans (by norm_num), hi.ne⟩
  · obtain ⟨lo, hi⟩ := one_exceptional hx
    exact ⟨lo, hi.trans (by norm_num), hi.ne⟩

end Fcc.Goel.Ring
