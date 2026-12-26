/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairForms

/-!
# The quadratic form of the inequality (G) is nonnegative

We complete the square in `u`. The form in `v, w` that remains has a coefficient of `v ^ 2` and a
determinant that are, up to simple positive factors, polynomials with integer coefficients in two
variables: `s` and `x` for `x ≤ 1`, `s` and `o = 1 / x` for `x ≥ 1`. None of their coefficients in
the Bernstein basis of the domain is negative.
-/

namespace PairErrors

/-! ### Tools for both forms -/

lemma form_one_sub_cNu (s : ℝ) : 1 - cNu s = (1 + s ^ 2) / 2 := by
  unfold cNu
  ring

lemma form_cNu_lt_one (s : ℝ) : cNu s < 1 := by
  rw [← sub_pos, form_one_sub_cNu]
  positivity

/-- A form in four variables without the product `u * z` is nonnegative if the form in `v, w` that
remains after two completed squares is nonnegative. The factors `c`, `p` and `r` keep the zeros of
the form. -/
lemma form_nonneg_of_squares {vv vw ww vu wu uu vz wz zz u₁ u₂ z₁ z₂ c p r A B D : ℝ}
    (huu : 0 ≤ uu) (hzz : 0 ≤ zz) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hvu : vu = uu * u₁) (hwu : wu = uu * u₂) (hvz : vz = zz * z₁) (hwz : wz = zz * z₂)
    (hvv : vv = uu * u₁ ^ 2 + zz * z₁ ^ 2 + c * (p * r ^ 2 * A))
    (hvw : vw = uu * (u₁ * u₂) + zz * (z₁ * z₂) + c * (p * r * B))
    (hww : ww = uu * u₂ ^ 2 + zz * z₂ ^ 2 + c * D)
    (hA : 0 < A) (hdet : 0 ≤ A * D - p * B ^ 2) (v w u z : ℝ) :
    0 ≤ vv * v ^ 2 + 2 * vw * (v * w) + ww * w ^ 2 + 2 * vu * (v * u) + 2 * wu * (w * u)
      + uu * u ^ 2 + 2 * vz * (v * z) + 2 * wz * (w * z) + zz * z ^ 2 := by
  have h : 0 ≤ p * r ^ 2 * A * v ^ 2 + 2 * (p * r * B) * (v * w) + D * w ^ 2 := by
    refine nonneg_of_mul_nonneg_right (a := A) ?_ hA
    have : 0 ≤ p * (r * A * v + B * w) ^ 2 + (A * D - p * B ^ 2) * w ^ 2 := by positivity
    linarith
  have : 0 ≤ uu * (u + u₁ * v + u₂ * w) ^ 2 + zz * (z + z₁ * v + z₂ * w) ^ 2
      + c * (p * r ^ 2 * A * v ^ 2 + 2 * (p * r * B) * (v * w) + D * w ^ 2) := by positivity
  rw [hvu, hwu, hvz, hwz, hvv, hvw, hww]
  linarith

/-- `form_nonneg_of_squares` for a form in three variables. -/
lemma form_nonneg_of_square {vv vw ww vu wu uu u₁ u₂ c p r A B D : ℝ}
    (huu : 0 ≤ uu) (hc : 0 ≤ c) (hp : 0 ≤ p) (hvu : vu = uu * u₁) (hwu : wu = uu * u₂)
    (hvv : vv = uu * u₁ ^ 2 + c * (p * r ^ 2 * A))
    (hvw : vw = uu * (u₁ * u₂) + c * (p * r * B)) (hww : ww = uu * u₂ ^ 2 + c * D)
    (hA : 0 < A) (hdet : 0 ≤ A * D - p * B ^ 2) (v w u : ℝ) :
    0 ≤ vv * v ^ 2 + 2 * vw * (v * w) + ww * w ^ 2 + 2 * vu * (v * u) + 2 * wu * (w * u)
      + uu * u ^ 2 := by
  have h := form_nonneg_of_squares (vz := 0) (wz := 0) (zz := 0) (z₁ := 0) (z₂ := 0)
    (r := r) (c := c) (p := p) huu le_rfl hc hp hvu hwu (by ring) (by ring)
    (hvv.trans (by ring)) (hvw.trans (by ring)) (hww.trans (by ring)) hA hdet v w u 0
  linarith

/-- A sum with positive Bernstein coefficients is positive on `[0, 1]`: degree 3. -/
lemma bern3_pos {x c₀ c₁ c₂ c₃ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    0 < c₀ * (1 - x) ^ 3 + c₁ * (x * (1 - x) ^ 2) + c₂ * (x ^ 2 * (1 - x)) + c₃ * x ^ 3 := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rcases hx.eq_or_lt with rfl | hx0
  · simpa using h₀
  · positivity

/-- A sum with positive Bernstein coefficients is positive on `[0, 1]`: degree 4. -/
lemma bern4_pos {x c₀ c₁ c₂ c₃ c₄ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄) :
    0 < c₀ * (1 - x) ^ 4 + c₁ * (x * (1 - x) ^ 3) + c₂ * (x ^ 2 * (1 - x) ^ 2)
        + c₃ * (x ^ 3 * (1 - x)) + c₄ * x ^ 4 := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rcases hx.eq_or_lt with rfl | hx0
  · simpa using h₀
  · positivity

/-- A sum with positive Bernstein coefficients is positive on `[0, 1]`: degree 5. -/
lemma bern5_pos {x c₀ c₁ c₂ c₃ c₄ c₅ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄) (h₅ : 0 < c₅) :
    0 < c₀ * (1 - x) ^ 5 + c₁ * (x * (1 - x) ^ 4) + c₂ * (x ^ 2 * (1 - x) ^ 3)
        + c₃ * (x ^ 3 * (1 - x) ^ 2) + c₄ * (x ^ 4 * (1 - x)) + c₅ * x ^ 5 := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rcases hx.eq_or_lt with rfl | hx0
  · simpa using h₀
  · positivity

/-- A polynomial of degree 3 in `x` is positive on `[0, 1]` if its Bernstein coefficients are. -/
lemma low3_pos {x a₀ a₁ a₂ a₃ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h₀ : 0 < a₀) (h₁ : 0 < 3 * a₀ + a₁) (h₂ : 0 < 3 * a₀ + 2 * a₁ + a₂)
    (h₃ : 0 < a₀ + a₁ + a₂ + a₃) :
    0 < a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 :=
  lt_of_lt_of_eq (bern3_pos hx hx1 h₀ h₁ h₂ h₃) (by ring)

/-- A polynomial of degree 4 in `x` is positive on `[0, 1]` if its Bernstein coefficients are. -/
lemma low4_pos {x a₀ a₁ a₂ a₃ a₄ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h₀ : 0 < a₀) (h₁ : 0 < 4 * a₀ + a₁) (h₂ : 0 < 6 * a₀ + 3 * a₁ + a₂)
    (h₃ : 0 < 4 * a₀ + 3 * a₁ + 2 * a₂ + a₃) (h₄ : 0 < a₀ + a₁ + a₂ + a₃ + a₄) :
    0 < a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 :=
  lt_of_lt_of_eq (bern4_pos hx hx1 h₀ h₁ h₂ h₃ h₄) (by ring)

/-- A polynomial of degree 5 in `o` is positive on `[n, 1]` if its Bernstein coefficients are. -/
lemma high5_pos {o n a₀ a₁ a₂ a₃ a₄ a₅ : ℝ} (hn : n < 1) (ho : n ≤ o) (ho1 : o ≤ 1)
    (h₀ : 0 < a₀ + a₁ * n + a₂ * n ^ 2 + a₃ * n ^ 3 + a₄ * n ^ 4 + a₅ * n ^ 5)
    (h₁ : 0 < 5 * a₀ + 4 * a₁ * n + a₁ + 3 * a₂ * n ^ 2 + 2 * a₂ * n + 2 * a₃ * n ^ 3
      + 3 * a₃ * n ^ 2 + a₄ * n ^ 4 + 4 * a₄ * n ^ 3 + 5 * a₅ * n ^ 4)
    (h₂ : 0 < 10 * a₀ + 6 * a₁ * n + 4 * a₁ + 3 * a₂ * n ^ 2 + 6 * a₂ * n + a₂ + a₃ * n ^ 3
      + 6 * a₃ * n ^ 2 + 3 * a₃ * n + 4 * a₄ * n ^ 3 + 6 * a₄ * n ^ 2 + 10 * a₅ * n ^ 3)
    (h₃ : 0 < 10 * a₀ + 4 * a₁ * n + 6 * a₁ + a₂ * n ^ 2 + 6 * a₂ * n + 3 * a₂ + 3 * a₃ * n ^ 2
      + 6 * a₃ * n + a₃ + 6 * a₄ * n ^ 2 + 4 * a₄ * n + 10 * a₅ * n ^ 2)
    (h₄ : 0 < 5 * a₀ + a₁ * n + 4 * a₁ + 2 * a₂ * n + 3 * a₂ + 3 * a₃ * n + 2 * a₃ + 4 * a₄ * n + a₄
      + 5 * a₅ * n)
    (h₅ : 0 < a₀ + a₁ + a₂ + a₃ + a₄ + a₅) :
    0 < a₀ + a₁ * o + a₂ * o ^ 2 + a₃ * o ^ 3 + a₄ * o ^ 4 + a₅ * o ^ 5 := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  obtain ⟨y, hy⟩ : ∃ y, y = (o - n) / (1 - n) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ div_nonneg (sub_nonneg.mpr ho) h1n.le
  have hy1 : y ≤ 1 := by rw [hy, div_le_one h1n]; linarith
  have hoy : o = n + (1 - n) * y := by rw [hy]; field_simp; ring
  refine lt_of_lt_of_eq (bern5_pos hy0 hy1 h₀ h₁ h₂ h₃ h₄ h₅) ?_
  rw [hoy]
  ring

/-! ### The polynomials -/

/-- The coefficient of `v ^ 2` for `0 ≤ x ≤ 1`, without its simple factors. -/
noncomputable def formGLowA (s x : ℝ) : ℝ :=
  (2 * s ^ 2 + 6 * s ^ 4 + 6 * s ^ 6 + 2 * s ^ 8) +
  (-1 + 2 * s - 3 * s ^ 2 + 12 * s ^ 3 - 11 * s ^ 4 + 10 * s ^ 5 - 25 * s ^ 6) * x +
  (2 - 2 * s + 4 * s ^ 2 - 16 * s ^ 3 + 6 * s ^ 4 - 14 * s ^ 5 + 20 * s ^ 6) * x ^ 2 +
  (-1 - 2 * s ^ 2 + 4 * s ^ 3 - s ^ 4 + 4 * s ^ 5 - 4 * s ^ 6) * x ^ 3

/-- The coefficient of `v * w` for `0 ≤ x ≤ 1`, without its simple factors. -/
noncomputable def formGLowB (s x : ℝ) : ℝ :=
  (1 + s + 4 * s ^ 2 + s ^ 4 - 3 * s ^ 5 - 2 * s ^ 6 - 2 * s ^ 7) +
  (-3 - 2 * s - 8 * s ^ 2 + 8 * s ^ 3 + 3 * s ^ 4 + 18 * s ^ 5) * x +
  (3 + 2 * s + 8 * s ^ 2 - 8 * s ^ 3 - 3 * s ^ 4 - 18 * s ^ 5) * x ^ 2 +
  (-1 - s - 3 * s ^ 2 + s ^ 3 + 4 * s ^ 5) * x ^ 3

/-- The coefficient of `w ^ 2` for `0 ≤ x ≤ 1`, without its simple factors. -/
noncomputable def formGLowD (s x : ℝ) : ℝ :=
  (-1 - 4 * s + 3 * s ^ 2 - 4 * s ^ 3 + 7 * s ^ 4 + 6 * s ^ 5 + 3 * s ^ 6 + 6 * s ^ 7) +
  (4 + 10 * s + 2 * s ^ 2 + 8 * s ^ 3 - 22 * s ^ 4 - 8 * s ^ 5 - 20 * s ^ 6 - 6 * s ^ 7) * x +
  (-6 - 9 * s - 13 * s ^ 2 + 16 * s ^ 4 + 15 * s ^ 5 + 15 * s ^ 6 - 2 * s ^ 7) * x ^ 2 +
  (4 + 4 * s + 12 * s ^ 2 - 4 * s ^ 3 - 16 * s ^ 5) * x ^ 3 +
  (-1 - s - 3 * s ^ 2 + s ^ 3 + 4 * s ^ 5) * x ^ 4

/-- The determinant for `0 ≤ x ≤ 1`, without its simple factors. -/
noncomputable def formGLowQ (s x : ℝ) : ℝ :=
  (-2 * s - 8 * s ^ 2 + 2 * s ^ 3 - 24 * s ^ 4 + 24 * s ^ 5 - 12 * s ^ 6 + 40 * s ^ 7 + 28 * s ^ 8
    + 26 * s ^ 9 + 36 * s ^ 10 + 6 * s ^ 11 + 12 * s ^ 12) +
  (1 - 9 * s + 22 * s ^ 2 - 34 * s ^ 3 + 134 * s ^ 4 - 58 * s ^ 5 + 192 * s ^ 6 - 160 * s ^ 7
    - 43 * s ^ 8 - 125 * s ^ 9 - 150 * s ^ 10 - 30 * s ^ 11 + 4 * s ^ 12) * x +
  (-3 + 29 * s - 20 * s ^ 2 + 98 * s ^ 3 - 228 * s ^ 4 + 64 * s ^ 5 - 450 * s ^ 6 + 270 * s ^ 7
    - 73 * s ^ 8 + 371 * s ^ 9 + 70 * s ^ 10) * x ^ 2 +
  (3 - 25 * s + 3 * s ^ 2 - 97 * s ^ 3 + 141 * s ^ 4 - 55 * s ^ 5 + 377 * s ^ 6 - 179 * s ^ 7
    + 132 * s ^ 8 - 316 * s ^ 9 + 16 * s ^ 10) * x ^ 3 +
  (-1 + 7 * s + 3 * s ^ 2 + 33 * s ^ 3 - 21 * s ^ 4 + 21 * s ^ 5 - 91 * s ^ 6 + 31 * s ^ 7
    - 42 * s ^ 8 + 68 * s ^ 9 - 8 * s ^ 10) * x ^ 4

/-- The coefficient of `v ^ 2` for `x = o⁻¹ ≥ 1`, without its simple factors. -/
noncomputable def formGHighA (s o : ℝ) : ℝ :=
  (8 + 8 * s ^ 2) +
  (-17 - 14 * s ^ 2 - s ^ 4) * o +
  (26 + 20 * s ^ 2 + 2 * s ^ 4) * o ^ 2 +
  (-21 - 10 * s ^ 2 - s ^ 4) * o ^ 3 +
  (12 + 4 * s ^ 2) * o ^ 4 +
  (-4) * o ^ 5

/-- The coefficient of `v * w` for `x = o⁻¹ ≥ 1`, without its simple factors. -/
noncomputable def formGHighB (s o : ℝ) : ℝ :=
  (-4 * s - 4 * s ^ 3) +
  (-3 + 3 * s - 7 * s ^ 2 + s ^ 3 - 2 * s ^ 4) * o +
  (3 - 3 * s + 7 * s ^ 2 - s ^ 3 + 2 * s ^ 4) * o ^ 2 +
  (-2 + 2 * s - 4 * s ^ 2) * o ^ 3

/-- The coefficient of `w ^ 2` for `x = o⁻¹ ≥ 1`, without its simple factors. -/
noncomputable def formGHighD (s o : ℝ) : ℝ :=
  (10 * s ^ 2 + 10 * s ^ 4) +
  (1 + 2 * s - 7 * s ^ 2 + 4 * s ^ 3 - 8 * s ^ 4) * o

/-- The determinant for `x = o⁻¹ ≥ 1`, without its simple factors. -/
noncomputable def formGHighQ (s o : ℝ) : ℝ :=
  (32 * s ^ 2 + 32 * s ^ 4) +
  (4 - 4 * s - 69 * s ^ 2 - 12 * s ^ 3 - 66 * s ^ 4 - 8 * s ^ 5 - 5 * s ^ 6) * o +
  (-9 + 89 * s ^ 2 + 73 * s ^ 4 + 7 * s ^ 6) * o ^ 2 +
  (13 - 60 * s ^ 2 - 31 * s ^ 4 - 2 * s ^ 6) * o ^ 3 +
  (-8 + 32 * s ^ 2 + 8 * s ^ 4) * o ^ 4 +
  (4 - 8 * s ^ 2) * o ^ 5

/-- The coefficient of `v ^ 2` is positive for `x ≤ 1`. -/
lemma formGLowA_pos {s x : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < formGLowA s x := by
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 13 * s - 10 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - s := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold formGLowA
  refine low3_pos hx hx1 ?_ ?_ ?_ ?_
  · refine lt_of_lt_of_eq (b := 2 / 729 * s ^ 2 * (
        19465109 * b ^ 6 + 9985818 * a * b ^ 5 + 2141778 * a ^ 2 * b ^ 4 + 245824 * a ^ 3 * b ^ 3
          + 15924 * a ^ 4 * b ^ 2 + 552 * a ^ 5 * b + 8 * a ^ 6))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 6561 * (
        9956068319 * b ^ 8 + 6916080898 * a * b ^ 7 + 2099991821 * a ^ 2 * b ^ 6
          + 364150768 * a ^ 3 * b ^ 5 + 39456272 * a ^ 4 * b ^ 4 + 2736424 * a ^ 5 * b ^ 3
          + 118676 * a ^ 6 * b ^ 2 + 2944 * a ^ 7 * b + 32 * a ^ 8))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 2 / 2187 * s * (
        330872897 * b ^ 7 + 188452181 * a * b ^ 6 + 45994371 * a ^ 2 * b ^ 5
          + 6238726 * a ^ 3 * b ^ 4 + 508294 * a ^ 4 * b ^ 3 + 24900 * a ^ 5 * b ^ 2
          + 680 * a ^ 6 * b + 8 * a ^ 7))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 27 * s ^ 2 * (
        65067 * b ^ 6 + 22954 * a * b ^ 5 + 3045 * a ^ 2 * b ^ 4 + 180 * a ^ 3 * b ^ 3
          + 4 * a ^ 4 * b ^ 2))
      (by positivity) ?_
    rw [ha, hb]
    ring

/-- The determinant is positive for `x ≤ 1`. -/
lemma formGLowQ_pos {s x : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < formGLowQ s x := by
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 13 * s - 10 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - s := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold formGLowQ
  refine low4_pos hx hx1 ?_ ?_ ?_ ?_ ?_
  · refine lt_of_lt_of_eq (b := 2 / 177147 * s * (
        6911417857303 * b ^ 11 + 8528527157825 * a * b ^ 10 + 4536554745358 * a ^ 2 * b ^ 9
          + 1399183054932 * a ^ 3 * b ^ 8 + 280954713354 * a ^ 4 * b ^ 7
          + 38815579596 * a ^ 5 * b ^ 6 + 3781012260 * a ^ 6 * b ^ 5 + 260452320 * a ^ 7 * b ^ 4
          + 12460152 * a ^ 8 * b ^ 3 + 394912 * a ^ 9 * b ^ 2 + 7472 * a ^ 10 * b + 64 * a ^ 11))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 531441 * (
        733531777169191 * b ^ 12 + 833869974920985 * a * b ^ 11 + 429823169232891 * a ^ 2 * b ^ 10
          + 133118557429957 * a ^ 3 * b ^ 9 + 27633225953484 * a ^ 4 * b ^ 8
          + 4055624399556 * a ^ 5 * b ^ 7 + 431977795260 * a ^ 6 * b ^ 6
          + 33674926716 * a ^ 7 * b ^ 5 + 1908306288 * a ^ 8 * b ^ 4 + 76717648 * a ^ 9 * b ^ 3
          + 2078208 * a ^ 10 * b ^ 2 + 34080 * a ^ 11 * b + 256 * a ^ 12))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 2 / 177147 * s * (
        34081230865525 * b ^ 11 + 32784768965096 * a * b ^ 10 + 14265211579507 * a ^ 2 * b ^ 9
          + 3707908606821 * a ^ 3 * b ^ 8 + 639983969457 * a ^ 4 * b ^ 7
          + 77046650958 * a ^ 5 * b ^ 6 + 6604112028 * a ^ 6 * b ^ 5 + 403192752 * a ^ 7 * b ^ 4
          + 17189148 * a ^ 8 * b ^ 3 + 487600 * a ^ 9 * b ^ 2 + 8288 * a ^ 10 * b + 64 * a ^ 11))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 19683 * s * (
        223242144884 * b ^ 11 + 285820384775 * a * b ^ 10 + 148143863925 * a ^ 2 * b ^ 9
          + 42861758019 * a ^ 3 * b ^ 8 + 7829088369 * a ^ 4 * b ^ 7 + 954106344 * a ^ 5 * b ^ 6
          + 79091844 * a ^ 6 * b ^ 5 + 4422336 * a ^ 7 * b ^ 4 + 160056 * a ^ 8 * b ^ 3
          + 3392 * a ^ 9 * b ^ 2 + 32 * a ^ 10 * b))
      (by positivity) ?_
    rw [ha, hb]
    ring
  · refine lt_of_lt_of_eq (b := 2 / 2187 * s ^ 3 * (
        4415511687 * b ^ 9 + 3109399210 * a * b ^ 8 + 958809586 * a ^ 2 * b ^ 7
          + 169040706 * a ^ 3 * b ^ 6 + 18630503 * a ^ 4 * b ^ 5 + 1313948 * a ^ 5 * b ^ 4
          + 57888 * a ^ 6 * b ^ 3 + 1456 * a ^ 7 * b ^ 2 + 16 * a ^ 8 * b))
      (by positivity) ?_
    rw [ha, hb]
    ring

/-- The coefficient of `v ^ 2` is positive for `x ≥ 1`. -/
lemma formGHighA_pos {s o : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (ho : cNu s ≤ o) (ho1 : o ≤ 1) :
    0 < formGHighA s o := by
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 13 * s - 10 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - s := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold formGHighA
  refine high5_pos (form_cNu_lt_one s) ho ho1 ?_ ?_ ?_ ?_ ?_ ?_
  · refine lt_of_lt_of_eq (b := 1 / 118098 * (
        2453376069992 * b ^ 10 + 1978867734080 * a * b ^ 9 + 719792215452 * a ^ 2 * b ^ 8
          + 155500981512 * a ^ 3 * b ^ 7 + 22098647751 * a ^ 4 * b ^ 6 + 2158937478 * a ^ 5 * b ^ 5
          + 146863932 * a ^ 6 * b ^ 4 + 6870120 * a ^ 7 * b ^ 3 + 211536 * a ^ 8 * b ^ 2
          + 3872 * a ^ 9 * b + 32 * a ^ 10))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 39366 * (
        3148626882454 * b ^ 10 + 2493923220920 * a * b ^ 9 + 889626361467 * a ^ 2 * b ^ 8
          + 188218533672 * a ^ 3 * b ^ 7 + 26157002400 * a ^ 4 * b ^ 6 + 2495109624 * a ^ 5 * b ^ 5
          + 165461442 * a ^ 6 * b ^ 4 + 7532760 * a ^ 7 * b ^ 3 + 225336 * a ^ 8 * b ^ 2
          + 4000 * a ^ 9 * b + 32 * a ^ 10))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 472392 * (
        70523755459147 * b ^ 10 + 55442901816370 * a * b ^ 9 + 19616075533404 * a ^ 2 * b ^ 8
          + 4113195366864 * a ^ 3 * b ^ 7 + 566063637492 * a ^ 4 * b ^ 6
          + 53425820808 * a ^ 5 * b ^ 5 + 3502206480 * a ^ 6 * b ^ 4 + 157454688 * a ^ 7 * b ^ 3
          + 4646592 * a ^ 8 * b ^ 2 + 81280 * a ^ 9 * b + 640 * a ^ 10))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 26244 * (
        217282366955 * b ^ 8 + 137102916520 * a * b ^ 7 + 37830985592 * a ^ 2 * b ^ 6
          + 5961764704 * a ^ 3 * b ^ 5 + 586832276 * a ^ 4 * b ^ 4 + 36943408 * a ^ 5 * b ^ 3
          + 1452512 * a ^ 6 * b ^ 2 + 32608 * a ^ 7 * b + 320 * a ^ 8))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 2 / 27 * (
        180970 * b ^ 4 + 59180 * a * b ^ 3 + 7251 * a ^ 2 * b ^ 2 + 394 * a ^ 3 * b + 8 * a ^ 4))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 4 / 3 * (
        123 * b ^ 2 + 22 * a * b + a ^ 2))
      (by positivity) ?_
    rw [ha, hb]
    ring

/-- The determinant is positive for `x ≥ 1`. -/
lemma formGHighQ_pos {s o : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (ho : cNu s ≤ o) (ho1 : o ≤ 1) :
    0 < formGHighQ s o := by
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 13 * s - 10 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - s := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold formGHighQ
  refine high5_pos (form_cNu_lt_one s) ho ho1 ?_ ?_ ?_ ?_ ?_ ?_
  · refine lt_of_lt_of_eq (b := 1 / 1062882 * (
        847602423716882 * b ^ 12 + 863440422923460 * a * b ^ 11 + 403551323518266 * a ^ 2 * b ^ 10
          + 114430110130736 * a ^ 3 * b ^ 9 + 21926004998409 * a ^ 4 * b ^ 8
          + 2990923112376 * a ^ 5 * b ^ 7 + 297839603739 * a ^ 6 * b ^ 6
          + 21816577890 * a ^ 7 * b ^ 5 + 1166687280 * a ^ 8 * b ^ 4 + 44423552 * a ^ 9 * b ^ 3
          + 1143264 * a ^ 10 * b ^ 2 + 17856 * a ^ 11 * b + 128 * a ^ 12))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 1062882 * (
        2510902289306192 * b ^ 12 + 2523506561144340 * a * b ^ 11
          + 1163500093323465 * a ^ 2 * b ^ 10 + 325432780364702 * a ^ 3 * b ^ 9
          + 61501883040207 * a ^ 4 * b ^ 8 + 8273582368272 * a ^ 5 * b ^ 7
          + 812416286946 * a ^ 6 * b ^ 6 + 58672647396 * a ^ 7 * b ^ 5 + 3093127038 * a ^ 8 * b ^ 4
          + 116088176 * a ^ 9 * b ^ 3 + 2944320 * a ^ 10 * b ^ 2 + 45312 * a ^ 11 * b + 320 * a ^ 12))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 4251528 * (
        12569951776709459 * b ^ 12 + 12405597426674808 * a * b ^ 11
          + 5616017372883021 * a ^ 2 * b ^ 10 + 1542105498303782 * a ^ 3 * b ^ 9
          + 286073864698716 * a ^ 4 * b ^ 8 + 37772196172704 * a ^ 5 * b ^ 7
          + 3640030613292 * a ^ 6 * b ^ 6 + 257974602264 * a ^ 7 * b ^ 5
          + 13345353792 * a ^ 8 * b ^ 4 + 491470496 * a ^ 9 * b ^ 3 + 12231168 * a ^ 10 * b ^ 2
          + 184704 * a ^ 11 * b + 1280 * a ^ 12))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 236196 * (
        27232049669282 * b ^ 10 + 22009438447376 * a * b ^ 9 + 8003037362103 * a ^ 2 * b ^ 8
          + 1724011150920 * a ^ 3 * b ^ 7 + 243648229812 * a ^ 4 * b ^ 6
          + 23604319080 * a ^ 5 * b ^ 5 + 1587524964 * a ^ 6 * b ^ 4 + 73192560 * a ^ 7 * b ^ 3
          + 2214000 * a ^ 8 * b ^ 2 + 39680 * a ^ 9 * b + 320 * a ^ 10))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 1 / 13122 * (
        42824948347 * b ^ 8 + 27401246180 * a * b ^ 7 + 7651403866 * a ^ 2 * b ^ 6
          + 1217080136 * a ^ 3 * b ^ 5 + 120533704 * a ^ 4 * b ^ 4 + 7603976 * a ^ 5 * b ^ 3
          + 298108 * a ^ 6 * b ^ 2 + 6632 * a ^ 7 * b + 64 * a ^ 8))
      (by positivity) ?_
    rw [ha, hb, cNu]
    ring
  · refine lt_of_lt_of_eq (b := 4 / 81 * (
        259161 * b ^ 5 + 107608 * a * b ^ 4 + 17860 * a ^ 2 * b ^ 3 + 1479 * a ^ 3 * b ^ 2
          + 61 * a ^ 4 * b + a ^ 5))
      (by positivity) ?_
    rw [ha, hb]
    ring

/-- The coefficients of the powers of `x` in the identity of the determinant. -/
lemma formGLow_det_aux {x r p a₀ a₁ a₂ a₃
    b₀ b₁ b₂ b₃ d₀ d₁ d₂ d₃ d₄ q₀ q₁ q₂ q₃ q₄ : ℝ}
    (h0 : a₀ * d₀ = p * q₀)
    (h1 : a₀ * d₁ + a₁ * d₀ - r * (b₀ ^ 2) = p * (q₁ - q₀))
    (h2 : a₀ * d₂ + a₁ * d₁ + a₂ * d₀ - r * (2 * (b₀ * b₁)) = p * (q₂ - q₁))
    (h3 : a₀ * d₃ + a₁ * d₂ + a₂ * d₁ + a₃ * d₀ - r * (2 * (b₀ * b₂) + b₁ ^ 2) = p * (q₃ - q₂))
    (h4 : a₀ * d₄ + a₁ * d₃ + a₂ * d₂ + a₃ * d₁ - r * (2 * (b₀ * b₃) + 2 * (b₁ * b₂))
      = p * (q₄ - q₃))
    (h5 : a₁ * d₄ + a₂ * d₃ + a₃ * d₂ - r * (2 * (b₁ * b₃) + b₂ ^ 2) = p * (-q₄))
    (h6 : a₂ * d₄ + a₃ * d₃ - r * (2 * (b₂ * b₃)) = 0)
    (h7 : a₃ * d₄ - r * (b₃ ^ 2) = 0) :
    (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)
      * (d₀ + d₁ * x + d₂ * x ^ 2 + d₃ * x ^ 3 + d₄ * x ^ 4)
      - x * r * (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3) ^ 2
    = p * (1 - x)
      * (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3 + q₄ * x ^ 4) := by
  linear_combination h0 + x * h1 + x ^ 2 * h2 + x ^ 3 * h3 + x ^ 4 * h4 + x ^ 5 * h5 + x ^ 6 * h6
    + x ^ 7 * h7

/-- The identity of the determinant for `x ≤ 1`. -/
lemma formGLow_det (s x : ℝ) :
    formGLowA s x * formGLowD s x - x * (1 - s) * formGLowB s x ^ 2
      = s * (1 + s ^ 2) * (1 - x) * formGLowQ s x := by
  unfold formGLowA formGLowB formGLowD formGLowQ
  refine formGLow_det_aux ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ring

/-- The coefficients of the powers of `o` in the identity of the determinant. -/
lemma formGHigh_det_aux {o r p a₀ a₁ a₂ a₃ a₄ a₅
    b₀ b₁ b₂ b₃ d₀ d₁ q₀ q₁ q₂ q₃ q₄ q₅ : ℝ}
    (h0 : a₀ * d₀ - r * (b₀ ^ 2) = p * q₀)
    (h1 : a₀ * d₁ + a₁ * d₀ - r * (2 * (b₀ * b₁)) = p * (q₁ - q₀))
    (h2 : a₁ * d₁ + a₂ * d₀ - r * (2 * (b₀ * b₂) + b₁ ^ 2) = p * (q₂ - q₁))
    (h3 : a₂ * d₁ + a₃ * d₀ - r * (2 * (b₀ * b₃) + 2 * (b₁ * b₂)) = p * (q₃ - q₂))
    (h4 : a₃ * d₁ + a₄ * d₀ - r * (2 * (b₁ * b₃) + b₂ ^ 2) = p * (q₄ - q₃))
    (h5 : a₄ * d₁ + a₅ * d₀ - r * (2 * (b₂ * b₃)) = p * (q₅ - q₄))
    (h6 : a₅ * d₁ - r * (b₃ ^ 2) = p * (-q₅)) :
    (a₀ + a₁ * o + a₂ * o ^ 2 + a₃ * o ^ 3 + a₄ * o ^ 4 + a₅ * o ^ 5)
      * (d₀ + d₁ * o)
      - r * (b₀ + b₁ * o + b₂ * o ^ 2 + b₃ * o ^ 3) ^ 2
    = p * (1 - o)
      * (q₀ + q₁ * o + q₂ * o ^ 2 + q₃ * o ^ 3 + q₄ * o ^ 4 + q₅ * o ^ 5) := by
  linear_combination h0 + o * h1 + o ^ 2 * h2 + o ^ 3 * h3 + o ^ 4 * h4 + o ^ 5 * h5 + o ^ 6 * h6

/-- The identity of the determinant for `x ≥ 1`. -/
lemma formGHigh_det (s o : ℝ) :
    formGHighA s o * formGHighD s o - 1 * formGHighB s o ^ 2
      = 2 * (1 + s ^ 2) * (1 - o) * formGHighQ s o := by
  unfold formGHighA formGHighB formGHighD formGHighQ
  refine formGHigh_det_aux ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ring

/-! ### The form -/

lemma form_cGam_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 ≤ cGam s := by
  have h1s : 0 < 1 - s := by linarith
  unfold cGam
  positivity

/-- The form of (G) is nonnegative for `0 ≤ x ≤ 1`. -/
lemma formG_low {s x : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) (v w u : ℝ) :
    0 ≤ formG s (-5 * cNu s ^ 2 * s) x (1 + (2 * cA s - cNu s) * (1 - x)) ((1 - x) ^ 2) v w u := by
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  have hg := form_cGam_nonneg hs0 hs1
  have hQ := formGLowQ_pos hs hs1 hx hx1
  have hdet := formGLow_det s x
  unfold formG
  refine form_nonneg_of_square (r := 1) (p := x) (c := (1 + s) ^ 2 / (8 * s ^ 3 * (1 + s ^ 2)))
    (u₁ := (1 + (2 * cA s - cNu s) * (1 - x) - (1 - cNu s) - 2 * cA s * (1 - x) ^ 2)
      / (2 * (1 - cNu s)))
    (u₂ := (cNu s - 2 * cGam s * (1 - x) ^ 2) / (2 * (1 - cNu s)))
    (A := formGLowA s x) (B := (1 - s) * formGLowB s x) (D := (1 - s) * formGLowD s x)
    ?_ (by positivity) hx ?_ ?_ ?_ ?_ ?_ (formGLowA_pos hs hs1 hx hx1) ?_ v w u
  · rw [form_one_sub_cNu]
    positivity
  · rw [form_one_sub_cNu]
    field_simp
    ring
  · rw [form_one_sub_cNu]
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cNu formGLowA
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cKap cNu formGLowB
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cKap cNu formGLowD
    field_simp
    ring
  · have : 0 ≤ (1 - s) * (s * (1 + s ^ 2) * (1 - x) * formGLowQ s x) := by positivity
    linear_combination this - (1 - s) * hdet

/-- The form of (G) is nonnegative for `x = o⁻¹ ≥ 1`. -/
lemma formG_high {s o : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (ho : cNu s ≤ o) (ho1 : o ≤ 1)
    (v w u : ℝ) :
    0 ≤ formG s (-5 * cNu s ^ 2 * s) o⁻¹ (o - (1 - o) * (1 - cNu s - o) ^ 2) 0 v w u := by
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h1o : 0 ≤ 1 - o := by linarith
  have ho0 : 0 < o := lt_of_lt_of_le (by unfold cNu; nlinarith) ho
  have hg := form_cGam_nonneg hs0 hs1
  have hQ := formGHighQ_pos hs hs1 ho ho1
  have hdet := formGHigh_det s o
  unfold formG
  refine form_nonneg_of_square (r := 1 + s ^ 2 - 2 * o) (p := 1)
    (c := (1 + s) ^ 2 / (32 * o * s * (1 + s ^ 2)))
    (u₁ := (o - (1 - o) * (1 - cNu s - o) ^ 2 - (1 - cNu s)) / (2 * (1 - cNu s)))
    (u₂ := cNu s / (2 * (1 - cNu s)))
    (A := formGHighA s o) (B := 2 * (1 - s) * formGHighB s o) (D := 4 * (1 - s) ^ 2 * formGHighD s o)
    ?_ (by positivity) zero_le_one ?_ ?_ ?_ ?_ ?_ (formGHighA_pos hs hs1 ho ho1) ?_ v w u
  · rw [form_one_sub_cNu]
    positivity
  · rw [form_one_sub_cNu]
    field_simp
    ring
  · rw [form_one_sub_cNu]
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cNu formGHighA
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cKap cNu formGHighB
    field_simp
    ring
  · rw [form_one_sub_cNu]
    unfold cE cGam cA cKap cNu formGHighD
    field_simp
    ring
  · have : 0 ≤ 4 * (1 - s) ^ 2 * (2 * (1 + s ^ 2) * (1 - o) * formGHighQ s o) := by positivity
    linear_combination this - 4 * (1 - s) ^ 2 * hdet

/-- **The form of the inequality (G) is nonnegative on the spectrum.** -/
theorem formG_nonneg {s x : ℝ} (hs : 10 / 13 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hxN : x * cNu s ≤ 1)
    (v w u : ℝ) : 0 ≤ formG s (-5 * cNu s ^ 2 * s) x (cF s x) (cK x) v w u := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [cF, cK, ite_eq_left hx1, ite_eq_left hx1]
    exact formG_low hs hs1 hx hx1 v w u
  · have hx0 : 0 < x := by linarith
    have h := formG_high hs hs1 (o := x⁻¹) ((le_inv_mul_iff₀ hx0).mpr hxN |>.trans_eq (mul_one _))
      (inv_le_one_of_one_le₀ hx1.le) v w u
    rw [cF, cK, ite_eq_right hx1.not_ge, ite_eq_right hx1.not_ge]
    rwa [inv_inv] at h

end PairErrors
