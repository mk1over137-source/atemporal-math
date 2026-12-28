module

public import FccKissingBasic

@[expose] public section

/-!
# The cap reduction for the sphere in three dimensions

Adapted from Marek Wrzos, kissing-number-lean, KissingNumber/Musin.lean,
2e403b0d1afe84f41a90cb77d926bc31666a8972, Apache 2.0. This port uses
the Lean defaults, splits the second cap certificate and leaves the last
two cap inequalities to separate modules. The azimuth upper bound decreases
in either projection on the open cap interval.
-/

namespace Kissing3D

open Real

/-! ### The frame -/

/-- The cross product, in coordinates. Together with `p` and `e` it completes an orthonormal
frame, which is all it is used for. -/
def cross3 (p e : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  if i = 0 then p 1 * e 2 - p 2 * e 1
  else if i = 1 then p 2 * e 0 - p 0 * e 2
  else p 0 * e 1 - p 1 * e 0

@[simp] theorem cross3_zero (p e : Fin 3 → ℝ) : cross3 p e 0 = p 1 * e 2 - p 2 * e 1 := rfl

@[simp] theorem cross3_one (p e : Fin 3 → ℝ) : cross3 p e 1 = p 2 * e 0 - p 0 * e 2 := rfl

@[simp] theorem cross3_two (p e : Fin 3 → ℝ) : cross3 p e 2 = p 0 * e 1 - p 1 * e 0 := rfl

/-- **Parseval in the frame `{p, e, p × e}`.** For `p` and `e` orthonormal in `ℝ³` the three
vectors form an orthonormal basis, so every inner product splits into three coordinates. The
proof is ideal membership: the certificate below was computed once and is checked by `ring`. -/
theorem parseval3 (p e u v : Fin 3 → ℝ) (hp : dot3 p p = 1) (he : dot3 e e = 1)
    (hpe : dot3 p e = 0) :
    dot3 u v = dot3 p u * dot3 p v + dot3 e u * dot3 e v
             + dot3 (cross3 p e) u * dot3 (cross3 p e) v := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two] at *
  linear_combination
    (-e 0 ^ 2 * u 1 * v 1 + e 0 * e 1 * u 0 * v 1 + e 0 * e 1 * u 1 * v 0
      + e 0 * e 2 * u 0 * v 2 + e 0 * e 2 * u 2 * v 0 - e 1 ^ 2 * u 0 * v 0
      + e 1 * e 2 * u 1 * v 2 + e 1 * e 2 * u 2 * v 1 - e 2 ^ 2 * u 0 * v 0
      - e 2 ^ 2 * u 1 * v 1 + e 2 ^ 2 * u 2 * v 2 - u 2 * v 2) * hp
    + (p 0 ^ 2 * u 0 * v 0 - p 0 ^ 2 * u 2 * v 2 + p 0 * p 1 * u 0 * v 1
      + p 0 * p 1 * u 1 * v 0 + p 0 * p 2 * u 0 * v 2 + p 0 * p 2 * u 2 * v 0
      + p 1 ^ 2 * u 1 * v 1 - p 1 ^ 2 * u 2 * v 2 + p 1 * p 2 * u 1 * v 2
      + p 1 * p 2 * u 2 * v 1 - u 0 * v 0 - u 1 * v 1) * he
    + (-e 0 * p 0 * u 0 * v 0 + e 0 * p 0 * u 1 * v 1 + e 0 * p 0 * u 2 * v 2
      - e 0 * p 1 * u 0 * v 1 - e 0 * p 1 * u 1 * v 0 - e 0 * p 2 * u 0 * v 2
      - e 0 * p 2 * u 2 * v 0 - e 1 * p 0 * u 0 * v 1 - e 1 * p 0 * u 1 * v 0
      + e 1 * p 1 * u 0 * v 0 - e 1 * p 1 * u 1 * v 1 + e 1 * p 1 * u 2 * v 2
      - e 1 * p 2 * u 1 * v 2 - e 1 * p 2 * u 2 * v 1 - e 2 * p 0 * u 0 * v 2
      - e 2 * p 0 * u 2 * v 0 - e 2 * p 1 * u 1 * v 2 - e 2 * p 1 * u 2 * v 1
      + e 2 * p 2 * u 0 * v 0 + e 2 * p 2 * u 1 * v 1 - e 2 * p 2 * u 2 * v 2) * hpe

/-! ### The corner value `1519/6519`

The azimuthal separation of two cap points is smallest when both sit on the rim. -/

/-- **The azimuth bound, squared.** For `a, b ≥ 59/100` with `ab ≤ 1/2`,
`(1/2 − ab)² ≤ (1519/6519)²(1−a²)(1−b²)`, with equality exactly at `a = b = 59/100`.

Written in the shifted variables `u = a − 59/100`, `v = b − 59/100` the claim is
`584239299·(u+v) ≥ 4019000000 u²v² + 4742420000(u²v+uv²) + 1629750000(u²+v²) + 1346319500uv`,
and the constraint `ab ≤ 1/2` caps `u + v` at `1519/5900`, which is small enough that the
linear term wins. -/
theorem azimuth_sq {a b : ℝ} (ha : 59/100 ≤ a) (hb : 59/100 ≤ b) (hab : a * b ≤ 1/2) :
    (1/2 - a*b)^2 ≤ (1519/6519)^2 * ((1-a^2) * (1-b^2)) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 59/50),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr ha),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr hb),
    sq_nonneg (a*b - 3481/10000)]

/-! ### `2π/5` -/

theorem cos_two_pi_div_five : Real.cos (2*π/5) = (Real.sqrt 5 - 1)/4 := by
  have h : (2*π/5) = 2 * (π/5) := by ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [h5]

/-- The upper bound on the azimuthal cosine is strictly less than cos(2π/5).
Thus consecutive azimuths differ by more than a fifth of a turn. -/
theorem lt_cos_two_pi_div_five : (1519:ℝ)/6519 < Real.cos (2*π/5) := by
  rw [cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5, Real.sqrt_nonneg 5]

/-- Any `d` in `(0, 2π)` whose cosine is at most `1519/6519`
lies strictly between `2π/5` and `8π/5`. -/
theorem gap_bounds {d : ℝ} (h0 : 0 < d) (h2 : d < 2*π) (hc : Real.cos d ≤ 1519/6519) :
    2*π/5 < d ∧ d < 8*π/5 := by
  have hpi := Real.pi_pos
  have key := lt_cos_two_pi_div_five
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : Real.cos (2*π/5) ≤ Real.cos d :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h
    linarith
  · by_contra h
    push Not at h
    have hle : Real.cos (2*π/5) ≤ Real.cos (2*π - d) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [show (2*π - d) = -(d - 2*π) by ring, Real.cos_neg,
      show d - 2*π = d + (-1 : ℤ) * (2*π) by push_cast; ring, Real.cos_add_int_mul_two_pi] at hle
    linarith

/-- **Five directions do not fit.** A set of five reals, pairwise less than a full turn apart
and pairwise of cosine at most `1519/6519`, cannot exist: the four consecutive gaps already
exceed `8π/5`, but the total span is bounded by `8π/5` for exactly the same reason. -/
theorem no_five {T : Finset ℝ} (hcard : 5 ≤ T.card)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, x - y < 2*π)
    (hcos : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Real.cos (x - y) ≤ 1519/6519) : False := by
  obtain ⟨T', hsub, hc5⟩ := Finset.exists_subset_card_eq hcard
  set g := T'.orderEmbOfFin hc5 with hg
  have hmem : ∀ i, g i ∈ T := fun i => hsub (T'.orderEmbOfFin_mem hc5 i)
  have hlt : ∀ i j : Fin 5, i < j → g i < g j := fun i j h => g.strictMono h
  -- the four consecutive gaps, and the total span
  have gap : ∀ i j : Fin 5, i < j → 2*π/5 < g j - g i := by
    intro i j hij
    refine (gap_bounds (sub_pos.mpr (hlt i j hij)) ?_ ?_).1
    · exact hspan _ (hmem j) _ (hmem i)
    · exact hcos _ (hmem j) _ (hmem i) (hlt i j hij).ne'
  have top : g 4 - g 0 < 8*π/5 := by
    refine (gap_bounds (sub_pos.mpr (hlt 0 4 (by decide))) ?_ ?_).2
    · exact hspan _ (hmem 4) _ (hmem 0)
    · exact hcos _ (hmem 4) _ (hmem 0) (hlt 0 4 (by decide)).ne'
  have g01 := gap 0 1 (by decide)
  have g12 := gap 1 2 (by decide)
  have g23 := gap 2 3 (by decide)
  have g34 := gap 3 4 (by decide)
  linarith

/-! ### Cauchy–Schwarz in three coordinates -/

theorem lagrange3 (u v : Fin 3 → ℝ) :
    dot3 u u * dot3 v v - dot3 u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0)^2 + (u 0 * v 2 - u 2 * v 0)^2 + (u 1 * v 2 - u 2 * v 1)^2 := by
  simp only [dot3]; ring

theorem cauchy3 (u v : Fin 3 → ℝ) : dot3 u v ^ 2 ≤ dot3 u u * dot3 v v := by
  have h := lagrange3 u v
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-! ### The count -/

/-- **Musin's Lemma 2, by direction counting: at most four contacts in the cap.**

If `p` is a unit vector and `S` a set of unit vectors, pairwise at inner product at most `1/2`
(the hard-core separation) and each at inner product at least `59/100` with `p` (inside the
cap), then `S` has at most four elements.

For example, with pole (0,0,1), the points (±4/5,0,3/5) and (0,±4/5,3/5)
meet the hypotheses. Their largest off-diagonal inner product is 9/25. -/
theorem cap_card_le_four {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    (hcap : ∀ y ∈ S, 59/100 ≤ dot3 p y) : S.card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  have hcard : 5 ≤ S.card := hcon
  -- notation: the cap coordinate and the projection to `p^⊥`
  set c : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hc
  set z : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => y i - c y * p i with hz
  have hpz : ∀ y, dot3 p (z y) = 0 := by
    intro y; simp only [hz, hc, dot3] at *
    linear_combination (-(p 0 * y 0 + p 1 * y 1 + p 2 * y 2)) * hp
  have hzz : ∀ y ∈ S, dot3 (z y) (z y) = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hunit y hy
    simp only [hz, hc, dot3] at *
    linear_combination h1 + (p 0 * y 0 + p 1 * y 1 + p 2 * y 2)^2 * hp
  have hzz' : ∀ y y', dot3 (z y) (z y') = dot3 y y' - c y * c y' := by
    intro y y'; simp only [hz, hc, dot3] at *
    linear_combination ((p 0 * y 0 + p 1 * y 1 + p 2 * y 2) *
      (p 0 * y' 0 + p 1 * y' 1 + p 2 * y' 2)) * hp
  -- the cap coordinate is strictly less than one
  have hclt : ∀ y ∈ S, c y < 1 := by
    intro y hy
    obtain ⟨y', hy', hne⟩ : ∃ y' ∈ S, y' ≠ y := by
      by_contra h
      push Not at h
      have : S ⊆ {y} := fun w hw => Finset.mem_singleton.mpr (h w hw)
      have := Finset.card_le_card this
      simp at this; omega
    by_contra hge
    push Not at hge
    have hcle : c y ≤ 1 := by nlinarith [cauchy3 p y, hp, hunit y hy]
    have hc1 : c y = 1 := le_antisymm hcle hge
    have hcs := cauchy3 (z y) (z y')
    rw [hzz' y y', hzz y hy, hzz y' hy', hc1] at hcs
    have ht := hsep y hy y' hy' (Ne.symm hne)
    have hc' := hcap y' hy'
    simp only [hc] at hc' hcs ⊢
    nlinarith [hcs, ht, hc']
  -- the frame, built on the projection of one chosen element
  obtain ⟨y₀, hy₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  set R : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (1 - c y ^ 2) with hR
  have hRpos : ∀ y ∈ S, 0 < R y := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sqrt_pos.mpr (by simp only [hc] at *; nlinarith)
  have hRsq : ∀ y ∈ S, R y ^ 2 = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sq_sqrt (by simp only [hc] at *; nlinarith)
  set e : Fin 3 → ℝ := fun i => (R y₀)⁻¹ * z y₀ i with he
  have hee : dot3 e e = 1 := by
    have h := hzz y₀ hy₀
    have hr := hRsq y₀ hy₀
    have hrne : R y₀ ≠ 0 := (hRpos y₀ hy₀).ne'
    have hexp : dot3 e e = (R y₀)⁻¹ ^ 2 * dot3 (z y₀) (z y₀) := by
      simp only [he, dot3]; ring
    rw [hexp, h, ← hr]
    field_simp
  have hpe : dot3 p e = 0 := by
    have hexp : dot3 p e = (R y₀)⁻¹ * dot3 p (z y₀) := by simp only [he, dot3]; ring
    rw [hexp, hpz y₀, mul_zero]
  -- planar coordinates
  set f := cross3 p e with hf
  set A : (Fin 3 → ℝ) → ℝ := fun y => dot3 e (z y) with hA
  set B : (Fin 3 → ℝ) → ℝ := fun y => dot3 f (z y) with hB
  have hpars : ∀ y y', dot3 (z y) (z y') = A y * A y' + B y * B y' := by
    intro y y'
    have := parseval3 p e (z y) (z y') hp hee hpe
    rw [hpz y, hpz y'] at this
    simp only [hA, hB, hf]
    linarith [this]
  have hnormsq : ∀ y ∈ S, A y ^ 2 + B y ^ 2 = R y ^ 2 := by
    intro y hy
    have h := hpars y y
    rw [hzz y hy] at h
    rw [hRsq y hy]; nlinarith [h]
  -- the planar coordinates as a complex number, and its argument
  set w : (Fin 3 → ℝ) → ℂ := fun y => ⟨A y, B y⟩ with hw
  have hNsq : ∀ y, ‖w y‖ ^ 2 = A y ^ 2 + B y ^ 2 := by
    intro y; rw [Complex.sq_norm]; simp only [hw, Complex.normSq_mk]; ring
  have hNR : ∀ y ∈ S, ‖w y‖ = R y := by
    intro y hy
    have h1 : ‖w y‖ ^ 2 = R y ^ 2 := by rw [hNsq y, hnormsq y hy]
    nlinarith [norm_nonneg (w y), h1, (hRpos y hy).le]
  have hwne : ∀ y ∈ S, w y ≠ 0 := by
    intro y hy
    have : 0 < ‖w y‖ := by rw [hNR y hy]; exact hRpos y hy
    exact norm_pos_iff.mp this
  set θ : (Fin 3 → ℝ) → ℝ := fun y => Complex.arg (w y) with hθ
  have hcosdiff : ∀ y ∈ S, ∀ y' ∈ S,
      Real.cos (θ y - θ y') = (A y * A y' + B y * B y') / (R y * R y') := by
    intro y hy y' hy'
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    rw [Real.cos_sub, hθ]
    rw [Complex.cos_arg (hwne y hy), Complex.cos_arg (hwne y' hy'),
      Complex.sin_arg, Complex.sin_arg, hNR y hy, hNR y' hy']
    have hre : (w y).re = A y := rfl
    have him : (w y).im = B y := rfl
    have hre' : (w y').re = A y' := rfl
    have him' : (w y').im = B y' := rfl
    rw [hre, him, hre', him']
    field_simp
  -- the separation, transported to the plane
  have hkey : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → Real.cos (θ y - θ y') ≤ 1519/6519 := by
    intro y hy y' hy' hne
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    have hAB : A y * A y' + B y * B y' = dot3 y y' - c y * c y' := by
      rw [← hpars y y', hzz' y y']
    rw [hcosdiff y hy y' hy', hAB, div_le_iff₀ (by positivity)]
    have ht := hsep y hy y' hy' hne
    rcases le_or_gt (c y * c y') (1/2) with h | h
    · have ha : (59:ℝ)/100 ≤ c y := by simpa [hc] using hcap y hy
      have hb : (59:ℝ)/100 ≤ c y' := by simpa [hc] using hcap y' hy'
      have hsq := azimuth_sq ha hb h
      rw [← hRsq y hy, ← hRsq y' hy'] at hsq
      nlinarith [hsq, mul_pos hy0 hy0', ht]
    · nlinarith [mul_pos hy0 hy0', ht]
  -- distinct points have distinct arguments
  have hinj : Set.InjOn θ ↑S := by
    intro y hy y' hy' heq
    by_contra hne
    have hb := hkey y (by simpa using hy) y' (by simpa using hy') hne
    rw [heq, sub_self, Real.cos_zero] at hb
    norm_num at hb
  -- five arguments on the circle: impossible
  refine no_five (T := S.image θ) ?_ ?_ ?_
  · rw [Finset.card_image_of_injOn hinj]; omega
  · intro x hx y hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have h1 := Complex.arg_le_pi (w a)
    have h2 := Complex.neg_pi_lt_arg (w b)
    simp only [hθ]
    linarith
  · intro x hx y hy hxy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hkey a ha b hb (fun h => hxy (by rw [h]))

/-! ### The cap condition

The inequality that feeds the `h_m` certificates. Musin's is
`2Σcᵢ² − 2S²/(m+1) ≤ 1`, obtained by putting `v* = 2c − (2S/(m+1))·1` into the estimate below;
that needs `v* ≥ 0`, i.e. `(m+1)cᵢ ≥ S`, which bootstraps for `m ≤ 3` but not for `m = 4`.

So the estimate is stated for a general nonnegative weight and used with `vᵢ = cᵢ − 59/100`,
which is nonnegative *by hypothesis*. The resulting condition is weaker but needs no
bootstrapping at all, and it still caps every `h_m`, `m ≤ 4`, below `13`. -/

theorem dot3_sum_right (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 p (fun i => ∑ y ∈ S, f y * y i) = ∑ y ∈ S, f y * dot3 p y := by
  simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem dot3_sum_both (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 (fun i => ∑ y ∈ S, f y * y i) (fun i => ∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * dot3 y y' := by
  have h : ∀ i : Fin 3, (∑ y ∈ S, f y * y i) * (∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * (y i * y' i) := by
    intro i
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  simp only [dot3, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- **The sign-free cap condition.** For unit vectors pairwise at inner product at most `1/2`
and any nonnegative weight `v`,

`2·(Σ vᵧ⟨p,y⟩)² ≤ Σ vᵧ² + (Σ vᵧ)²`.

Cauchy–Schwarz against `p` on the left; on the right the diagonal of the Gram matrix
contributes `Σvᵧ²` and the off-diagonal at most `½((Σv)² − Σv²)`, which is where the
nonnegativity of `v` is used. -/
theorem cap_copositive {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    {v : (Fin 3 → ℝ) → ℝ} (hv : ∀ y ∈ S, 0 ≤ v y) :
    2 * (∑ y ∈ S, v y * dot3 p y) ^ 2 ≤ (∑ y ∈ S, v y ^ 2) + (∑ y ∈ S, v y) ^ 2 := by
  classical
  set w : Fin 3 → ℝ := fun i => ∑ y ∈ S, v y * y i with hw
  have hpw : dot3 p w = ∑ y ∈ S, v y * dot3 p y := dot3_sum_right p S v
  have hww : dot3 w w = ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y' := dot3_sum_both S v
  -- split the double sum into diagonal and off-diagonal
  have hsplit : ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y'
      = (∑ y ∈ S, v y ^ 2) + ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.add_sum_erase S _ hy, hunit y hy]; ring
  have hoff : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y'
      ≤ (1/2) * ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    have hy'S := Finset.mem_of_mem_erase hy'
    have hne : y ≠ y' := (Finset.ne_of_mem_erase hy').symm
    have := hsep y hy y' hy'S hne
    have hvv : 0 ≤ v y * v y' := mul_nonneg (hv y hy) (hv y' hy'S)
    nlinarith [this, hvv]
  have hcross : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y'
      = (∑ y ∈ S, v y) ^ 2 - ∑ y ∈ S, v y ^ 2 := by
    have : ∀ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' = v y * (∑ y' ∈ S, v y') - v y ^ 2 := by
      intro y hy
      rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun y' => v y * v y') hy]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hcs := cauchy3 p w
  rw [hp, one_mul, hpw, hww, hsplit] at hcs
  rw [hcross] at hoff
  linarith [hcs, hoff]

/-! ### A tight majorant -/

/-- A **tight** degree-5 majorant of `c ↦ f(-c)` on `[59/100, 1]`.

`musinMaj`, built for `h₂`, sits a uniform `0.020`–`0.024` above `f(-c)`; summed over four cap
points that eats `0.08` of the `0.13` budget in `h₄`.  This one is the Chebyshev-optimal
degree-5 majorant, bumped by `1/500` so that the gap stays bounded away from zero (an
equioscillating majorant touches `f`, which would make the certificate below singular).  Its
gap is under `0.0064`, leaving margin `0.11` at `m = 4` instead of `0.034`. -/
noncomputable def musinMaj2 (c : ℝ) : ℝ := (131550023/1000000) + (-472486271/500000) * c ^ 1 + (2712544477/1000000) * c ^ 2 + (-970588931/250000) * c ^ 3 + (2760056463/1000000) * c ^ 4 + (-774046303/1000000) * c ^ 5

/-- `f(-c) ≤ musinMaj2 c` on the cap. Markov–Lukács again:
`400·(musinMaj2 c - f(-c)) = (c - 59/100)·s₁ + (1 - c)·s₂` with `s₁, s₂` sums of squares. -/
theorem musinF_le_maj2 {c : ℝ} (h1 : 59/100 ≤ c) (h2 : c ≤ 1) : musinF (-c) ≤ musinMaj2 c := by
  have h3 : (0:ℝ) ≤ c - 59/100 := by linarith
  have h4 : (0:ℝ) ≤ 1 - c := by linarith
  have hs1 : (0:ℝ) ≤ (480014358763/5125000) * ((1) + (-1455051441919/480014358763) * c ^ 1 + (2725627981045/1920057435052) * c ^ 2 + (9985669796793/3840114870104) * c ^ 3 + (-1916152357391/960028717526) * c ^ 4) ^ 2 + (104720027416570650554787/1968058870928300000) * ((1) * c ^ 1 + (-1795800790000612668254549/523600137082853252773935) * c ^ 2 + (2035883017602186091566428/523600137082853252773935) * c ^ 3 + (-1527518233147633994889557/1047200274165706505547870) * c ^ 4) ^ 2 + (977627295766378029788258136702947/42935211240793966727462670000000) * ((1) * c ^ 2 + (-3000974023241033924639861804296333/1955254591532756059576516273405894) * c ^ 3 + (661511957361585580713208122172648/977627295766378029788258136702947) * c ^ 4) ^ 2 + (29844169626897792998706635960053625952293/20041359563210749610659291802410413500000) * ((1) * c ^ 3 + (-7438092614390229999702164441752499813913/17053811215370167427832363405744929115596) * c ^ 4) ^ 2 + (13302616575670502662349023635703062964479501917/39954643418867249402350108550602405356539200000) * ((1) * c ^ 4) ^ 2 := by positivity
  have hs2 : (0:ℝ) ≤ (55289626882017/512500000) * ((1) + (-358106750250725/110579253764034) * c ^ 1 + (22851594748475/10052659433094) * c ^ 2 + (87632742822275/55289626882017) * c ^ 3 + (-181412950004675/110579253764034) * c ^ 4) ^ 2 + (51523924836017753402487071/1770995861064607031250) * ((1) * c ^ 1 + (-13722171506763566676453049525/3297531189505136217759172544) * c ^ 2 + (9328184308562922501663970825/1648765594752568108879586272) * c ^ 3 + (-8288448819289077375480699475/3297531189505136217759172544) * c ^ 4) ^ 2 + (249316291734781414435999946896236867751/6759938938485529246406303715200000000) * ((1) * c ^ 2 + (-426577345828752970701134320902535004550/249316291734781414435999946896236867751) * c ^ 3 + (208105141216637563331660473068110885425/249316291734781414435999946896236867751) * c ^ 4) ^ 2 + (1029955008080908211808251200206073258155809273187/511098398056301899593799891137285578889550000000) * ((1) * c ^ 3 + (-177465094974133496235539356557387301300314651550/343318336026969403936083733402024419385269757729) * c ^ 4) ^ 2 + (199311715477595857321615892474755335088514729429438199/563042071084229822455177322779320047791842402675560000) * ((1) * c ^ 4) ^ 2 := by positivity
  rw [musinF, musinMaj2, div_le_iff₀ (by norm_num : (0:ℝ) < 400)]
  nlinarith [mul_nonneg h3 hs1, mul_nonneg h4 hs2]

/-- `h₁ < 13`: one point in the cap. -/
theorem musin_h_1 {c₁ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁) ^ 2 ≤ ((c₁ - 59/100) ^ 2) + ((c₁ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) < 13 := by
  obtain ⟨x₁, rfl⟩ : ∃ x : ℝ, c₁ = (41 * x + 59) / 100 := ⟨(100 * c₁ - 59) / 41, by ring⟩
  have g0 : (0:ℝ) ≤ x₁ := by linarith
  have G0 : x₁ ≤ 1 := by linarith
  have e0 : (0:ℝ) ≤ (-2825761*x₁^4/50000000 - 4066339*x₁^3/25000000 + 10958439*x₁^2/50000000) := by nlinarith [hq, g0, G0]
  have e1 : (0:ℝ) ≤ (-2825761*x₁^5/50000000 - 4066339*x₁^4/25000000 + 10958439*x₁^3/50000000) := by nlinarith [hq, g0, G0]
  have e2 : (0:ℝ) ≤ (2825761*x₁^5/50000000 + 5306917*x₁^4/50000000 - 19091117*x₁^3/50000000 + 10958439*x₁^2/50000000) := by nlinarith [hq, g0, G0]
  have e3 : (0:ℝ) ≤ (x₁) := by nlinarith [hq, g0, G0]
  have e4 : (0:ℝ) ≤ (1 - x₁) := by nlinarith [hq, g0, G0]
  have p0 : (0:ℝ) ≤ ((787/625) + (-4537/10000) * x₁ ^ 1 + (-399/500) * x₁ ^ 2) ^ 2 + ((4727/5000) * x₁ ^ 1 + (-4659/5000) * x₁ ^ 2) ^ 2 + ((1671/10000) * x₁ ^ 2) ^ 2 + (16895838857/4000000000000000) * (1 - 1 * x₁ ^ 1) ^ 2 + (176381137983/2000000000000000) * (1 - 1 * x₁ ^ 2) ^ 2 + (38607536577/2000000000000000) * (1 * x₁ ^ 1 - 1 * x₁ ^ 2) ^ 2 + (187783044150479/20000000000000000) * (1) ^ 2 + (37326489087989/4000000000000000) * (1 * x₁ ^ 1) ^ 2 + (18829137412777/2000000000000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have p1 : (0:ℝ) ≤ ((8167/10000)) ^ 2 + (66715111/100000000) * (1) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have p2 : (0:ℝ) ≤ ((4201/5000)) ^ 2 + (17651849/25000000) * (1) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have p3 : (0:ℝ) ≤ ((11363/10000)) ^ 2 + (129130231/100000000) * (1) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have p4 : (0:ℝ) ≤ ((2283/1250) + (-887/1000) * x₁ ^ 1 + (-4671/5000) * x₁ ^ 2) ^ 2 + ((29463/10000) * x₁ ^ 1 + (-5883/2000) * x₁ ^ 2) ^ 2 + ((419/2500) * x₁ ^ 2) ^ 2 + (33/2500000) * (1 - 1 * x₁ ^ 1) ^ 2 + (89/12500000) * (1 - 1 * x₁ ^ 2) ^ 2 + (1121/20000000) * (1 * x₁ ^ 1 + 1 * x₁ ^ 2) ^ 2 + (117159/12500000) * (1) ^ 2 + (475403/50000000) * (1 * x₁ ^ 1) ^ 2 + (90622168140903/10000000000000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have p5 : (0:ℝ) ≤ ((10817/10000) + (-4127/10000) * x₁ ^ 1 + (-497/1000) * x₁ ^ 2) ^ 2 + ((1833/2500) * x₁ ^ 1 + (-1519/5000) * x₁ ^ 2) ^ 2 + ((4513/10000) * x₁ ^ 2) ^ 2 + (759/100000000) * (1 + 1 * x₁ ^ 1) ^ 2 + (549/10000000) * (1 + 1 * x₁ ^ 2) ^ 2 + (1287/50000000) * (1 * x₁ ^ 1 - 1 * x₁ ^ 2) ^ 2 + (5881131/50000000) * (1) ^ 2 + (5883657/50000000) * (1 * x₁ ^ 1) ^ 2 + (11765423/100000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hid : 2889/1000 - musinMaj2 ((41 * x₁ + 59) / 100)
      = (((787/625) + (-4537/10000) * x₁ ^ 1 + (-399/500) * x₁ ^ 2) ^ 2 + ((4727/5000) * x₁ ^ 1 + (-4659/5000) * x₁ ^ 2) ^ 2 + ((1671/10000) * x₁ ^ 2) ^ 2 + (16895838857/4000000000000000) * (1 - 1 * x₁ ^ 1) ^ 2 + (176381137983/2000000000000000) * (1 - 1 * x₁ ^ 2) ^ 2 + (38607536577/2000000000000000) * (1 * x₁ ^ 1 - 1 * x₁ ^ 2) ^ 2 + (187783044150479/20000000000000000) * (1) ^ 2 + (37326489087989/4000000000000000) * (1 * x₁ ^ 1) ^ 2 + (18829137412777/2000000000000000) * (1 * x₁ ^ 2) ^ 2) + (((8167/10000)) ^ 2 + (66715111/100000000) * (1) ^ 2) * (-2825761*x₁^4/50000000 - 4066339*x₁^3/25000000 + 10958439*x₁^2/50000000) + (((4201/5000)) ^ 2 + (17651849/25000000) * (1) ^ 2) * (-2825761*x₁^5/50000000 - 4066339*x₁^4/25000000 + 10958439*x₁^3/50000000) + (((11363/10000)) ^ 2 + (129130231/100000000) * (1) ^ 2) * (2825761*x₁^5/50000000 + 5306917*x₁^4/50000000 - 19091117*x₁^3/50000000 + 10958439*x₁^2/50000000) + (((2283/1250) + (-887/1000) * x₁ ^ 1 + (-4671/5000) * x₁ ^ 2) ^ 2 + ((29463/10000) * x₁ ^ 1 + (-5883/2000) * x₁ ^ 2) ^ 2 + ((419/2500) * x₁ ^ 2) ^ 2 + (33/2500000) * (1 - 1 * x₁ ^ 1) ^ 2 + (89/12500000) * (1 - 1 * x₁ ^ 2) ^ 2 + (1121/20000000) * (1 * x₁ ^ 1 + 1 * x₁ ^ 2) ^ 2 + (117159/12500000) * (1) ^ 2 + (475403/50000000) * (1 * x₁ ^ 1) ^ 2 + (90622168140903/10000000000000000) * (1 * x₁ ^ 2) ^ 2) * (x₁) + (((10817/10000) + (-4127/10000) * x₁ ^ 1 + (-497/1000) * x₁ ^ 2) ^ 2 + ((1833/2500) * x₁ ^ 1 + (-1519/5000) * x₁ ^ 2) ^ 2 + ((4513/10000) * x₁ ^ 2) ^ 2 + (759/100000000) * (1 + 1 * x₁ ^ 1) ^ 2 + (549/10000000) * (1 + 1 * x₁ ^ 2) ^ 2 + (1287/50000000) * (1 * x₁ ^ 1 - 1 * x₁ ^ 2) ^ 2 + (5881131/50000000) * (1) ^ 2 + (5883657/50000000) * (1 * x₁ ^ 1) ^ 2 + (11765423/100000000) * (1 * x₁ ^ 2) ^ 2) * (1 - x₁) := by
    simp only [musinMaj2]; ring
  have m1 := musinF_le_maj2 ha1 hb1
  have h1 : musinF 1 = 1011/100 := by rw [musinF]; norm_num
  linarith [hid, h1, m1, p0, mul_nonneg p1 e0, mul_nonneg p2 e1, mul_nonneg p3 e2, mul_nonneg p4 e3, mul_nonneg p5 e4]

-- H2 certificate adapted from Marek Wrzos, kissing-number-lean, lines 470–525.
-- The Gram sums and nonnegative multipliers are checked separately.

private noncomputable def cap2p0 (x₁ x₂ : ℝ) : ℝ :=
    (4727429951331337/2000000000000000) * x₁ ^ 4 +
    (-49485438203/125000000000) * x₁ ^ 3 * x₂ +
    (-1061567154018777/1000000000000000) * x₁ ^ 3 +
    (9068616781787/2500000000000) * x₁ ^ 2 * x₂ ^ 2 +
    (-495665840301/1250000000000) * x₁ ^ 2 * x₂ +
    (-2548996619837183/1000000000000000) * x₁ ^ 2 +
    (-49485438203/125000000000) * x₁ * x₂ ^ 3 +
    (-495665840301/1250000000000) * x₁ * x₂ ^ 2 +
    (3252158147447/2500000000000) * x₁ * x₂ +
    (-1063773055838857/2000000000000000) * x₁ +
    (4727429951331337/2000000000000000) * x₂ ^ 4 +
    (-1061567154018777/1000000000000000) * x₂ ^ 3 +
    (-2548996619837183/1000000000000000) * x₂ ^ 2 +
    (-1063773055838857/2000000000000000) * x₂ +
    (9064162067362297/5000000000000000)

private theorem cap2p0_nonneg (x₁ x₂ : ℝ) : 0 ≤ cap2p0 x₁ x₂ := by
  have h : 0 ≤
    ((269/200) + (-1977/10000) * x₂ + (-12431/10000) * x₂ ^ 2 + (-1977/10000) * x₁ + (81/200) * x₁ * x₂ + (-12431/10000) * x₁ ^ 2) ^ 2 +
    ((542/625) * x₂ + (-1791/2000) * x₂ ^ 2 + (767/10000) * x₁ + (-681/2000) * x₁ * x₂ + (-99/1250) * x₁ ^ 2) ^ 2 +
    ((14/125) * x₂ ^ 2 + (3/5000) * x₁ + (57/10000) * x₁ * x₂ + (393/10000) * x₁ ^ 2) ^ 2 +
    ((4319/5000) * x₁ + (-779/2500) * x₁ * x₂ + (-223/250) * x₁ ^ 2) ^ 2 +
    ((707/10000) * x₁ * x₂ + (3/500) * x₁ ^ 2) ^ 2 +
    ((261/2500) * x₁ ^ 2) ^ 2 +
    (147055838857/4000000000000000) * (1 - 1 * x₂) ^ 2 +
    (77619837183/2000000000000000) * (1 - 1 * x₂ ^ 2) ^ 2 +
    (147055838857/4000000000000000) * (1 - 1 * x₁) ^ 2 +
    (283147447/5000000000000) * (1 + 1 * x₁ * x₂) ^ 2 +
    (77619837183/2000000000000000) * (1 - 1 * x₁ ^ 2) ^ 2 +
    (66305981223/2000000000000000) * (1 * x₂ + 1 * x₂ ^ 2) ^ 2 +
    (5047/100000000) * (1 * x₂ + 1 * x₁) ^ 2 +
    (165590301/2500000000000) * (1 * x₂ - 1 * x₁ * x₂) ^ 2 +
    (187584699/2500000000000) * (1 * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (339/50000000) * (1 * x₂ ^ 2 + 1 * x₁) ^ 2 +
    (10600703/250000000000) * (1 * x₂ ^ 2 - 1 * x₁ * x₂) ^ 2 +
    (402731787/5000000000000) * (1 * x₂ ^ 2 + 1 * x₁ ^ 2) ^ 2 +
    (7849/100000000) * (1 * x₁ - 1 * x₁ * x₂) ^ 2 +
    (32425981223/2000000000000000) * (1 * x₁ + 1 * x₁ ^ 2) ^ 2 +
    (12315703/250000000000) * (1 * x₁ * x₂ - 1 * x₁ ^ 2) ^ 2 +
    (35996362264479/10000000000000000) * (1) ^ 2 +
    (14548852198697/4000000000000000) * (1 * x₂) ^ 2 +
    (7502847174131/2000000000000000) * (1 * x₂ ^ 2) ^ 2 +
    (14849212198697/4000000000000000) * (1 * x₁) ^ 2 +
    (18280943831/5000000000000) * (1 * x₁ * x₂) ^ 2 +
    (7482019414931/2000000000000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  convert h using 1
  unfold cap2p0
  ring

private noncomputable def cap2p6 (x₁ x₂ : ℝ) : ℝ :=
    (103201151193734903/10000000000000000) * x₁ ^ 4 +
    (166004356503/500000000000) * x₁ ^ 3 * x₂ +
    (-162417/10000) * x₁ ^ 3 +
    (631341856503/250000000000) * x₁ ^ 2 * x₂ ^ 2 +
    (168231/50000) * x₁ ^ 2 * x₂ +
    (11641/2500) * x₁ ^ 2 +
    (10809356503/250000000000) * x₁ * x₂ ^ 3 +
    (-15197/12500) * x₁ * x₂ ^ 2 +
    (-86799/50000) * x₁ * x₂ +
    (-1853/3125) * x₁ +
    (809024356503/500000000000) * x₂ ^ 4 +
    (-15243/12500) * x₂ ^ 3 +
    (171/6250) * x₂ ^ 2 +
    (-87139/50000) * x₂ +
    (19037/10000)

private theorem cap2p6_nonneg (x₁ x₂ : ℝ) : 0 ≤ cap2p6 x₁ x₂ := by
  have h : 0 ≤
    ((13783/10000) + (-3161/5000) * x₂ + (-6531/10000) * x₂ ^ 2 + (-2151/10000) * x₁ + (251/625) * x₁ * x₂ + (-1261/1000) * x₁ ^ 2) ^ 2 +
    ((5967/5000) * x₂ + (-8569/10000) * x₂ ^ 2 + (-13051/10000) * x₁ + (-421/1250) * x₁ * x₂ + (6787/5000) * x₁ ^ 2) ^ 2 +
    ((3367/5000) * x₂ ^ 2 + (-17983/10000) * x₁ + (-7/1000) * x₁ * x₂ + (4683/2500) * x₁ ^ 2) ^ 2 +
    ((2217/1250) * x₁ + (-3103/5000) * x₁ * x₂ + (-1146/625) * x₁ ^ 2) ^ 2 +
    ((673/5000) * x₁ * x₂ + (9/250) * x₁ ^ 2) ^ 2 +
    ((211/2000) * x₁ ^ 2) ^ 2 +
    (1437/50000000) * (1 - 1 * x₂) ^ 2 +
    (773/100000000) * (1 + 1 * x₂ ^ 2) ^ 2 +
    (767/100000000) * (1 - 1 * x₁) ^ 2 +
    (79/3125000) * (1 - 1 * x₁ * x₂) ^ 2 +
    (1237/10000000) * (1 - 1 * x₁ ^ 2) ^ 2 +
    (183/12500000) * (1 * x₂ + 1 * x₂ ^ 2) ^ 2 +
    (753/25000000) * (1 * x₂ + 1 * x₁) ^ 2 +
    (27/3125000) * (1 * x₂ + 1 * x₁ * x₂) ^ 2 +
    (279/6250000) * (1 * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (4661/50000000) * (1 * x₂ ^ 2 + 1 * x₁) ^ 2 +
    (6776503/500000000000) * (1 * x₂ ^ 2 + 1 * x₁ * x₂) ^ 2 +
    (43603497/500000000000) * (1 * x₂ ^ 2 - 1 * x₁ ^ 2) ^ 2 +
    (3727/50000000) * (1 * x₁ + 1 * x₁ * x₂) ^ 2 +
    (313/3125000) * (1 * x₁ + 1 * x₁ ^ 2) ^ 2 +
    (71083497/1000000000000) * (1 * x₁ * x₂ - 1 * x₁ ^ 2) ^ 2 +
    (379599/100000000) * (1) ^ 2 +
    (183641/50000000) * (1 * x₂) ^ 2 +
    (1773791503/500000000000) * (1 * x₂ ^ 2) ^ 2 +
    (166021/50000000) * (1 * x₁) ^ 2 +
    (3689583497/1000000000000) * (1 * x₁ * x₂) ^ 2 +
    (36391188824903/10000000000000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  convert h using 1
  unfold cap2p6
  ring

private noncomputable def cap2p7 (x₁ x₂ : ℝ) : ℝ :=
    (65139/100000) * x₁ ^ 4 +
    (43/625) * x₁ ^ 3 * x₂ +
    (-5967/10000) * x₁ ^ 3 +
    (89511/100000) * x₁ ^ 2 * x₂ ^ 2 +
    (-25591/50000) * x₁ ^ 2 * x₂ +
    (-6781/100000) * x₁ ^ 2 +
    (13583/50000) * x₁ * x₂ ^ 3 +
    (-6569/12500) * x₁ * x₂ ^ 2 +
    (4789/6250) * x₁ * x₂ +
    (-6163/12500) * x₁ +
    (23607/20000) * x₂ ^ 4 +
    (-71649/50000) * x₂ ^ 3 +
    (3621/50000) * x₂ ^ 2 +
    (-8123/25000) * x₂ +
    (53191/100000)

private theorem cap2p7_nonneg (x₁ x₂ : ℝ) : 0 ≤ cap2p7 x₁ x₂ := by
  have h : 0 ≤
    ((7267/10000) + (-559/2500) * x₂ + (-2731/5000) * x₂ ^ 2 + (-212/625) * x₁ + (3443/10000) * x₁ * x₂ + (-4259/10000) * x₁ ^ 2) ^ 2 +
    ((9013/10000) * x₂ + (-1163/1250) * x₂ ^ 2 + (633/10000) * x₁ + (-87/250) * x₁ * x₂ + (-129/2000) * x₁ ^ 2) ^ 2 +
    ((1117/10000) * x₂ ^ 2 + (17/1250) * x₁ + (1/1250) * x₁ * x₂ + (259/10000) * x₁ ^ 2) ^ 2 +
    ((3271/5000) * x₁ + (-589/2500) * x₁ * x₂ + (-839/1250) * x₁ ^ 2) ^ 2 +
    ((177/2500) * x₁ * x₂ + (57/10000) * x₁ ^ 2) ^ 2 +
    ((1039/10000) * x₁ ^ 2) ^ 2 +
    (753/25000000) * (1 + 1 * x₂) ^ 2 +
    (177/50000000) * (1 + 1 * x₂ ^ 2) ^ 2 +
    (73/3125000) * (1 - 1 * x₁) ^ 2 +
    (1281/100000000) * (1 - 1 * x₁ * x₂) ^ 2 +
    (3153/100000000) * (1 + 1 * x₁ ^ 2) ^ 2 +
    (127/2500000) * (1 * x₂ - 1 * x₂ ^ 2) ^ 2 +
    (3259/100000000) * (1 * x₂ + 1 * x₁) ^ 2 +
    (553/25000000) * (1 * x₂ - 1 * x₁ * x₂) ^ 2 +
    (2739/100000000) * (1 * x₂ - 1 * x₁ ^ 2) ^ 2 +
    (13/3125000) * (1 * x₂ ^ 2 + 1 * x₁) ^ 2 +
    (181/10000000) * (1 * x₂ ^ 2 + 1 * x₁ * x₂) ^ 2 +
    (41/100000000) * (1 * x₂ ^ 2 - 1 * x₁ ^ 2) ^ 2 +
    (29/625000) * (1 * x₁ - 1 * x₁ * x₂) ^ 2 +
    (1437/100000000) * (1 * x₁ + 1 * x₁ ^ 2) ^ 2 +
    (3237/100000000) * (1 * x₁ * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (14863/4000000) * (1) ^ 2 +
    (375833/100000000) * (1 * x₂) ^ 2 +
    (1527/400000) * (1 * x₂ ^ 2) ^ 2 +
    (378299/100000000) * (1 * x₁) ^ 2 +
    (375107/100000000) * (1 * x₁ * x₂) ^ 2 +
    (93123/25000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  convert h using 1
  unfold cap2p7
  ring

private noncomputable def cap2p8 (x₁ x₂ : ℝ) : ℝ :=
    (80903/50000) * x₁ ^ 4 +
    (1081/25000) * x₁ ^ 3 * x₂ +
    (-15243/12500) * x₁ ^ 3 +
    (252537/100000) * x₁ ^ 2 * x₂ ^ 2 +
    (-15197/12500) * x₁ ^ 2 * x₂ +
    (171/6250) * x₁ ^ 2 +
    (16601/50000) * x₁ * x₂ ^ 3 +
    (168231/50000) * x₁ * x₂ ^ 2 +
    (-86799/50000) * x₁ * x₂ +
    (-87139/50000) * x₁ +
    (103201151193734903/10000000000000000) * x₂ ^ 4 +
    (-162417/10000) * x₂ ^ 3 +
    (11641/2500) * x₂ ^ 2 +
    (-1853/3125) * x₂ +
    (19037/10000)

private theorem cap2p8_nonneg (x₁ x₂ : ℝ) : 0 ≤ cap2p8 x₁ x₂ := by
  have h : 0 ≤
    ((13783/10000) + (-2151/10000) * x₂ + (-1261/1000) * x₂ ^ 2 + (-3161/5000) * x₁ + (251/625) * x₁ * x₂ + (-6531/10000) * x₁ ^ 2) ^ 2 +
    ((2843/1000) * x₂ + (-29519/10000) * x₂ ^ 2 + (-2739/5000) * x₁ + (-2281/10000) * x₁ * x₂ + (-13/400) * x₁ ^ 2) ^ 2 +
    ((14/125) * x₂ ^ 2 + (63/2500) * x₁ + (-81/10000) * x₁ * x₂ + (187/10000) * x₁ ^ 2) ^ 2 +
    ((10599/10000) * x₁ + (-4969/10000) * x₁ * x₂ + (-9821/10000) * x₁ ^ 2) ^ 2 +
    ((2333/5000) * x₁ * x₂ + (-4531/10000) * x₁ ^ 2) ^ 2 +
    ((257/2000) * x₁ ^ 2) ^ 2 +
    (767/100000000) * (1 - 1 * x₂) ^ 2 +
    (1237/10000000) * (1 - 1 * x₂ ^ 2) ^ 2 +
    (1437/50000000) * (1 - 1 * x₁) ^ 2 +
    (79/3125000) * (1 - 1 * x₁ * x₂) ^ 2 +
    (773/100000000) * (1 + 1 * x₁ ^ 2) ^ 2 +
    (803/5000000) * (1 * x₂ + 1 * x₂ ^ 2) ^ 2 +
    (4041/50000000) * (1 * x₂ - 1 * x₁) ^ 2 +
    (623/50000000) * (1 * x₂ + 1 * x₁ * x₂) ^ 2 +
    (14431/100000000) * (1 * x₂ - 1 * x₁ ^ 2) ^ 2 +
    (4629/50000000) * (1 * x₂ ^ 2 + 1 * x₁) ^ 2 +
    (641/100000000) * (1 * x₂ ^ 2 + 1 * x₁ * x₂) ^ 2 +
    (559/4000000) * (1 * x₂ ^ 2 + 1 * x₁ ^ 2) ^ 2 +
    (1323/100000000) * (1 * x₁ - 1 * x₁ * x₂) ^ 2 +
    (4323/100000000) * (1 * x₁ + 1 * x₁ ^ 2) ^ 2 +
    (1083/20000000) * (1 * x₁ * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (379599/100000000) * (1) ^ 2 +
    (339713/100000000) * (1 * x₂) ^ 2 +
    (32134693734903/10000000000000000) * (1 * x₂ ^ 2) ^ 2 +
    (363667/100000000) * (1 * x₁) ^ 2 +
    (11861/3125000) * (1 * x₁ * x₂) ^ 2 +
    (339301/100000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  convert h using 1
  unfold cap2p8
  ring

private noncomputable def cap2p9 (x₁ x₂ : ℝ) : ℝ :=
    (23607/20000) * x₁ ^ 4 +
    (13583/50000) * x₁ ^ 3 * x₂ +
    (-71649/50000) * x₁ ^ 3 +
    (89511/100000) * x₁ ^ 2 * x₂ ^ 2 +
    (-6569/12500) * x₁ ^ 2 * x₂ +
    (3621/50000) * x₁ ^ 2 +
    (43/625) * x₁ * x₂ ^ 3 +
    (-25591/50000) * x₁ * x₂ ^ 2 +
    (4789/6250) * x₁ * x₂ +
    (-8123/25000) * x₁ +
    (65139/100000) * x₂ ^ 4 +
    (-5967/10000) * x₂ ^ 3 +
    (-6781/100000) * x₂ ^ 2 +
    (-6163/12500) * x₂ +
    (53191/100000)

private theorem cap2p9_nonneg (x₁ x₂ : ℝ) : 0 ≤ cap2p9 x₁ x₂ := by
  have h : 0 ≤
    ((7267/10000) + (-212/625) * x₂ + (-4259/10000) * x₂ ^ 2 + (-559/2500) * x₁ + (3443/10000) * x₁ * x₂ + (-2731/5000) * x₁ ^ 2) ^ 2 +
    ((3287/5000) * x₂ + (-421/625) * x₂ ^ 2 + (217/2500) * x₁ + (-67/250) * x₁ * x₂ + (-873/10000) * x₁ ^ 2) ^ 2 +
    ((557/5000) * x₂ ^ 2 + (31/10000) * x₁ + (23/5000) * x₁ * x₂ + (367/10000) * x₁ ^ 2) ^ 2 +
    ((8971/10000) * x₁ + (-3237/10000) * x₁ * x₂ + (-579/625) * x₁ ^ 2) ^ 2 +
    ((177/2500) * x₁ * x₂ + (29/5000) * x₁ ^ 2) ^ 2 +
    ((521/5000) * x₁ ^ 2) ^ 2 +
    (73/3125000) * (1 - 1 * x₂) ^ 2 +
    (3153/100000000) * (1 + 1 * x₂ ^ 2) ^ 2 +
    (753/25000000) * (1 + 1 * x₁) ^ 2 +
    (1281/100000000) * (1 - 1 * x₁ * x₂) ^ 2 +
    (177/50000000) * (1 + 1 * x₁ ^ 2) ^ 2 +
    (117/12500000) * (1 * x₂ + 1 * x₂ ^ 2) ^ 2 +
    (141/6250000) * (1 * x₂ + 1 * x₁) ^ 2 +
    (4/390625) * (1 * x₂ - 1 * x₁ * x₂) ^ 2 +
    (999/50000000) * (1 * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (381/10000000) * (1 * x₂ ^ 2 - 1 * x₁) ^ 2 +
    (13/100000000) * (1 * x₂ ^ 2 + 1 * x₁ * x₂) ^ 2 +
    (61/6250000) * (1 * x₂ ^ 2 + 1 * x₁ ^ 2) ^ 2 +
    (3511/100000000) * (1 * x₁ - 1 * x₁ * x₂) ^ 2 +
    (8301/100000000) * (1 * x₁ - 1 * x₁ ^ 2) ^ 2 +
    (439/12500000) * (1 * x₁ * x₂ + 1 * x₁ ^ 2) ^ 2 +
    (14863/4000000) * (1) ^ 2 +
    (38131/10000000) * (1 * x₂) ^ 2 +
    (376339/100000000) * (1 * x₂ ^ 2) ^ 2 +
    (93047/25000000) * (1 * x₁) ^ 2 +
    (377461/100000000) * (1 * x₁ * x₂) ^ 2 +
    (378773/100000000) * (1 * x₁ ^ 2) ^ 2 := by
    repeat' apply add_nonneg
    all_goals first | exact sq_nonneg _ | exact mul_nonneg (by norm_num) (sq_nonneg _)
  convert h using 1
  unfold cap2p9
  ring

private noncomputable def cap2slack (c₁ c₂ : ℝ) : ℝ :=
  (c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + ((c₁ - 59/100) + (c₂ - 59/100)) ^ 2 -
    2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂) ^ 2

private noncomputable def cap2weight (x₁ x₂ : ℝ) : ℝ :=
  31/4000 + (620503/50000) * (x₁ + x₂) + (97/12500) * ((1 - x₁) + (1 - x₂))

private theorem cap2identity (x₁ x₂ : ℝ) :
    2889/1000 - musinMaj2 ((41 * x₁ + 59) / 100) - musinMaj2 ((41 * x₂ + 59) / 100) =
      cap2p0 x₁ x₂ +
      cap2weight x₁ x₂ * cap2slack ((41 * x₁ + 59) / 100) ((41 * x₂ + 59) / 100) +
      cap2p6 x₁ x₂ * x₁ + cap2p7 x₁ x₂ * (1 - x₁) +
      cap2p8 x₁ x₂ * x₂ + cap2p9 x₁ x₂ * (1 - x₂) := by
  unfold musinMaj2 cap2p0 cap2weight cap2slack cap2p6 cap2p7 cap2p8 cap2p9
  ring

/-- `h₂ < 13`: two points in the cap. -/
theorem musin_h_2 {c₁ c₂ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1) (ha2 : 59/100 ≤ c₂) (hb2 : c₂ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂) ^ 2 ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2) + ((c₁ - 59/100) + (c₂ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) + musinF (-c₂) < 13 := by
  obtain ⟨x₁, rfl⟩ : ∃ x : ℝ, c₁ = (41 * x + 59) / 100 := ⟨(100 * c₁ - 59) / 41, by ring⟩
  obtain ⟨x₂, rfl⟩ : ∃ x : ℝ, c₂ = (41 * x + 59) / 100 := ⟨(100 * c₂ - 59) / 41, by ring⟩
  have g0 : (0:ℝ) ≤ x₁ := by linarith
  have G0 : x₁ ≤ 1 := by linarith
  have g1 : (0:ℝ) ≤ x₂ := by linarith
  have G1 : x₂ ≤ 1 := by linarith
  have s : 0 ≤ cap2slack ((41 * x₁ + 59) / 100) ((41 * x₂ + 59) / 100) :=
    sub_nonneg.mpr hq
  have z₁ := sub_nonneg.mpr G0
  have z₂ := sub_nonneg.mpr G1
  have w : 0 ≤ cap2weight x₁ x₂ := by
    unfold cap2weight
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg g0 g1)))
      (mul_nonneg (by norm_num) (add_nonneg z₁ z₂))
  have u : 0 ≤ 2889/1000 - musinMaj2 ((41 * x₁ + 59) / 100) -
      musinMaj2 ((41 * x₂ + 59) / 100) := by
    rw [cap2identity]
    have k := add_nonneg (cap2p0_nonneg x₁ x₂) (mul_nonneg w s)
    have k₁ := add_nonneg k (mul_nonneg (cap2p6_nonneg x₁ x₂) g0)
    have k₂ := add_nonneg k₁ (mul_nonneg (cap2p7_nonneg x₁ x₂) z₁)
    have k₃ := add_nonneg k₂ (mul_nonneg (cap2p8_nonneg x₁ x₂) g1)
    exact add_nonneg k₃ (mul_nonneg (cap2p9_nonneg x₁ x₂) z₂)
  have h1 : musinF 1 = 1011/100 := by rw [musinF]; norm_num
  linarith only [h1, u, musinF_le_maj2 ha1 hb1, musinF_le_maj2 ha2 hb2]

/-- The `m = 3` case of Musin's Lemma 3. -/
def MusinH3 : Prop := ∀ c₁ c₂ c₃ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) < 13

/-- The `m = 4` case of Musin's Lemma 3. -/
def MusinH4 : Prop := ∀ c₁ c₂ c₃ c₄ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 → 59/100 ≤ c₄ → c₄ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃ + (c₄ - 59/100) * c₄) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2 + (c₄ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100) + (c₄ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) + musinF (-c₄) < 13

/-! ### The assembly

`musin_lemma2` gives `N² ≤ ΣΣ f`. Musin's Lemma 3 gives the matching upper bound `ΣΣ f < 13N`,
one row at a time: the diagonal contributes `f(1)`, everything outside the cap contributes at
most `0` by `musin_f_nonpos`, and the cap contains at most four points by `cap_card_le_four`,
each of which is covered by one of `musin_h_0` … `musin_h_4`. Together `N < 13`. -/

/-- The four cap cases, indexed by a finite set instead of by arity. -/
theorem musin_cap_sum (H3 : MusinH3) (H4 : MusinH4)
    {C : Finset (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → ℝ} (hcard : C.card ≤ 4)
    (ha : ∀ y ∈ C, 59/100 ≤ g y) (hb : ∀ y ∈ C, g y ≤ 1)
    (hq : 2 * (∑ y ∈ C, (g y - 59/100) * g y) ^ 2
          ≤ (∑ y ∈ C, (g y - 59/100) ^ 2) + (∑ y ∈ C, (g y - 59/100)) ^ 2) :
    musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 := by
  interval_cases h : C.card
  · rw [Finset.card_eq_zero.mp h]; simpa using musin_h_zero
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at hq ⊢
    exact musin_h_1 (ha a (by simp)) (hb a (by simp)) (by linarith)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    simp only [Finset.sum_pair hab] at hq ⊢
    have e := musin_h_2 (ha a (by simp)) (hb a (by simp)) (ha b (by simp)) (hb b (by simp))
      (by linarith)
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
    simp only [hs] at hq ⊢
    have e := H3 (g a) (g b) (g c) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (by linarith)
    linarith
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c, d} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c + f d := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
    simp only [hs] at hq ⊢
    have e := H4 (g a) (g b) (g c) (g d) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (ha d (by simp)) (hb d (by simp))
      (by linarith)
    linarith

/-- **Musin's Lemma 3**: every row of `f(⟨u,v⟩)` sums to less than `13`.

The diagonal contributes `f(1) = 10.11`. Everything at inner product in `[−59/100, 1/2]`
contributes at most `0`. What is left is the cap around `−u`, which holds at most four points
by `cap_card_le_four`, and those are exactly the `h_m` cases. -/
theorem musin_row (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) {u : Fin 3 → ℝ} (hu : u ∈ S) :
    ∑ v ∈ S, musinF (dot3 u v) < 13 := by
  classical
  set p : Fin 3 → ℝ := fun i => -u i with hp
  set g : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hg
  have hpy : ∀ y, g y = -dot3 u y := fun y => by simp only [hg, hp, dot3]; ring
  have hpp : dot3 p p = 1 := by
    have := hunit u hu; simp only [hp, dot3] at *; linarith
  set C : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => 59/100 ≤ g y) with hC
  set R : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => ¬ (59/100 ≤ g y)) with hR
  have hsplit : ∑ v ∈ S, musinF (dot3 u v)
      = musinF 1 + ((∑ y ∈ C, musinF (dot3 u y)) + ∑ y ∈ R, musinF (dot3 u y)) := by
    rw [← Finset.add_sum_erase S _ hu, hunit u hu, hC, hR]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (S.erase u) _ _).symm
  have hrest : ∑ y ∈ R, musinF (dot3 u y) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy => ?_
    rw [hR, Finset.mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 : -59/100 ≤ dot3 u y := by rw [hpy] at hy2; push Not at hy2; linarith
    exact musin_f_nonpos h1
      (hcode u hu y (Finset.mem_of_mem_erase hy1) (Finset.ne_of_mem_erase hy1).symm)
  have hCsub : ∀ y ∈ C, y ∈ S := fun y hy =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
  have hCa : ∀ y ∈ C, 59/100 ≤ g y := fun y hy => (Finset.mem_filter.mp hy).2
  have hCb : ∀ y ∈ C, g y ≤ 1 := fun y hy => by
    have hu1 := hunit y (hCsub y hy)
    nlinarith [cauchy3 p y, hpp, hu1]
  have hcard : C.card ≤ 4 :=
    cap_card_le_four hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne) hCa
  have hq := cap_copositive (S := C) hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne)
      (v := fun y => g y - 59/100) (fun y hy => by linarith [hCa y hy])
  have hcap : musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 :=
    musin_cap_sum H3 H4 hcard hCa hCb hq
  have hrw : ∑ y ∈ C, musinF (dot3 u y) = ∑ y ∈ C, musinF (-(g y)) :=
    Finset.sum_congr rfl fun y _ => by rw [hpy, neg_neg]
  rw [hsplit, hrw]
  linarith

/-- **The kissing number of `S²` is at most twelve** — the Newton–Gregory question, settled.

`musin_lemma2` gives `N² ≤ ΣΣ f` from the degree-9 positive-definite kernel; `musin_row` gives
`ΣΣ f < 13N`. Hence `N < 13`. -/
theorem card_le_twelve (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) : S.card ≤ 12 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlo := musin_lemma2 hunit
  have hhi : ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < 13 * (S.card : ℝ) := by
    calc ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < ∑ _u ∈ S, (13 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun u hu => musin_row H3 H4 hunit hcode hu
      _ = 13 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hlt : (S.card : ℝ) < 13 := by nlinarith [hlo, hhi]
  have : S.card < 13 := by exact_mod_cast hlt
  omega

/-- **At most twelve unit vectors on `S²` have all pairwise distances at least one.** -/
theorem kissing_le_twelve (H3 : MusinH3) (H4 : MusinH4) (S : Finset E3)
    (hunit : ∀ u ∈ S, ‖u‖ = 1) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) :
    S.card ≤ 12 := by
  classical
  have hinj : Set.InjOn (fun u : E3 => WithLp.ofLp u) ↑S :=
    fun a _ b _ h => WithLp.ofLp_injective _ h
  rw [← Finset.card_image_of_injOn hinj]
  set T : Finset (Fin 3 → ℝ) := S.image (fun u : E3 => WithLp.ofLp u) with hT
  have hmem : ∀ x ∈ T, ∃ w ∈ S, WithLp.ofLp w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw, rfl⟩
  refine card_le_twelve H3 H4 (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    exact dot3_self_of_norm (hunit w hw)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    obtain ⟨w', hw', rfl⟩ := hmem y hy
    exact dot3_le_half (hunit w hw) (hunit w' hw')
      (hsep w hw w' hw' fun h => hxy (by rw [h]))

/-- **`KissingBound3`**, the hypothesis the whole 3D file was written against, discharged down
to the two remaining polynomial inequalities. -/
theorem kissingBound3_of (H3 : MusinH3) (H4 : MusinH4) : KissingBound3 :=
  fun S h1 h2 => kissing_le_twelve H3 H4 S h1 h2

end Kissing3D
