-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from v3 (88417dd9481d309e49e7894b95a5f721a6781aad) on 27 December 2026.
-- Selected the layer proof, changed namespace and imports, and ported to Lean 4.37.1.
-- See third-party/goel/ for LICENSE, LICENSE-APACHE and NOTICE.
module

public import FccGoelSites

@[expose] public section
noncomputable section
open Set Metric
namespace Fcc.Goel

theorem inner_le_half {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : 1 ≤ dist v w) :
    inner ℝ v w ≤ (1/2 : ℝ) := by
  have h1 := norm_sub_sq_real v w
  rw [← dist_eq_norm, hv, hw] at h1
  nlinarith

/-- The horizontal part lies in the hexagon cut out by the six basal contacts. -/
def InHex (v : E3) : Prop := |v 0| ≤ 1/2 ∧ |v 0 + √3 * v 1| ≤ 1 ∧ |v 0 - √3 * v 1| ≤ 1

theorem hex_norm : ∀ h ∈ Hex, N h = 9 := by decide +kernel

theorem inHex_of_dist {v : E3} (hv : ‖v‖ = 1) (h : ∀ P ∈ Hex, 1 ≤ dist v (pos P)) : InHex v := by
  have key : ∀ P ∈ Hex, v 0 * (((P.1 : ℝ) + P.2.1/2)/3) + v 1 * (√3/6*P.2.1)
      + v 2 * (√(2/3)*P.2.2) ≤ 1/2 := fun P hP => by
    have := inner_le_half hv (norm_pos_eq_one.mpr (hex_norm P hP)) (h P hP)
    rwa [inner_three] at this
  have k1 := key (3, 0, 0) (by decide)
  have k2 := key (-3, 0, 0) (by decide)
  have k3 := key (0, 3, 0) (by decide)
  have k4 := key (0, -3, 0) (by decide)
  have k5 := key (3, -3, 0) (by decide)
  have k6 := key (-3, 3, 0) (by decide)
  push_cast at k1 k2 k3 k4 k5 k6
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

theorem hexagon_sq {x t : ℝ} (h1 : |x| ≤ 1/2) (h2 : |x + t| ≤ 1) (h3 : |x - t| ≤ 1) :
    x^2 + t^2/3 ≤ 1/3 := by
  rw [abs_le] at h1 h2 h3
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 t with ht | ht <;> nlinarith

theorem hexagon_corner {x t : ℝ} (h1 : |x| ≤ 1/2) (h2 : |x + t| ≤ 1) (h3 : |x - t| ≤ 1)
    (h : x^2 + t^2/3 = 1/3) : (x = 1/2 ∧ t = 1/2) ∨ (x = 0 ∧ t = -1) ∨ (x = -1/2 ∧ t = 1/2) ∨
      (x = -1/2 ∧ t = -1/2) ∨ (x = 0 ∧ t = 1) ∨ (x = 1/2 ∧ t = -1/2) := by
  rw [abs_le] at h1 h2 h3
  have pos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1/2 → a + b ≤ 1 → a^2 + b^2/3 = 1/3 →
      (a = 0 ∧ b = 1) ∨ (a = 1/2 ∧ b = 1/2) := fun a b ha hb h4 h5 h6 => by
    have h7 : a*(1 - 2*a) = 0 := le_antisymm (by nlinarith) (mul_nonneg ha (by linarith))
    rcases mul_eq_zero.mp h7 with h8 | h8
    · left; subst h8; exact ⟨rfl, by nlinarith⟩
    · right
      have h9 : a = 1/2 := by linarith
      subst h9; exact ⟨rfl, by nlinarith⟩
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 t with ht | ht
  · rcases pos x t hx ht (by linarith) (by linarith) h with h4 | h4
    · tauto
    · tauto
  · rcases pos x (-t) hx (by linarith) (by linarith) (by linarith) (by rw [neg_sq]; exact h)
      with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · right; left; exact ⟨h4, by linarith⟩
    · right; right; right; right; right; exact ⟨h4, by linarith⟩
  · rcases pos (-x) t (by linarith) ht (by linarith) (by linarith) (by rw [neg_sq]; exact h)
      with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · right; right; right; right; left; exact ⟨by linarith, h5⟩
    · right; right; left; exact ⟨by linarith, h5⟩
  · rcases pos (-x) (-t) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [neg_sq, neg_sq]; exact h) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · right; left; exact ⟨by linarith, by linarith⟩
    · right; right; right; left; exact ⟨by linarith, by linarith⟩

theorem sqrt_three_mul_sq (y : ℝ) : (√3 * y)^2/3 = y^2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- The horizontal part of such a vector has squared length at most one third. -/
theorem planar_le {v : E3} (h : InHex v) : v 0^2 + v 1^2 ≤ 1/3 := by
  have := hexagon_sq h.1 h.2.1 h.2.2
  rwa [sqrt_three_mul_sq] at this

theorem height_ge {v : E3} (hv : ‖v‖ = 1) (h : InHex v) : 2/3 ≤ v 2^2 := by
  have h1 := norm_sq_three v
  rw [hv] at h1
  linarith [planar_le h]

/-- A vector whose horizontal part is a corner of the hexagon is a slanted contact. -/
theorem corner_point {v : E3} {s : ℤ} (hs : s = 1 ∨ s = -1) (hv : ‖v‖ = 1) (h : InHex v)
    (hz : 0 < s * v 2) (he : v 0^2 + v 1^2 = 1/3) :
    ∃ P ∈ Cap 1 s ∪ Cap (-1) s, pos P = v := by
  have h1 := norm_sq_three v
  have h3 := sq_sqrt_three
  have hne : √3 ≠ 0 := by positivity
  rw [hv] at h1
  have hz2 : v 2 = √(2/3) * s := by
    have h4 : (s * v 2)^2 = √(2/3)^2 := by
      rw [Real.sq_sqrt (by norm_num)]
      rcases hs with rfl | rfl <;> push_cast <;> linarith
    have h5 := (sq_eq_sq₀ hz.le sqrt_two_thirds_pos.le).mp h4
    rcases hs with rfl | rfl <;> push_cast at h5 ⊢ <;> linarith
  have mk : ∀ p q : ℤ, v 0 = ((p : ℝ) + q/2)/3 → √3 * v 1 = q/2 → pos (p, q, s) = v :=
    fun p q hp hq => ext_three hp.symm (mul_left_cancel₀ hne (by
      rw [hq, pos_one_apply]; linear_combination (q/6 : ℝ)*h3)) hz2.symm
  rcases hexagon_corner h.1 h.2.1 h.2.2 (by rw [sqrt_three_mul_sq]; exact he)
    with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact ⟨(1, 1, s), by simp [Cap], mk 1 1 (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩
  · exact ⟨(1, -2, s), by simp [Cap], mk 1 (-2) (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩
  · exact ⟨(-2, 1, s), by simp [Cap], mk (-2) 1 (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩
  · exact ⟨(-1, -1, s), by simp [Cap], mk (-1) (-1) (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩
  · exact ⟨(-1, 2, s), by simp [Cap], mk (-1) 2 (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩
  · exact ⟨(2, -1, s), by simp [Cap], mk 2 (-1) (by rw [h4]; norm_num) (by rw [h5]; norm_num)⟩

theorem height_mul {s : ℤ} (hs : s = 1 ∨ s = -1) {a b : ℝ} (ha : 0 < s * a) (hb : 0 < s * b)
    (h1 : 2/3 ≤ a^2) (h2 : 2/3 ≤ b^2) : 2/3 ≤ a * b := by
  have hab : 0 < a * b := by
    rcases hs with rfl | rfl <;> push_cast at ha hb <;> nlinarith
  by_contra hcon
  push Not at hcon
  have h3 : (2/3 : ℝ)*(2/3) ≤ a^2 * b^2 := mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
  nlinarith

/-- The vectors of a set on one side of the plane, away from the hexagon. -/
def side (S : Set E3) (s : ℤ) : Set E3 := {v ∈ S | v ∉ pos '' (Hex : Set Z3) ∧ 0 < s * v 2}

theorem cap_triple : ∀ s ∈ ({1, -1} : Finset ℤ), ∀ P ∈ Cap 1 s ∪ Cap (-1) s,
    ∀ Q ∈ Cap 1 s ∪ Cap (-1) s, ∀ R ∈ Cap 1 s ∪ Cap (-1) s, B P Q = 9 → B P R = 9 → B Q R = 9 →
    ∃ ε ∈ ({1, -1} : Finset ℤ), ({P, Q, R} : Finset Z3) = Cap ε s := by decide +kernel

section Star
variable {S : Set E3} {s : ℤ}

theorem side_inHex (h1 : ∀ v ∈ S, ‖v‖ = 1) (hs : S.Pairwise fun a b => 1 ≤ dist a b)
    (hH : pos '' (Hex : Set Z3) ⊆ S) {v : E3} (hv : v ∈ S) (hn : v ∉ pos '' (Hex : Set Z3)) :
    InHex v :=
  inHex_of_dist (h1 v hv) fun P hP => hs hv (hH ⟨P, hP, rfl⟩) fun h => hn ⟨P, hP, h.symm⟩

/-- Two vectors on one side have strongly opposed horizontal parts. -/
theorem side_pair (h1 : ∀ v ∈ S, ‖v‖ = 1) (hs : S.Pairwise fun a b => 1 ≤ dist a b)
    (hH : pos '' (Hex : Set Z3) ⊆ S) (hs1 : s = 1 ∨ s = -1) {v w : E3} (hv : v ∈ side S s)
    (hw : w ∈ side S s) (hne : v ≠ w) :
    v 0 * w 0 + v 1 * w 1 + v 2 * w 2 ≤ 1/2 ∧ 2/3 ≤ v 2 * w 2 := by
  have h2 := inner_le_half (h1 v hv.1) (h1 w hw.1) (hs hv.1 hw.1 hne)
  rw [inner_three] at h2
  exact ⟨h2, height_mul hs1 hv.2.2 hw.2.2
    (height_ge (h1 v hv.1) (side_inHex h1 hs hH hv.1 hv.2.1))
    (height_ge (h1 w hw.1) (side_inHex h1 hs hH hw.1 hw.2.1))⟩

theorem side_encard_le (h1 : ∀ v ∈ S, ‖v‖ = 1) (hs : S.Pairwise fun a b => 1 ≤ dist a b)
    (hH : pos '' (Hex : Set Z3) ⊆ S) (hs1 : s = 1 ∨ s = -1) : (side S s).encard ≤ 3 := by
  by_contra hcon
  push Not at hcon
  have h4 : ((4 : ℕ) : ℕ∞) ≤ (side S s).encard := by
    have := Order.add_one_le_of_lt hcon
    exact_mod_cast this
  obtain ⟨f, hf, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp h4
  have hp := fun i j (hij : i ≠ j) =>
    side_pair h1 hs hH hs1 (hf i) (hf j) fun h => hij (hinj h)
  have hq := fun i => planar_le (side_inHex h1 hs hH (hf i).1 (hf i).2.1)
  have p01 := hp 0 1 (by decide)
  have p02 := hp 0 2 (by decide)
  have p03 := hp 0 3 (by decide)
  have p12 := hp 1 2 (by decide)
  have p13 := hp 1 3 (by decide)
  have p23 := hp 2 3 (by decide)
  have e0 := sq_nonneg (f 0 0 + f 1 0 + f 2 0 + f 3 0)
  have e1 := sq_nonneg (f 0 1 + f 1 1 + f 2 1 + f 3 1)
  linarith [hq 0, hq 1, hq 2, hq 3, p01.1, p01.2, p02.1, p02.2, p03.1, p03.2, p12.1, p12.2,
    p13.1, p13.2, p23.1, p23.2]

theorem side_three (h1 : ∀ v ∈ S, ‖v‖ = 1) (hs : S.Pairwise fun a b => 1 ≤ dist a b)
    (hH : pos '' (Hex : Set Z3) ⊆ S) (hs1 : s = 1 ∨ s = -1) (hc : (side S s).encard = 3) :
    ∃ ε ∈ ({1, -1} : Finset ℤ), side S s = pos '' (Cap ε s : Set Z3) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Set.encard_eq_three.mp hc
  have hx : x ∈ side S s := by rw [hS]; simp
  have hy : y ∈ side S s := by rw [hS]; simp
  have hz : z ∈ side S s := by rw [hS]; simp
  have pxy := side_pair h1 hs hH hs1 hx hy hxy
  have pxz := side_pair h1 hs hH hs1 hx hz hxz
  have pyz := side_pair h1 hs hH hs1 hy hz hyz
  have ix := side_inHex h1 hs hH hx.1 hx.2.1
  have iy := side_inHex h1 hs hH hy.1 hy.2.1
  have iz := side_inHex h1 hs hH hz.1 hz.2.1
  have qx := planar_le ix
  have qy := planar_le iy
  have qz := planar_le iz
  have e0 := sq_nonneg (x 0 + y 0 + z 0)
  have e1 := sq_nonneg (x 1 + y 1 + z 1)
  obtain ⟨pxy1, pxy2⟩ := pxy
  obtain ⟨pxz1, pxz2⟩ := pxz
  obtain ⟨pyz1, pyz2⟩ := pyz
  obtain ⟨P, hP, rfl⟩ := corner_point hs1 (h1 x hx.1) ix hx.2.2 (by linarith)
  obtain ⟨Q, hQ, rfl⟩ := corner_point hs1 (h1 y hy.1) iy hy.2.2 (by linarith)
  obtain ⟨R, hR, rfl⟩ := corner_point hs1 (h1 z hz.1) iz hz.2.2 (by linarith)
  have hB : ∀ P Q : Z3, pos P 0 * pos Q 0 + pos P 1 * pos Q 1 + pos P 2 * pos Q 2 = 1/2 →
      B P Q = 9 := fun P Q h => by
    rw [← inner_three, inner_pos] at h
    exact_mod_cast (by linarith : (B P Q : ℝ) = 9)
  obtain ⟨ε, hε, he⟩ := cap_triple s (by simpa using hs1) P hP Q hQ R hR
    (hB P Q (by linarith)) (hB P R (by linarith)) (hB Q R (by linarith))
  refine ⟨ε, hε, ?_⟩
  rw [hS, ← he]
  simp [image_insert_eq]

/-- Twelve separated unit vectors that contain the hexagon form a star. -/
theorem star_of_hex (h1 : ∀ v ∈ S, ‖v‖ = 1) (hs : S.Pairwise fun a b => 1 ≤ dist a b)
    (hH : pos '' (Hex : Set Z3) ⊆ S) (hc : 12 ≤ S.encard) :
    ∃ ε ∈ ({1, -1} : Set ℤ), ∃ ε' ∈ ({1, -1} : Set ℤ), S = pos '' (Star ε ε' : Set Z3) := by
  have hS : S = pos '' (Hex : Set Z3) ∪ side S 1 ∪ side S (-1) := by
    apply Subset.antisymm
    · intro v hv
      by_cases hn : v ∈ pos '' (Hex : Set Z3)
      · exact Or.inl (Or.inl hn)
      · have h2 := height_ge (h1 v hv) (side_inHex h1 hs hH hv hn)
        rcases lt_trichotomy (v 2) 0 with h3 | h3 | h3
        · exact Or.inr ⟨hv, hn, by push_cast; linarith⟩
        · rw [h3] at h2; norm_num at h2
        · exact Or.inl (Or.inr ⟨hv, hn, by push_cast; linarith⟩)
    · rintro v ((hv | hv) | hv)
      · exact hH hv
      · exact hv.1
      · exact hv.1
  have h6 : (pos '' (Hex : Set Z3)).encard = 6 := by
    rw [pos_inj.encard_image, Set.encard_coe_eq_coe_finsetCard]
    rfl
  have hu := side_encard_le (s := 1) h1 hs hH (Or.inl rfl)
  have hl := side_encard_le (s := -1) h1 hs hH (Or.inr rfl)
  have ht : S.encard ≤ 6 + (side S 1).encard + (side S (-1)).encard := by
    calc S.encard = (pos '' (Hex : Set Z3) ∪ side S 1 ∪ side S (-1)).encard := by rw [← hS]
      _ ≤ _ := (Set.encard_union_le _ _).trans
        (add_le_add_left ((Set.encard_union_le _ _).trans (by rw [h6])) _)
  have h12 := hc.trans ht
  have hfu : (side S 1).encard = 3 ∧ (side S (-1)).encard = 3 := by
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hu)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hl)
    rw [← ha, ← hb] at h12
    rw [← ha] at hu
    rw [← hb] at hl
    rw [← ha, ← hb]
    norm_cast at hu hl h12 ⊢
    omega
  obtain ⟨ε, hε, he⟩ := side_three h1 hs hH (Or.inl rfl) hfu.1
  obtain ⟨ε', hε', he'⟩ := side_three h1 hs hH (Or.inr rfl) hfu.2
  refine ⟨ε, by simpa using hε, ε', by simpa using hε', ?_⟩
  rw [hS, he, he', ← image_union, ← image_union, Star, Finset.coe_union, Finset.coe_union]

end Star

end Fcc.Goel
