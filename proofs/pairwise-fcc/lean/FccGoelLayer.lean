-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from v3 (88417dd9481d309e49e7894b95a5f721a6781aad) on 27 December 2026.
-- Selected the layer proof, changed namespace and imports, and ported to Lean 4.37.1.
-- See third-party/goel/ for LICENSE, LICENSE-APACHE and NOTICE.
module

public import FccGoelHex
public import FccGoelStars

@[expose] public section
noncomputable section
open Set Metric
namespace Fcc.Goel

/-- Every star is a cubic or a hexagonal star up to a linear isometry. -/
def StarsFH (Y : Set E3) : Prop :=
  ∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starF ∨ starOf Y y = g '' starH

variable {Y : Set E3}

/-! ### Stars of a packing -/

theorem starOf_norm {y v : E3} (hv : v ∈ starOf Y y) : ‖v‖ = 1 := hv.2

theorem starOf_separated (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (y : E3) :
    (starOf Y y).Pairwise fun a b => 1 ≤ dist a b := by
  intro a ha b hb hne
  have h1 : 1 ≤ dist (y + a) (y + b) := hs ha.1 hb.1 fun h => hne (add_left_cancel h)
  rwa [dist_add_left] at h1

theorem encard_star {ε ε' : ℤ} (hε : ε ∈ ({1, -1} : Finset ℤ)) (hε' : ε' ∈ ({1, -1} : Finset ℤ)) :
    (pos '' (Star ε ε' : Set Z3)).encard = 12 := by
  rw [pos_inj.encard_image, encard_coe_eq_coe_finsetCard, card_star ε hε ε' hε']
  rfl

theorem starOf_encard (hst : StarsFH Y) {y : E3} (hy : y ∈ Y) : (starOf Y y).encard = 12 := by
  obtain ⟨g, h | h⟩ := hst y hy
  · rw [h, g.injective.encard_image, starF, encard_star (by decide) (by decide)]
  · rw [h, g.injective.encard_image, starH, encard_star (by decide) (by decide)]

/-- A star that contains the hexagon is one of the four standard stars. -/
theorem star_standard (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hst : StarsFH Y) {y : E3}
    (hy : y ∈ Y) (hH : pos '' (Hex : Set Z3) ⊆ starOf Y y) :
    ∃ ε ∈ ({1, -1} : Finset ℤ), ∃ ε' ∈ ({1, -1} : Finset ℤ),
      starOf Y y = pos '' (Star ε ε' : Set Z3) := by
  obtain ⟨ε, hε, ε', hε', h⟩ := star_of_hex (fun v hv => starOf_norm hv) (starOf_separated hs y) hH
    (starOf_encard hst hy).ge
  exact ⟨ε, by simpa using hε, ε', by simpa using hε', h⟩

/-! ### Rigid motions -/

/-- The set seen from the point `y₁` in the frame `k`. -/
def view (k : E3 ≃ₗᵢ[ℝ] E3) (y₁ : E3) (Y : Set E3) : Set E3 := (fun y => k (y - y₁)) '' Y

theorem mem_view {k : E3 ≃ₗᵢ[ℝ] E3} {y₁ v : E3} : v ∈ view k y₁ Y ↔ y₁ + k.symm v ∈ Y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem starOf_view (k : E3 ≃ₗᵢ[ℝ] E3) (y₁ y : E3) :
    starOf (view k y₁ Y) (k (y - y₁)) = k '' starOf Y y := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨k.symm v, ⟨?_, by simpa using h2⟩, by simp⟩
    rw [mem_view, map_add, k.symm_apply_apply] at h1
    rwa [← add_assoc, add_sub_cancel] at h1
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    refine ⟨mem_view.mpr ?_, by simpa using h2⟩
    rw [map_add, k.symm_apply_apply, k.symm_apply_apply, ← add_assoc, add_sub_cancel]
    exact h1

theorem view_separated (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (k : E3 ≃ₗᵢ[ℝ] E3) (y₁ : E3) :
    (view k y₁ Y).Pairwise fun a b => 1 ≤ dist a b := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  have := hs ha hb fun h => hne (by rw [h])
  simpa [k.dist_map] using this

theorem view_stars (hst : StarsFH Y) (k : E3 ≃ₗᵢ[ℝ] E3) (y₁ : E3) : StarsFH (view k y₁ Y) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, h⟩ := hst y hy
  refine ⟨g.trans k, ?_⟩
  simp only [starOf_view, LinearIsometryEquiv.coe_trans, image_comp]
  exact h.imp (fun h => by rw [h]) (fun h => by rw [h])

/-! ### Stars that contain a hexagon -/

/-- In a rotated star, two contacts with two common contacts generate a hexagon in the star. -/
theorem hexagon_in_star {ε ε' : ℤ} (hε : ε ∈ ({1, -1} : Finset ℤ))
    (hε' : ε' ∈ ({1, -1} : Finset ℤ)) (g : E3 ≃ₗᵢ[ℝ] E3) {a b c c' : E3}
    (ha : a ∈ g '' (pos '' (Star ε ε' : Set Z3))) (hb : b ∈ g '' (pos '' (Star ε ε' : Set Z3)))
    (hc : c ∈ g '' (pos '' (Star ε ε' : Set Z3))) (hc' : c' ∈ g '' (pos '' (Star ε ε' : Set Z3)))
    (hne : c ≠ c') (hab : inner ℝ a b = (1/2 : ℝ)) (hac : inner ℝ a c = (1/2 : ℝ))
    (hbc : inner ℝ b c = (1/2 : ℝ)) (hac' : inner ℝ a c' = (1/2 : ℝ))
    (hbc' : inner ℝ b c' = (1/2 : ℝ)) :
    ∀ v ∈ ({a, -a, b, -b, a - b, b - a} : Set E3), v ∈ g '' (pos '' (Star ε ε' : Set Z3)) := by
  obtain ⟨_, ⟨α, hα, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ := hb
  obtain ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩ := hc
  obtain ⟨_, ⟨γ', hγ', rfl⟩, rfl⟩ := hc'
  have key : ∀ P Q : Z3, inner ℝ (g (pos P)) (g (pos Q)) = (1/2 : ℝ) → B P Q = 9 := fun P Q h => by
    rw [g.inner_map_map, inner_pos] at h
    exact_mod_cast (by linarith : (B P Q : ℝ) = 9)
  have hcard : 1 < ((Star ε ε').filter fun c => B α c = 9 ∧ B β c = 9).card :=
    Finset.one_lt_card.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, key _ _ hac, key _ _ hbc⟩, γ',
      Finset.mem_filter.mpr ⟨hγ', key _ _ hac', key _ _ hbc'⟩, fun h => hne (by rw [h])⟩
  obtain ⟨-, h1, h2⟩ := double_cap ε hε ε' hε' α hα β hβ (key _ _ hab) hcard
  have h3 := hex_eq α h1 β h2 (key _ _ hab)
  have h4 : ∀ P ∈ ({α, -α, β, -β, α - β, β - α} : Finset Z3),
      g (pos P) ∈ g '' (pos '' (Star ε ε' : Set Z3)) := fun P hP => by
    rw [← h3] at hP
    exact ⟨_, ⟨P, by simp [Star, hP], rfl⟩, rfl⟩
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4 α (by simp)
  · rw [← map_neg, ← pos_neg]; exact h4 (-α) (by simp)
  · exact h4 β (by simp)
  · rw [← map_neg, ← pos_neg]; exact h4 (-β) (by simp)
  · rw [← map_sub, ← pos_sub]; exact h4 (α - β) (by simp)
  · rw [← map_sub, ← pos_sub]; exact h4 (β - α) (by simp)

/-- Around a basal neighbour, the hexagonal star shows a hexagon and one point of each cap. -/
theorem neighbour_hexagonal : ∀ h ∈ Hex, ∃ h₁ ∈ Hex, ∃ c₁ ∈ Cap 1 1, ∃ c₂ ∈ Cap 1 (-1),
    c₁ - h ∈ Cap 1 1 ∧ c₂ - h ∈ Cap 1 (-1) ∧ N (h₁ - h) = 9 ∧ B (-h) (h₁ - h) = 9 ∧
    B (-h) (c₁ - h) = 9 ∧ B (h₁ - h) (c₁ - h) = 9 ∧ B (-h) (c₂ - h) = 9 ∧
    B (h₁ - h) (c₂ - h) = 9 ∧
    Hex = {-h, -(-h), h₁ - h, -(h₁ - h), -h - (h₁ - h), h₁ - h - -h} := by decide +kernel

/-- Around a basal neighbour, a hexagon shows half of the hexagon there. -/
theorem neighbour_basal : ∀ h ∈ Hex, ∃ h₁ ∈ Hex, h - h₁ ∈ Hex ∧ h₁ - h ∈ Hex ∧ -h ∈ Hex ∧
    -h₁ ∈ Hex ∧ Hex = {-h, h, h₁ - h, h - h₁, -h₁, h₁} := by decide +kernel

theorem cap_sub_star (ε ε' : ℤ) : Cap ε 1 ⊆ Star ε ε' ∧ Cap ε' (-1) ⊆ Star ε ε' ∧ Hex ⊆ Star ε ε' :=
  ⟨fun x hx => by simp [Star, hx], fun x hx => by simp [Star, hx], fun x hx => by simp [Star, hx]⟩

theorem cap_unique : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (∀ c ∈ Cap 1 1, c ∈ Star ε ε' → ε = 1) ∧ (∀ c ∈ Cap 1 (-1), c ∈ Star ε ε' → ε' = 1) := by
  decide +kernel

theorem mem_starOf {y : E3} {P : Z3} (hP : N P = 9) (h : y + pos P ∈ Y) : pos P ∈ starOf Y y :=
  ⟨h, norm_pos_eq_one.mpr hP⟩

theorem mem_starOf_add {y : E3} {P h : Z3} (hP : N (P - h) = 9) (hy : y + pos P ∈ Y) :
    pos (P - h) ∈ starOf Y (y + pos h) :=
  mem_starOf hP (by rwa [add_assoc, ← pos_add, add_sub_cancel])

theorem inner_half {P Q : Z3} (h : B P Q = 9) : inner ℝ (pos P) (pos Q) = (1/2 : ℝ) := by
  rw [inner_pos, h]; norm_num

theorem cap_norm : ∀ s ∈ ({1, -1} : Finset ℤ), ∀ P ∈ Cap 1 s, N P = 9 := by decide +kernel

/-- The standard hexagonal star passes from a point to its basal neighbours. -/
theorem hexagonal_step (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hst : StarsFH Y) {y : E3}
    (hy : y ∈ Y) (hS : starOf Y y = starH) {h : Z3} (hh : h ∈ Hex) :
    y + pos h ∈ Y ∧ starOf Y (y + pos h) = starH := by
  have mem : ∀ P ∈ Star 1 1, y + pos P ∈ Y := fun P hP => by
    have : pos P ∈ starOf Y y := by rw [hS]; exact ⟨P, hP, rfl⟩
    exact this.1
  obtain ⟨s1, s2, s3⟩ := cap_sub_star 1 1
  obtain ⟨h₁, hh₁, c₁, hc₁, c₂, hc₂, k1, k2, n1, b1, b2, b3, b4, b5, hHex⟩ :=
    neighbour_hexagonal h hh
  have hyh := mem h (s3 hh)
  have m1 : pos (-h) ∈ starOf Y (y + pos h) := by
    have := mem_starOf_add (Y := Y) (y := y) (P := 0) (h := h)
      (by rw [zero_sub, N_neg]; exact hex_norm h hh) (by simpa using hy)
    rwa [zero_sub] at this
  have m2 : pos (h₁ - h) ∈ starOf Y (y + pos h) := mem_starOf_add n1 (mem h₁ (s3 hh₁))
  have m3 : pos (c₁ - h) ∈ starOf Y (y + pos h) :=
    mem_starOf_add (cap_norm 1 (by decide) _ k1) (mem c₁ (s1 hc₁))
  have m4 : pos (c₂ - h) ∈ starOf Y (y + pos h) :=
    mem_starOf_add (cap_norm (-1) (by decide) _ k2) (mem c₂ (s2 hc₂))
  have hne : pos (c₁ - h) ≠ pos (c₂ - h) := fun he => by
    have h1 : ∀ P ∈ Cap 1 1, P ∉ Cap 1 (-1) := by decide +kernel
    have h2 := h1 _ k1
    rw [pos_inj he] at h2
    exact h2 k2
  have hexa : ∀ v ∈ ({pos (-h), -pos (-h), pos (h₁ - h), -pos (h₁ - h), pos (-h) - pos (h₁ - h),
      pos (h₁ - h) - pos (-h)} : Set E3), v ∈ starOf Y (y + pos h) := by
    obtain ⟨g, hg | hg⟩ := hst _ hyh
    · rw [hg] at m1 m2 m3 m4 ⊢
      exact hexagon_in_star (by decide) (by decide) g m1 m2 m3 m4 hne (inner_half b1)
        (inner_half b2) (inner_half b3) (inner_half b4) (inner_half b5)
    · rw [hg] at m1 m2 m3 m4 ⊢
      exact hexagon_in_star (by decide) (by decide) g m1 m2 m3 m4 hne (inner_half b1)
        (inner_half b2) (inner_half b3) (inner_half b4) (inner_half b5)
  have hH : pos '' (Hex : Set Z3) ⊆ starOf Y (y + pos h) := by
    rintro _ ⟨P, hP, rfl⟩
    refine hexa _ ?_
    rw [Finset.mem_coe, hHex] at hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    simp only [mem_insert_iff, mem_singleton_iff, ← pos_neg, ← pos_sub]
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨ε, hε, ε', hε', hE⟩ := star_standard hs hst hyh hH
  have back : ∀ P, pos P ∈ starOf Y (y + pos h) → P ∈ Star ε ε' := fun P hP => by
    rw [hE] at hP
    exact pos_inj.mem_set_image.mp hP
  have u1 := (cap_unique ε hε ε' hε').1 _ k1 (back _ m3)
  have u2 := (cap_unique ε hε ε' hε').2 _ k2 (back _ m4)
  exact ⟨hyh, by rw [hE, u1, u2, starH]⟩

/-- If all stars are cubic, a hexagon in a star passes to the basal neighbours. -/
theorem cubic_step (hst : ∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starF) {y : E3}
    (hy : y ∈ Y) (hS : pos '' (Hex : Set Z3) ⊆ starOf Y y) {h : Z3} (hh : h ∈ Hex) :
    y + pos h ∈ Y ∧ pos '' (Hex : Set Z3) ⊆ starOf Y (y + pos h) := by
  have mem : ∀ P ∈ Hex, y + pos P ∈ Y := fun P hP => (hS ⟨P, hP, rfl⟩).1
  obtain ⟨h₁, hh₁, k1, k2, k3, k4, hHex⟩ := neighbour_basal h hh
  have hyh := mem h hh
  have m1 : pos (-h) ∈ starOf Y (y + pos h) := by
    have := mem_starOf_add (Y := Y) (y := y) (P := 0) (h := h)
      (by rw [zero_sub]; exact hex_norm _ k3) (by simpa using hy)
    rwa [zero_sub] at this
  have m2 : pos (h₁ - h) ∈ starOf Y (y + pos h) := mem_starOf_add (hex_norm _ k2) (mem h₁ hh₁)
  have m3 : pos (-h₁) ∈ starOf Y (y + pos h) := by
    have := mem_starOf_add (Y := Y) (y := y) (P := h - h₁) (h := h)
      (by rw [sub_sub_cancel_left]; exact hex_norm _ k4) (mem _ k1)
    rwa [sub_sub_cancel_left] at this
  have sym : ∀ P, pos P ∈ starOf Y (y + pos h) → pos (-P) ∈ starOf Y (y + pos h) := fun P hP => by
    obtain ⟨g, hg⟩ := hst _ hyh
    rw [hg] at hP ⊢
    obtain ⟨w, hw, he⟩ := hP
    exact ⟨-w, starF_neg hw, by rw [map_neg, he, pos_neg]⟩
  refine ⟨hyh, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [Finset.mem_coe, hHex] at hP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact m1
  · simpa using sym _ m1
  · exact m2
  · simpa using sym _ m2
  · exact m3
  · simpa using sym _ m3

/-! ### The layer -/

/-- A property that passes to the six basal neighbours holds on a whole planar lattice. -/
theorem lattice_induction {p : E3 → Prop} {y₀ : E3} (h0 : p y₀)
    (hstep : ∀ y, p y → ∀ h ∈ Hex, p (y + pos h)) (a b : ℤ) : p (y₀ + pos (3*a, 3*b, 0)) := by
  have hb : p (y₀ + pos (0, 3*b, 0)) := by
    induction b using Int.induction_on with
    | zero => simpa [show ((0, 0, 0) : Z3) = 0 from rfl] using h0
    | succ i ih =>
      have := hstep _ ih (0, 3, 0) (by decide)
      rw [add_assoc, ← pos_add] at this
      convert this using 3
      simp [mul_add]
    | pred i ih =>
      have := hstep _ ih (0, -3, 0) (by decide)
      rw [add_assoc, ← pos_add] at this
      convert this using 3
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true, true_and]
      ring
  induction a using Int.induction_on with
  | zero => simpa using hb
  | succ i ih =>
    have := hstep _ ih (3, 0, 0) (by decide)
    rw [add_assoc, ← pos_add] at this
    convert this using 3
    simp [mul_add]
  | pred i ih =>
    have := hstep _ ih (-3, 0, 0) (by decide)
    rw [add_assoc, ← pos_add] at this
    convert this using 3
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    ring

/-- A nonempty packing with only cubic and hexagonal stars contains a complete planar layer. -/
theorem full_layer (hY : Y.Nonempty) (hs : Y.Pairwise fun a b => 1 ≤ dist a b)
    (hst : ∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starF ∨ starOf Y y = g '' starH) :
    ∃ y₁ ∈ Y, ∃ k : E3 ≃ₗᵢ[ℝ] E3, ∀ a b : ℤ,
      pos (3*a, 3*b, 0) ∈ (fun y => k (y - y₁)) '' Y := by
  have start : ∀ {y₁ : E3} (g : E3 ≃ₗᵢ[ℝ] E3) {S : Set E3}, starOf Y y₁ = g '' S →
      starOf (view g.symm y₁ Y) 0 = S := fun {y₁} g {S} h => by
    have := starOf_view (Y := Y) g.symm y₁ y₁
    rw [sub_self, map_zero, h, ← image_comp] at this
    rw [this]
    simp
  have zero : ∀ {y₁ : E3} (k : E3 ≃ₗᵢ[ℝ] E3), y₁ ∈ Y → (0 : E3) ∈ view k y₁ Y := fun k hy =>
    ⟨_, hy, by simp⟩
  by_cases hH : ∃ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starH
  · obtain ⟨y₁, hy₁, g, hg⟩ := hH
    refine ⟨y₁, hy₁, g.symm, fun a b => ?_⟩
    have := lattice_induction
      (p := fun y => y ∈ view g.symm y₁ Y ∧ starOf (view g.symm y₁ Y) y = starH)
      ⟨zero _ hy₁, start g hg⟩ (fun y hy h hh => hexagonal_step (view_separated hs _ _)
        (view_stars hst _ _) hy.1 hy.2 hh) a b
    rw [zero_add] at this
    exact this.1
  · have hF : ∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starF := fun y hy => by
      obtain ⟨g, h | h⟩ := hst y hy
      · exact ⟨g, h⟩
      · exact absurd ⟨y, hy, g, h⟩ hH
    obtain ⟨y₁, hy₁⟩ := hY
    obtain ⟨g, hg⟩ := hF y₁ hy₁
    refine ⟨y₁, hy₁, g.symm, fun a b => ?_⟩
    have hF' : ∀ y ∈ view g.symm y₁ Y, ∃ g' : E3 ≃ₗᵢ[ℝ] E3,
        starOf (view g.symm y₁ Y) y = g' '' starF := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g', hg'⟩ := hF y hy
      refine ⟨g'.trans g.symm, ?_⟩
      simp only [starOf_view, LinearIsometryEquiv.coe_trans, image_comp, hg']
    have := lattice_induction
      (p := fun y => y ∈ view g.symm y₁ Y ∧ pos '' (Hex : Set Z3) ⊆ starOf (view g.symm y₁ Y) y)
      ⟨zero _ hy₁, by
        rw [start g hg]
        exact image_mono (Finset.coe_subset.mpr (cap_sub_star 1 (-1)).2.2)⟩
      (fun y hy h hh => cubic_step hF' hy.1 hy.2 hh) a b
    rw [zero_add] at this
    exact this.1

end Fcc.Goel
