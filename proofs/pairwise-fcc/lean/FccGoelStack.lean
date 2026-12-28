-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from v3 (88417dd9481d309e49e7894b95a5f721a6781aad) on 27 December 2026.
-- Selected the layer proof, changed namespace and imports, and ported to Lean 4.37.1.
-- See third-party/goel/ for LICENSE, LICENSE-APACHE and NOTICE.
module

public import FccGoelLayer

@[expose] public section
noncomputable section
open Set Metric
namespace Fcc.Goel

variable {Y : Set E3} {σ : ℤ → ZMod 3}

/-! ### No further site fits between the layers -/

/-- Every point of space has a site of the layers at distance less than one. -/
theorem bar_near (σ : ℤ → ZMod 3) (z : E3) : ∃ y ∈ Bar σ, dist z y < 1 := by
  have h3 := sq_sqrt_three
  have h2 := sq_sqrt_two_thirds
  have p3 : (0 : ℝ) < √3 := by positivity
  have p2 := sqrt_two_thirds_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |z 2/√(2/3) - k| ≤ 1/2 := ⟨_, abs_sub_round _⟩
  set t : ℤ := ((σ k).val : ℤ)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |(z 1*(6/√3) - t)/3 - n| ≤ 1/2 := ⟨_, abs_sub_round _⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |(3*z 0 - ((3*n + t : ℤ) : ℝ)/2 - t)/3 - m| ≤ 1/2 :=
    ⟨_, abs_sub_round _⟩
  refine ⟨_, ⟨(3*m + t, 3*n + t, k), ⟨cast_val_add _ _, cast_val_add _ _⟩, rfl⟩, ?_⟩
  have d0 : z 0 - pos (3*m + t, 3*n + t, k) 0 =
      (3*z 0 - ((3*n + t : ℤ) : ℝ)/2 - t)/3 - m := by
    rw [pos_zero_apply]; push_cast; ring
  have d1 : z 1 - pos (3*m + t, 3*n + t, k) 1 = √3/2*((z 1*(6/√3) - t)/3 - n) := by
    rw [pos_one_apply]; push_cast; field_simp; ring
  have d2 : z 2 - pos (3*m + t, 3*n + t, k) 2 = √(2/3)*(z 2/√(2/3) - k) := by
    rw [pos_two_apply]; field_simp
  have s : ∀ a : ℝ, |a| ≤ 1/2 → a^2 ≤ 1/4 := fun a ha => by
    rw [abs_le] at ha; nlinarith
  have h4 : dist z (pos (3*m + t, 3*n + t, k))^2 < 1 := by
    rw [dist_eq_norm, norm_sq_three]
    simp only [PiLp.sub_apply]
    rw [d0, d1, d2, mul_pow, mul_pow, div_pow, pow_two √3, h3, pow_two √(2/3), h2]
    linarith [s _ hk, s _ hn, s _ hm]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])

/-- A packing that contains all sites of the layers has no other sites. -/
theorem eq_bar_of_subset {X : Set E3} (hX : X.Pairwise fun a b => 1 ≤ dist a b)
    (hs : Bar σ ⊆ X) : X = Bar σ := by
  refine Subset.antisymm (fun z hz => ?_) hs
  obtain ⟨y, hy, hd⟩ := bar_near σ z
  by_contra hcon
  exact absurd (hX hz (hs hy) fun h => hcon (h ▸ hy)) (not_le.mpr hd)

/-! ### From one layer to the next -/

/-- The set contains the complete planar layer number `i` with letter `t`. -/
def HasLayer (Y : Set E3) (i : ℤ) (t : ZMod 3) : Prop :=
  ∀ p q : ℤ, (p : ZMod 3) = t → (q : ZMod 3) = t → pos (p, q, i) ∈ Y

theorem hex_planar : ∀ h ∈ Hex, h.1 % 3 = 0 ∧ h.2.1 % 3 = 0 ∧ h.2.2 = 0 := by decide +kernel

/-- A basal step stays in the layer and keeps the residues. -/
theorem hex_shift {h : Z3} (hh : h ∈ Hex) {t : ZMod 3} {p q : ℤ} (i : ℤ) (hp : (p : ZMod 3) = t)
    (hq : (q : ZMod 3) = t) : ((p, q, i) : Z3) + h = (p + h.1, q + h.2.1, i) ∧
      ((p + h.1 : ℤ) : ZMod 3) = t ∧ ((q + h.2.1 : ℤ) : ZMod 3) = t := by
  obtain ⟨h1, h2, h3⟩ := hex_planar h hh
  have c : ∀ a : ℤ, a % 3 = 0 → (a : ZMod 3) = 0 := fun a ha =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr (by exact_mod_cast Int.dvd_of_emod_eq_zero ha)
  refine ⟨?_, by push_cast; rw [hp, c _ h1, add_zero], by push_cast; rw [hq, c _ h2, add_zero]⟩
  obtain ⟨a, b, k⟩ := h
  simp only at h3
  simp [h3]

theorem HasLayer.hex {i : ℤ} {t : ZMod 3} (hL : HasLayer Y i t) {p q : ℤ} (hp : (p : ZMod 3) = t)
    (hq : (q : ZMod 3) = t) : pos '' (Hex : Set Z3) ⊆ starOf Y (pos (p, q, i)) := by
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨e, h1, h2⟩ := hex_shift hh i hp hq
  refine mem_starOf (hex_norm h hh) ?_
  rw [← pos_add, e]
  exact hL _ _ h1 h2

/-- Caps of different orientation over neighbouring sites have points that are too close. -/
theorem caps_clash : ∀ s ∈ ({1, -1} : Finset ℤ), ∀ ε ∈ ({1, -1} : Finset ℤ),
    ∀ ε' ∈ ({1, -1} : Finset ℤ), ∀ h ∈ Hex, ε ≠ ε' →
      ∃ c ∈ Cap ε s, ∃ c' ∈ Cap ε' s, N (c - (h + c')) = 3 := by decide +kernel

theorem cap_mem_star (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hst : StarsFH Y) {y : E3}
    (hy : y ∈ Y) (hH : pos '' (Hex : Set Z3) ⊆ starOf Y y) {s : ℤ}
    (hs1 : s ∈ ({1, -1} : Finset ℤ)) :
    ∃ ε ∈ ({1, -1} : Finset ℤ), pos '' (Cap ε s : Set Z3) ⊆ starOf Y y := by
  obtain ⟨ε, hε, ε', hε', h⟩ := star_standard hs hst hy hH
  rw [h]
  obtain ⟨h1, h2, -⟩ := cap_sub_star ε ε'
  rw [Finset.mem_insert, Finset.mem_singleton] at hs1
  rcases hs1 with rfl | rfl
  · exact ⟨ε, hε, image_mono (Finset.coe_subset.mpr h1)⟩
  · exact ⟨ε', hε', image_mono (Finset.coe_subset.mpr h2)⟩

/-- A complete layer forces a complete layer above and below. -/
theorem HasLayer.step (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hst : StarsFH Y) {i : ℤ}
    {t : ZMod 3} (hL : HasLayer Y i t) {s : ℤ} (hs1 : s ∈ ({1, -1} : Finset ℤ)) :
    ∃ t', HasLayer Y (i + s) t' := by
  have hp₀ : ((t.val : ℤ) : ZMod 3) = t := by simp
  set p₀ : ℤ := (t.val : ℤ)
  have hy₀ : pos (p₀, p₀, i) ∈ Y := hL _ _ hp₀ hp₀
  obtain ⟨ε, hε, hcap⟩ := cap_mem_star hs hst hy₀ (hL.hex hp₀ hp₀) hs1
  have key := lattice_induction (p := fun y => (∃ p q : ℤ, (p : ZMod 3) = t ∧ (q : ZMod 3) = t ∧
      y = pos (p, q, i)) ∧ pos '' (Cap ε s : Set Z3) ⊆ starOf Y y)
    (y₀ := pos (p₀, p₀, i)) ⟨⟨p₀, p₀, hp₀, hp₀, rfl⟩, hcap⟩ (by
      rintro _ ⟨⟨p, q, hp, hq, rfl⟩, hc⟩ h hh
      obtain ⟨e, hp', hq'⟩ := hex_shift hh i hp hq
      refine ⟨⟨_, _, hp', hq', by rw [← pos_add, e]⟩, ?_⟩
      obtain ⟨ε', hε', hc'⟩ := cap_mem_star hs hst (hL _ _ hp' hq') (hL.hex hp' hq') hs1
      rw [← e] at hc'
      rw [← pos_add]
      by_cases he : ε = ε'
      · rwa [he]
      · exfalso
        obtain ⟨a, ha, b, hb, hN⟩ := caps_clash s hs1 ε hε ε' hε' h hh he
        have m1 := (hc ⟨a, ha, rfl⟩).1
        have m2 := (hc' ⟨b, hb, rfl⟩).1
        rw [← pos_add] at m1 m2
        have e2 : (p, q, i) + a - ((p, q, i) + h + b) = a - (h + b) := by abel
        have hd := dist_pos ((p, q, i) + a) ((p, q, i) + h + b)
        rw [e2, hN] at hd
        have hne : pos ((p, q, i) + a) ≠ pos ((p, q, i) + h + b) := fun h0 => by
          rw [h0, dist_self] at hd; norm_num at hd
        have : 1 ≤ dist (pos ((p, q, i) + a)) (pos ((p, q, i) + h + b)) := hs m1 m2 hne
        push_cast at hd
        nlinarith)
  refine ⟨t + ε, fun p q hp hq => ?_⟩
  have hd : ∀ a : ℤ, (a : ZMod 3) = t + ε → ∃ m : ℤ, a = 3*m + p₀ + ε := fun a ha => by
    obtain ⟨m, hm⟩ := exists_eq_val_add t (p := a - ε) (by push_cast; rw [ha]; ring)
    exact ⟨m, by linarith⟩
  obtain ⟨m, rfl⟩ := hd p hp
  obtain ⟨n, rfl⟩ := hd q hq
  have h1 := ((key m n).2 ⟨(ε, ε, s), by simp [Cap], rfl⟩).1
  rw [← pos_add, ← pos_add] at h1
  convert h1 using 2
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Neighbouring layers of a packing have different letters. -/
theorem layers_adj (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hL : ∀ i, HasLayer Y i (σ i)) :
    Adj σ := by
  intro i he
  have hp : (((σ i).val : ℤ) : ZMod 3) = σ i := by simp
  have m1 := hL i _ _ hp hp
  have m2 := hL (i + 1) _ _ (hp.trans he) (hp.trans he)
  set p : ℤ := ((σ i).val : ℤ)
  have hd := dist_pos (p, p, i) (p, p, i + 1)
  have hN : N ((p, p, i) - (p, p, i + 1)) = 6 := by simp [N]
  rw [hN] at hd
  have hne : pos (p, p, i) ≠ pos (p, p, i + 1) := fun h0 => by
    rw [h0, dist_self] at hd; norm_num at hd
  have : 1 ≤ dist (pos (p, p, i)) (pos (p, p, i + 1)) := hs m1 m2 hne
  push_cast at hd
  nlinarith

/-- A packing with only cubic and hexagonal stars and one complete layer is a packing of
layers. -/
theorem bar_of_layer (hs : Y.Pairwise fun a b => 1 ≤ dist a b) (hst : StarsFH Y)
    (h0 : HasLayer Y 0 0) : ∃ σ : ℤ → ZMod 3, Adj σ ∧ σ 0 = 0 ∧ Y = Bar σ := by
  have hall : ∀ i, ∃ t, HasLayer Y i t := fun i => by
    induction i using Int.induction_on with
    | zero => exact ⟨0, h0⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ht.step hs hst (by decide)
    | pred i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ht.step hs hst (s := -1) (by decide)
  choose τ hτ using hall
  have hL : ∀ i, HasLayer Y i (Function.update τ 0 0 i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simpa using h0
    · simpa [hi] using hτ i
  refine ⟨_, layers_adj hs hL, by simp, eq_bar_of_subset hs ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact hL P.2.2 _ _ hP.1 hP.2

/-- A packing with only cubic and hexagonal stars is, seen from any of its sites, a packing of
close-packed layers. -/
theorem barlow_of_stars {y₀ : E3} (hs : Y.Pairwise fun a b => 1 ≤ dist a b)
    (hst : ∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf Y y = g '' starF ∨ starOf Y y = g '' starH)
    (h0 : y₀ ∈ Y) :
    ∃ (σ : ℤ → ZMod 3) (g : E3 ≃ₗᵢ[ℝ] E3),
      Adj σ ∧ σ 0 = 0 ∧ (fun y => g (y - y₀)) '' Y = Bar σ := by
  obtain ⟨y₁, -, k, hk⟩ := full_layer ⟨y₀, h0⟩ hs hst
  have hL : HasLayer (view k y₁ Y) 0 0 := fun p q hp hq => by
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp hq
    exact_mod_cast hk a b
  obtain ⟨σ, hσ, -, hB⟩ := bar_of_layer (view_separated hs k y₁) (view_stars hst k y₁) hL
  have h1 : k (y₀ - y₁) ∈ Bar σ := hB ▸ ⟨y₀, h0, rfl⟩
  obtain ⟨P, hP, he⟩ := h1
  refine ⟨_, k, rebase_adj hσ P.2.2, by simp, ?_⟩
  rw [← rebase hP, ← hB, view, image_image]
  refine image_congr fun y _ => ?_
  rw [he, ← map_sub, sub_sub_sub_cancel_right]

end Fcc.Goel
