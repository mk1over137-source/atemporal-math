-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.TruncationBad
import Rigidity.TruncationLip
import Rigidity.TruncationGeom
import Sobolev.LipschitzWeak
import Sobolev.ZeroSetP

/-!
# Lipschitz truncation: auxiliary lemmas

* linearity of weak partial derivatives (difference of two locally integrable functions);
* `exists_lipschitz_off_badSet`: for `Ω = ℝⁿ` or a cube, `u` is `K t^{1/p}`-Lipschitz on
  `Ω \ (badSet Ω |Du|^p R t ∪ N)` for a suitable scale `R` and a null set `N` (all pairs of
  points, no restriction on their distance).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

/-- `(a + b)^p ≤ 2^p (a^p + b^p)`. -/
lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  refine (Real.rpow_le_rpow (by positivity) h1 hp).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := Real.rpow_nonneg ha p
  have h3 := Real.rpow_nonneg hb p
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- A locally integrable function on an open set times a continuous function vanishing outside a
compact subset is integrable on the set. -/
lemma integrableOn_mul_of_locallyIntegrableOn {Ω : Set (E n)} (hΩ : IsOpen Ω) {f ψ : E n → ℝ}
    (hf : LocallyIntegrableOn f Ω) {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ : Continuous ψ) (hψK : ∀ x ∉ K, ψ x = 0) :
    IntegrableOn (fun x => f x * ψ x) Ω := by
  have h1 : IntegrableOn f K := hf.integrableOn_compact_subset hKΩ hK
  have h2 : IntegrableOn (fun x => f x * ψ x) K := h1.mul_continuousOn hψ.continuousOn hK
  exact h2.of_forall_sdiff_eq_zero hΩ.measurableSet fun x hx => by simp [hψK x hx.2]

/-- Weak partial derivatives are compatible with differences. -/
lemma hasWeakPartialDeriv_sub {Ω : Set (E n)} (hΩ : IsOpen Ω) {i : Fin n}
    {f₁ f₂ g₁ g₂ : E n → ℝ} (hf₁ : LocallyIntegrableOn f₁ Ω) (hf₂ : LocallyIntegrableOn f₂ Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω) (hg₂ : LocallyIntegrableOn g₂ Ω)
    (h₁ : DeGiorgi.HasWeakPartialDeriv i g₁ f₁ Ω) (h₂ : DeGiorgi.HasWeakPartialDeriv i g₂ f₂ Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => g₁ x - g₂ x) (fun x => f₁ x - f₂ x) Ω := by
  intro φ hφ hφc hφΩ
  have hK : IsCompact (tsupport φ) := hφc
  have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ0 : ∀ x ∉ tsupport φ, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp
  have i1 := integrableOn_mul_of_locallyIntegrableOn hΩ hf₁ hK hφΩ hdφ hdφ0
  have i2 := integrableOn_mul_of_locallyIntegrableOn hΩ hf₂ hK hφΩ hdφ hdφ0
  have i3 := integrableOn_mul_of_locallyIntegrableOn hΩ hg₁ hK hφΩ hφ.continuous hφ0
  have i4 := integrableOn_mul_of_locallyIntegrableOn hΩ hg₂ hK hφΩ hφ.continuous hφ0
  simp_rw [sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i4, h₁ φ hφ hφc hφΩ, h₂ φ hφ hφc hφΩ]
  ring

/-- **Lipschitz bound off the bad set**, all pairs of points, for `Ω = ℝⁿ` or a cube. -/
theorem exists_lipschitz_off_badSet [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Ω : Set (E n), (Ω = univ ∨ ∃ c : E n, ∃ s : ℝ, 0 < s ∧ Ω = cube c s) →
      ∀ (u : E n → ℝ) (G : E n → E n),
      MemLp u (ENNReal.ofReal p) (volume.restrict Ω) →
      (∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict Ω)) →
      DeGiorgi.HasWeakGrad G u Ω → ∀ t : ℝ, 0 < t →
      ∃ R : ℝ, 0 < R ∧ Admissible Ω R ∧ ∃ N : Set (E n), volume N = 0 ∧
        ∀ x ∈ Ω \ (badSet Ω (fun y => ‖G y‖ ^ p) R t ∪ N),
        ∀ y ∈ Ω \ (badSet Ω (fun y => ‖G y‖ ^ p) R t ∪ N),
          |u x - u y| ≤ K * t ^ (1 / p) * dist x y := by
  obtain ⟨K, hK0, hK⟩ :=
    lipschitz_off_badSet (n := n) hp (CP := (4 * n) ^ p) (by positivity)
  refine ⟨K, hK0, ?_⟩
  intro Ω hΩ u G hu hG hw t ht
  have hp0 : 0 < p := by linarith
  set g : E n → ℝ := fun y => ‖G y‖ ^ p with hg
  have hΩo : IsOpen Ω := by
    rcases hΩ with rfl | ⟨c, s, -, rfl⟩
    exacts [isOpen_univ, isOpen_cube c s]
  have hΩc : Convex ℝ Ω := by
    rcases hΩ with rfl | ⟨c, s, -, rfl⟩
    exacts [convex_univ, convex_cube c s]
  have hgi : IntegrableOn g Ω := by
    have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict Ω) := MemLp.of_eval_piLp hG
    have := hGL.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this
  have happ : ∀ r0, 0 < r0 → Admissible Ω r0 → ∃ N : Set (E n), volume N = 0 ∧
      ∀ x ∈ Ω \ (badSet Ω g r0 t ∪ N), ∀ y ∈ Ω \ (badSet Ω g r0 t ∪ N),
        (∀ i, |x i - y i| ≤ r0) → |u x - u y| ≤ K * t ^ (1 / p) * dist x y := by
    intro r0 hr0 hadm
    refine hK Ω hΩo hΩc r0 hr0 (fun x hx r hr => volume_inter_cube_ge hadm hx hr) u g
      (fun x _ r _ => hu.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (fun x _ r _ => hgi.mono_set inter_subset_left) (fun x hx r hr => ?_) t ht
    exact poincare_inter_cube hp hadm hx hr
      (hu.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (fun i => (hG i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (fun i => (hw i).restrict (hΩo.inter (isOpen_cube x r)) inter_subset_left)
  rcases hΩ with rfl | ⟨c, s, hs, rfl⟩
  · -- whole space: large scales are never bad
    set M : ℝ := max 1 ((∫ y, g y) / t) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    refine ⟨M / 2, by positivity, Or.inl rfl, ?_⟩
    have hsub : ∀ r0, M / 2 ≤ r0 → badSet univ g r0 t ⊆ badSet univ g (M / 2) t := by
      rintro r0 - x ⟨hx, r, hr, hlt⟩
      refine ⟨hx, r, ⟨hr.1, ?_⟩, hlt⟩
      by_contra hrM
      push Not at hrM
      rw [univ_inter] at hlt
      have h1 : ∫ y in cube x r, g y ≤ ∫ y, g y :=
        setIntegral_le_integral (integrableOn_univ.1 hgi) (ae_of_all _ fun y => by positivity)
      have h2 : ∫ y, g y ≤ t * M := by
        have := le_max_right 1 ((∫ y, g y) / t)
        rw [← hM, div_le_iff₀ ht] at this
        linarith
      have h3 : M ≤ (2 * r) ^ n :=
        (le_self_pow₀ hM1 (NeZero.ne n)).trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
      rw [measureReal_cube x hr.1.le] at hlt
      nlinarith
    choose N hN0 hN using fun k : ℕ => happ ((k + 1) * (M / 2)) (by positivity) (Or.inl rfl)
    refine ⟨⋃ k, N k, measure_iUnion_null hN0, fun x hx y hy => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (dist x y / (M / 2))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : M / 2 ≤ (k + 1) * (M / 2) := by nlinarith
    have hmem : ∀ z ∈ univ \ (badSet univ g (M / 2) t ∪ ⋃ k, N k),
        z ∈ univ \ (badSet univ g ((k + 1) * (M / 2)) t ∪ N k) := by
      rintro z ⟨-, hz⟩
      refine ⟨mem_univ _, fun h => hz ?_⟩
      rcases h with h | h
      · exact Or.inl (hsub _ hle h)
      · exact Or.inr (mem_iUnion.2 ⟨k, h⟩)
    refine hN k x (hmem x hx) y (hmem y hy) fun i => ?_
    calc |x i - y i| ≤ ‖x - y‖ := abs_apply_sub_le x y i
      _ = dist x y := (dist_eq_norm x y).symm
      _ ≤ k * (M / 2) := (div_le_iff₀ (by positivity)).1 hk
      _ ≤ _ := by nlinarith
  · have hadm : Admissible (cube c s) (2 * s) := Or.inr ⟨c, s, hs, rfl, le_rfl⟩
    obtain ⟨N, hN0, hN⟩ := happ (2 * s) (by positivity) hadm
    refine ⟨2 * s, by positivity, hadm, N, hN0, fun x hx y hy => hN x hx y hy fun i => ?_⟩
    have h1 := hx.1 i
    have h2 := hy.1 i
    calc |x i - y i| = |(x i - c i) - (y i - c i)| := by ring_nf
      _ ≤ |x i - c i| + |y i - c i| := abs_sub _ _
      _ ≤ 2 * s := by linarith

end Rigidity.Truncation
