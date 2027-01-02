/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionKernel

@[expose] public section

/-!
# Bounds for the density with its singular part removed
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

open Morris

variable {m : ℕ} {a : ℂ} {I : Set Circle} {p : Circle} {c g B : ℝ}

theorem insertion_continuous (m : ℕ) (hg : 0 < g) :
    ContinuousAt (insertion m) g :=
  (normalizer_continuous m hg).div ((normalizer_continuous (m + 1) hg).mul continuousAt_const)
    (mul_pos (normalizer_pos _ hg) two_pi_pos).ne'

theorem sharp_uniform (m : ℕ) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ y : Fin m → Circle, Sharp.P m (γ k) y ≤ B := by
  have hd : Continuous (fun y : Fin m → Circle => chordProduct y) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (continuous_apply i).dist (continuous_apply j)
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have hp := normalizer_pos m one_half_pos
  have hc := (normalizer_continuous m one_half_pos).tendsto.comp hγ
  refine ⟨(1 + |B|) ^ 2 / (normalizer m (1 / 2) / 2 * (2 * π) ^ m), by positivity, ?_⟩
  filter_upwards [hc.eventually_const_lt (half_lt_self hp), interior hγ] with k hk hu y
  rw [sharp_formula hu.1]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (mul_le_mul_of_nonneg_right hk.le (by positivity))
  apply power_upper hu.1.le hu.2.le (chordProduct_nonneg _) (by simp)
  have h := hb y (mem_univ _)
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))

private theorem distance_bound (hr : Cap.radial a p) {z y : Circle}
    (h : den a z ≤ den a y) : dist z y ≤ 4 * den a y := by
  have hd := dist_triangle z p y
  rw [dist_comm p y] at hd
  linarith only [hr.den_lower z, hr.den_lower y, h, hd]

private theorem head_bound (ha : ‖a‖ < 1) (hr : Cap.radial a p) (hc : 0 ≤ c)
    (hg : 0 < g) (hu : g ≤ 1) (hI : ∀ z ∈ I, 3 / 4 ≤ dist z p)
    (hB : 0 < B) (hb : ∀ x, Sharp.P m g x ≤ B)
    (z : Fin (m + 1) → Circle) (hz : ∀ i, den a (z 0) ≤ den a (z i)) :
    smooth (m + 1) a I c g z ≤ insertion m g * B * (32 ^ 2 * (1 + c * 64)) *
      (32 ^ 2 * (1 + c * 64)) ^ m := by
  refine (smooth_le ha I hc g z).trans ?_
  have hp := insertion_pos m hg
  by_cases h : z ∈ allowed (m + 1) a I
  · rw [root_identity ha hg h]
    have hu₀ := den_pos ha (z 0)
    have he₀ := adjusted_bound ha hr hc hg.le hu (hI _ (h 0)) hu₀.le
      (show den a (z 0) ≤ 4 * den a (z 0) by linarith)
    have he := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => adjusted_nonneg ha hc (show 0 ≤ dist (z 0) (others 0 z j) from dist_nonneg) g (others 0 z j))
      (fun j _ => adjusted_bound ha hr hc hg.le hu (hI _ (h (Fin.succAbove 0 j)))
        dist_nonneg (distance_bound hr (hz (Fin.succAbove 0 j))))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) hp.le) he₀
      (adjusted_nonneg ha hc hu₀.le _ _) (by positivity)) he
      (Finset.prod_nonneg fun _ _ => adjusted_nonneg ha hc dist_nonneg _ _) (by positivity)
  rw [singular, Set.indicator_of_notMem h, mul_zero]
  positivity

private theorem uniform_bound (ha : ‖a‖ < 1) (hr : Cap.radial a p) (hc : 0 ≤ c)
    (hg : 0 < g) (hu : g ≤ 1) (hI : ∀ z ∈ I, 3 / 4 ≤ dist z p)
    (hB : 0 < B) (hb : ∀ x, Sharp.P m g x ≤ B) (z : Fin (m + 1) → Circle) :
    smooth (m + 1) a I c g z ≤ insertion m g * B * (32 ^ 2 * (1 + c * 64)) *
      (32 ^ 2 * (1 + c * 64)) ^ m := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => den a (z j))
    Finset.univ_nonempty
  rw [← smooth_perm _ _ _ _ _ (Equiv.swap 0 i)]
  apply head_bound ha hr hc hg hu hI hB hb
  intro j
  rw [Function.comp_apply, Equiv.swap_apply_left]
  exact hi _ (Finset.mem_univ _)

/-- The mark partition, combined with the vanishing pair factors, gives a
uniformly bounded density on the fixed product of circles. -/
theorem smooth_uniform (m : ℕ) {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    (hf : Frame x a I p) (hc : 0 ≤ c) (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ z, ‖smooth (m + 1) (a k) (I k) c (γ k) z‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := sharp_uniform m hγ
  have hp := insertion_pos m one_half_pos
  have hi := (insertion_continuous m one_half_pos).tendsto.comp hγ
  refine ⟨(insertion m (1 / 2) + 1) * B * (32 ^ 2 * (1 + c * 64)) *
    (32 ^ 2 * (1 + c * 64)) ^ m, by positivity, ?_⟩
  filter_upwards [hi.eventually_lt_const (lt_add_one _), hf.inside, hf.aligned,
    hf.away, hb, interior hγ] with k hk ha hr hI hh hg z
  rw [Real.norm_eq_abs, abs_of_nonneg (smooth_nonneg ha _ hc _ _)]
  refine (uniform_bound ha hr hc hg.1 hg.2.le hI hB hh z).trans ?_
  change insertion m (γ k) < _ at hk
  gcongr

end Thermal.Stability.Rate.Leading.Transition
