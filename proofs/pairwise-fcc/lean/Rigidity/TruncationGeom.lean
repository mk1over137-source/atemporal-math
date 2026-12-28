/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube
import Sobolev.PoincareBoxSobolev

/-!
# Lipschitz truncation: geometry of `Ω ∩ cube x r` for `Ω = ℝⁿ` or `Ω` a cube

For `Ω = cube c s` (or `Ω = univ`), `x ∈ Ω` and `0 < r ≤ 2s`, the set `Ω ∩ cube x r` is a box
with all sides in `[r, 2r]`: volume `≥ rⁿ`, and the `W^{1,p}` Poincaré inequality holds on it
with constant `(4nr)^p` (`Sobolev.poincare_box_mean_sobolev`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

lemma cube_eq_Box (x : E n) (r : ℝ) :
    cube x r = Sobolev.Box (WithLp.toLp 2 fun i => x i - r) (WithLp.toLp 2 fun i => x i + r) := by
  ext y
  simp only [cube, Sobolev.Box, mem_ofPred_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- The two admissible domains: `ℝⁿ` (any scale) and a cube `cube c s` (scales `r ≤ 2s`). -/
def Admissible (Ω : Set (E n)) (r0 : ℝ) : Prop :=
  Ω = univ ∨ ∃ c : E n, ∃ s : ℝ, 0 < s ∧ Ω = cube c s ∧ r0 ≤ 2 * s

/-- `Ω ∩ cube x r` is a box with all sides in `[r, 2r]`. -/
lemma exists_Box_inter_cube {Ω : Set (E n)} {r0 : ℝ} (hΩ : Admissible Ω r0) {x : E n}
    (hx : x ∈ Ω) {r : ℝ} (hr : r ∈ Ioc 0 r0) :
    ∃ a b : E n, Ω ∩ cube x r = Sobolev.Box a b ∧ ∀ i, r ≤ b i - a i ∧ b i - a i ≤ 2 * r := by
  rcases hΩ with rfl | ⟨c, s, hs, rfl, hrs⟩
  · refine ⟨_, _, by rw [univ_inter, cube_eq_Box], fun i => ?_⟩
    simp only
    constructor <;> linarith [hr.1]
  · refine ⟨_, _, by rw [cube_eq_Box, cube_eq_Box, Sobolev.Box_inter], fun i => ?_⟩
    have hxi := abs_lt.mp (hx i)
    have hr1 := hr.1
    have hr2 := hr.2
    simp only
    rcases le_total (c i + s) (x i + r) with h1 | h1 <;>
      rcases le_total (c i - s) (x i - r) with h2 | h2 <;>
      simp only [min_eq_left h1, min_eq_right h1, max_eq_left h2, max_eq_right h2] <;>
      constructor <;> linarith

lemma volume_inter_cube_ge {Ω : Set (E n)} {r0 : ℝ} (hΩ : Admissible Ω r0) {x : E n} (hx : x ∈ Ω)
    {r : ℝ} (hr : r ∈ Ioc 0 r0) : r ^ n ≤ volume.real (Ω ∩ cube x r) := by
  obtain ⟨a, b, hB, hab⟩ := exists_Box_inter_cube hΩ hx hr
  rw [hB, measureReal_def, Sobolev.volume_Box, ENNReal.toReal_prod]
  calc r ^ n = ∏ _i : Fin n, r := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => hr.1.le) fun i _ => ?_
      rw [ENNReal.toReal_ofReal (by linarith [(hab i).1, hr.1])]
      exact (hab i).1

theorem poincare_inter_cube [NeZero n] {p : ℝ} (hp : 1 ≤ p) {Ω : Set (E n)} {r0 : ℝ}
    (hΩ : Admissible Ω r0) {x : E n} (hx : x ∈ Ω) {r : ℝ} (hr : r ∈ Ioc 0 r0)
    {u : E n → ℝ} {G : E n → E n}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ cube x r)))
    (hG : ∀ i, MemLp (fun y => G y i) (ENNReal.ofReal p) (volume.restrict (Ω ∩ cube x r)))
    (hw : DeGiorgi.HasWeakGrad G u (Ω ∩ cube x r)) :
    ∫ y in Ω ∩ cube x r, |u y - ⨍ z in Ω ∩ cube x r, u z| ^ p ≤
      (4 * n) ^ p * r ^ p * ∫ y in Ω ∩ cube x r, ‖G y‖ ^ p := by
  obtain ⟨a, b, hB, hab⟩ := exists_Box_inter_cube hΩ hx hr
  rw [hB] at hu hG hw ⊢
  have hfin : IsFiniteMeasure (volume.restrict (Sobolev.Box a b)) :=
    Sobolev.isFiniteMeasure_restrict_Box a b
  have hp0 : 0 < p := by linarith
  have hr0 := hr.1
  have h := Sobolev.poincare_box_mean_sobolev (fun i => by linarith [(hab i).1]) hp hu hG hw
    (L := 2 * r) fun i => (hab i).2
  set m := ⨍ z in Sobolev.Box a b, u z
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hI1 : Integrable (fun y => |u y - m| ^ p) (volume.restrict (Sobolev.Box a b)) := by
    have := (hu.sub (memLp_const m)).integrable_norm_rpow hpne ENNReal.ofReal_ne_top
    simpa [hpt, Real.norm_eq_abs] using this
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict (Sobolev.Box a b)) :=
    MemLp.of_eval_piLp hG
  have hI2 : Integrable (fun y => ‖G y‖ ^ p) (volume.restrict (Sobolev.Box a b)) := by
    simpa [hpt] using hGL.integrable_norm_rpow hpne ENNReal.ofReal_ne_top
  have hR0 : 0 ≤ (4 * n : ℝ) ^ p * r ^ p * ∫ y in Sobolev.Box a b, ‖G y‖ ^ p := by
    have : 0 ≤ ∫ y in Sobolev.Box a b, ‖G y‖ ^ p :=
      integral_nonneg fun y => by positivity
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hR0]
  rw [ofReal_integral_eq_lintegral_ofReal hI1 (ae_of_all _ fun y => by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hI2 (ae_of_all _ fun y => by positivity)]
  have e1 : ∀ y, ENNReal.ofReal (|u y - m| ^ p) = ‖u y - m‖ₑ ^ p := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.norm_eq_abs,
      ofReal_norm]
  have e2 : ∀ y, ENNReal.ofReal (‖G y‖ ^ p) = ‖G y‖ₑ ^ p := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  simp_rw [e1, e2]
  refine h.trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) hr0.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (n * (2 * r)) = ENNReal.ofReal (4 * n * r) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [h2]

end Rigidity.Truncation
