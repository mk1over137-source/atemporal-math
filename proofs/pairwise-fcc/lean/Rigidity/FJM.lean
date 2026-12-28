/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.FJMInterior
import Rigidity.Localization

/-!
# Geometric rigidity (Theorem 3.1, Friesecke–James–Müller), `p = 2`, with a general matrix

For a bounded, connected `(L,R)`-Lipschitz set `Ω ⊂ ℝⁿ` and `u ∈ W^{1,2}(Ω; ℝⁿ)` with weak partial
derivatives `Gᵢⱼ = ∂ᵢ uⱼ` (Jacobian `jacL G`):
`min_A ∫_Ω |Du - A|² ≤ C ∫_Ω dist²(Du, SO(n))`, `C = C(n, L, R)`.

Proof (notes): the interior estimate on pairs of cubes `cube x r ⊂ cube x (4r) ⊆ Ω`
(`FJMInterior.fjm_interior_lintegral`, Lemma 3.7) and the localization lemma
(`Localization.localization`, Lemma 3.2) with `λ = 4`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Rigidity
namespace FJM

open TruncationSO

variable {n : ℕ}

/-- **Geometric rigidity**, `p = 2`, with lower Lebesgue integrals. -/
theorem fjm_lintegral [NeZero n] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ A : E n →L[ℝ] E n,
          ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL G x - A) ^ 2) ≤
            C * ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ 2 := by
  obtain ⟨c, -, hI⟩ := FJMInterior.fjm_interior_lintegral (n := n)
  obtain ⟨C, hC, hL⟩ := Localization.localization (n := n) L R (p := 2) one_le_two 4
    (by norm_num) (ENNReal.ofReal c) ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  have hm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  obtain ⟨A, hA⟩ := hL Ω hΩ hconn (jacL G) (fun x => ENNReal.ofReal (distSO (jacL G x))) hm
    (fun x r hr hsub => by
      obtain ⟨A, hA⟩ := hI u G hu hG hw x r hr hsub
      refine ⟨A, ?_⟩
      simp_rw [Real.rpow_two, ENNReal.rpow_two]
      exact hA)
  refine ⟨A, ?_⟩
  simp_rw [Real.rpow_two, ENNReal.rpow_two] at hA
  exact hA

/-- **Geometric rigidity (Theorem 3.1 of the notes, Friesecke–James–Müller), `p = 2`**, with a
general matrix as in its proof; see `FJMAffine.fjm_rotation` for the rotation. -/
theorem fjm [NeZero n] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ A : E n →L[ℝ] E n,
          ∫ x in Ω, fnorm (jacL G x - A) ^ 2 ≤ C * ∫ x in Ω, distSO (jacL G x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := fjm_lintegral (n := n) L R
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  obtain ⟨A, hA⟩ := h Ω hΩ hconn u G hu hG hw
  refine ⟨A, ?_⟩
  have hfin : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  have hm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  have hF2 := integrableOn_fnorm_jacL_sq hG
  -- integrability of both sides
  have hcont : Continuous fun F : E n →L[ℝ] E n => fnorm (F - A) ^ 2 :=
    (continuous_fnorm.comp (continuous_id.sub continuous_const)).pow 2
  have hint1 : IntegrableOn (fun x => fnorm (jacL G x - A) ^ 2) Ω := by
    refine Integrable.mono' ((hF2.const_mul 2).add (integrableOn_const (C := 2 * fnorm A ^ 2)
      hfin.ne)) (hcont.comp_aestronglyMeasurable hm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : fnorm (jacL G x - A) ^ 2 ≤ (fnorm (jacL G x) + fnorm A) ^ 2 :=
      pow_le_pow_left₀ (fnorm_nonneg _) (fnorm_sub_le (jacL G x) A) 2
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (fnorm (jacL G x) - fnorm A)]
  have hdcont : Continuous fun F : E n →L[ℝ] E n => distSO F ^ 2 :=
    continuous_distSO.pow 2
  have hint2 : IntegrableOn (fun x => distSO (jacL G x) ^ 2) Ω := by
    refine Integrable.mono' ((hF2.const_mul 2).add (integrableOn_const (C := 2 * (n : ℝ))
      hfin.ne)) (hdcont.comp_aestronglyMeasurable hm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact distSO_sq_le _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
      hint1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
      hint2.aestronglyMeasurable]
  have h2 : ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ 2 =
      ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x) ^ 2) := by
    congr 1; ext x; rw [ENNReal.ofReal_pow (distSO_nonneg _)]
  rw [h2] at hA
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hint2.lintegral_lt_top.ne) hA

end FJM
end Rigidity
