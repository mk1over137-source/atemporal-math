/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornWhitney
import Rigidity.KornHarmonic
import Rigidity.WeakClassical
import Rigidity.KornPoincare

/-!
# Korn's inequality (Theorem 2.1), `p = 2`

For a bounded, connected `(L,R)`-Lipschitz set `Ω ⊂ ℝⁿ` and `u ∈ W^{1,2}(Ω; ℝⁿ)` with weak partial
derivatives `Gᵢⱼ = ∂ᵢ uⱼ`:
`min_{A skew} ∫_Ω |Du - A|² ≤ C ∫_Ω |Eu|²`, `C = C(n, L, R)`.

Proof (notes): `u = w + z` (`KornHarmonic.korn_harmonic`), `‖Dz‖₂ ≲ ‖Eu‖₂`; for the harmonic `w`,
`∫ dist² |D²w|² ≲ ∫ |Ew|²` (`KornProof.lintegral_dist_sq_hessSq_le`), then the weighted Poincaré
inequality applied to `Dw` (`Sobolev.weighted_poincare_vector`), and the Remark for skew `A`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity.KornProof

open Rigidity.BabyKorn

variable {d : ℕ}

/-- Pointwise: `|E(g - h)|² ≤ 2 |Eg|² + 2 |h|²`. -/
lemma sym_sub_sq_le (g h : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ((g i j - h i j + (g j i - h j i)) / 2) ^ 2 ≤
      2 * ∑ i, ∑ j, ((g i j + g j i) / 2) ^ 2 + 2 * ∑ i, ∑ j, h i j ^ 2 := by
  have e : 2 * ∑ i, ∑ j, h i j ^ 2 = ∑ i, ∑ j, (h i j ^ 2 + h j i ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => h j i ^ 2)]
    ring
  rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  nlinarith [sq_nonneg (g i j + g j i + h i j + h j i), sq_nonneg (h i j - h j i)]

/-- Pointwise: `|a + b|² ≤ 2 |a|² + 2 |b|²` for matrices. -/
lemma sum_add_sq_le (a b : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, (a i j + b i j) ^ 2 ≤ 2 * ∑ i, ∑ j, a i j ^ 2 + 2 * ∑ i, ∑ j, b i j ^ 2 := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (a i j - b i j)]

/-- Pointwise: with `Â = (A - Aᵀ)/2`, `|g - Â|² ≤ 2 |g - A|² + 2 |(g + gᵀ)/2|²`. -/
lemma sum_sub_skew_sq_le (g A : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, (g i j - (A i j - A j i) / 2) ^ 2 ≤
      2 * ∑ i, ∑ j, (g i j - A i j) ^ 2 + 2 * ∑ i, ∑ j, ((g i j + g j i) / 2) ^ 2 := by
  have e : 2 * ∑ i, ∑ j, (g i j - A i j) ^ 2 =
      ∑ i, ∑ j, ((g i j - A i j) ^ 2 + (g j i - A j i) ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (g j i - A j i) ^ 2)]
    ring
  rw [e]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg ((g i j + g j i) / 2 - (g i j - A i j - (g j i - A j i)) / 2),
      sq_nonneg (g i j - A i j + (g j i - A j i))]

lemma compl_nonempty_of_isBounded [NeZero d] {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  rw [Set.nonempty_compl]
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ (E d) hb

/-- **Korn's inequality**, `p = 2`, with a general matrix (variant `(2.3)` of Remark 2.2 of the
notes). -/
theorem korn_matrix [NeZero d] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ,
          ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 ≤
            C * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  obtain ⟨C₁, hC₁, hW⟩ := lintegral_dist_sq_hessSq_le (d := d)
  obtain ⟨C₂, hC₂, hP⟩ := lintegral_grad_sub_le (d := d) L R
  set c : ℝ := 2 + 2 * (4 + (d : ℝ) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := (C₂ * C₁).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨2 * K * c + 2 * (4 + (d : ℝ) ^ 2), by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hG2
  have hΩo := hL.isOpen
  have hb := hL.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨w, z, Gz, -, hw, hharm, -, hGz2, -, hGw2, hGw, hGzle⟩ :=
    KornHarmonic.korn_harmonic hΩo hb hu hG hG2
  obtain ⟨A, hA⟩ := hP Ω hL hconn w hw
  refine ⟨A, ?_⟩
  set S : E d → ℝ := fun x => ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 with hS_def
  set Z : E d → ℝ := fun x => ∑ i, ∑ j, (Gz i j x) ^ 2 with hZ_def
  set Gw : Fin d → Fin d → E d → ℝ := fun i j x => G i j x - Gz i j x with hGw_def
  -- integrability
  have hSi : Integrable S (volume.restrict Ω) := by
    refine integrable_sum2 _ (fun i j => ?_)
    have := ((hG2 i j).const_mul (1 / 2 : ℝ)).add ((hG2 j i).const_mul (1 / 2 : ℝ))
    refine (this.ae_eq (Filter.Eventually.of_forall fun x => ?_)).integrable_sq
    simp only [Pi.add_apply]
    ring
  have hZi : Integrable Z (volume.restrict Ω) :=
    integrable_sum2 _ (fun i j => (hGz2 i j).integrable_sq)
  have hS0 : 0 ≤ ∫ x in Ω, S x :=
    integral_nonneg fun x => by simp only [hS_def]; positivity
  have hWi : Integrable (fun x => ∑ i, ∑ j, (Gw i j x - A i j) ^ 2) (volume.restrict Ω) :=
    integrable_sum2 _ (fun i j => ((hGw2 i j).sub (memLp_const (A i j))).integrable_sq)
  -- the weak gradient of `w` is the classical one
  have hae : ∀ᵐ x ∂volume.restrict Ω, ∀ i j, Gw i j x = pd i (fun y => w y j) x := by
    simp only [ae_all_iff]
    intro i j
    exact ae_eq_pd_of_hasWeakPartialDeriv hΩo ((hw j).of_le (by exact_mod_cast le_top))
      (hGw i j) (show IntegrableOn (fun x => G i j x - Gz i j x) Ω volume from
        (hGw2 i j).integrable one_le_two).locallyIntegrableOn
  -- the symmetric gradient of `w`
  have hsym : ∀ᵐ x ∂volume.restrict Ω, symSq w x ≤ 2 * S x + 2 * Z x := by
    filter_upwards [hae] with x hx
    have := sym_sub_sq_le (fun i j => G i j x) (fun i j => Gz i j x)
    simp only [symSq, ← hx, hGw_def]
    convert this using 4
  -- chain of lintegral estimates
  have hlin : ∫⁻ x in Ω, ENNReal.ofReal (∑ i, ∑ j, (Gw i j x - A i j) ^ 2) ≤
      C₂ * C₁ * ENNReal.ofReal (c * ∫ x in Ω, S x) := by
    calc ∫⁻ x in Ω, ENNReal.ofReal (∑ i, ∑ j, (Gw i j x - A i j) ^ 2)
        = ∫⁻ x in Ω, ENNReal.ofReal (∑ i, ∑ j, (pd i (fun y => w y j) x - A i j) ^ 2) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          simp only [hx]
      _ ≤ C₂ * ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ 2 * ENNReal.ofReal (hessSq w y) := hA
      _ ≤ C₂ * (C₁ * ∫⁻ y in Ω, ENNReal.ofReal (symSq w y)) := by
          gcongr
          exact hW Ω hΩo (compl_nonempty_of_isBounded hb) w hharm
      _ ≤ C₂ * (C₁ * ∫⁻ y in Ω, ENNReal.ofReal (2 * S y + 2 * Z y)) := by
          gcongr C₂ * (C₁ * ?_)
          exact lintegral_mono_ae (hsym.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
      _ = C₂ * C₁ * ENNReal.ofReal (∫ y in Ω, (2 * S y + 2 * Z y)) := by
          rw [ofReal_integral_eq_lintegral_ofReal (f := fun y => 2 * S y + 2 * Z y)
            ((hSi.const_mul 2).add (hZi.const_mul 2))
            (Filter.Eventually.of_forall fun x => by simp only [hS_def, hZ_def]; positivity),
            mul_assoc]
      _ ≤ C₂ * C₁ * ENNReal.ofReal (c * ∫ x in Ω, S x) := by
          gcongr
          rw [integral_add (hSi.const_mul 2) (hZi.const_mul 2), integral_const_mul,
            integral_const_mul, hc]
          have : ∫ x in Ω, Z x ≤ (4 + (d : ℝ) ^ 2) * ∫ x in Ω, S x := hGzle
          nlinarith
  have hGwle : ∫ x in Ω, ∑ i, ∑ j, (Gw i j x - A i j) ^ 2 ≤ K * c * ∫ x in Ω, S x := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => by positivity) hWi.aestronglyMeasurable]
    have hne : C₂ * C₁ * ENNReal.ofReal (c * ∫ x in Ω, S x) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₂ hC₁) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono hne hlin).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hK]
    ring
  -- conclusion
  calc ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2
      ≤ ∫ x in Ω, (2 * ∑ i, ∑ j, (Gw i j x - A i j) ^ 2 + 2 * Z x) := by
        refine integral_mono
          (integrable_sum2 _ fun i j => ((hG2 i j).sub (memLp_const (A i j))).integrable_sq)
          ((hWi.const_mul 2).add (hZi.const_mul 2)) fun x => ?_
        have := sum_add_sq_le (fun i j => Gw i j x - A i j) (fun i j => Gz i j x)
        simp only [hGw_def, hZ_def] at this ⊢
        convert this using 4
        ring
    _ = 2 * (∫ x in Ω, ∑ i, ∑ j, (Gw i j x - A i j) ^ 2) + 2 * ∫ x in Ω, Z x := by
        rw [integral_add (hWi.const_mul 2) (hZi.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (K * c * ∫ x in Ω, S x) + 2 * ((4 + (d : ℝ) ^ 2) * ∫ x in Ω, S x) := by
        have : ∫ x in Ω, Z x ≤ (4 + (d : ℝ) ^ 2) * ∫ x in Ω, S x := hGzle
        linarith
    _ = (2 * K * c + 2 * (4 + (d : ℝ) ^ 2)) * ∫ x in Ω, S x := by ring

/-- **Korn's inequality** (Theorem 2.1, `p = 2`), with a skew-symmetric matrix (`(2.1)` in the
notes). -/
theorem korn [NeZero d] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ, (∀ i j, A j i = -A i j) ∧
          ∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2 ≤
            C * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  obtain ⟨C₀, hC₀, hK⟩ := korn_matrix (d := d) L R
  refine ⟨2 * C₀ + 2, by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hG2
  obtain ⟨A, hA⟩ := hK Ω hL hconn u G hu hG hG2
  refine ⟨fun i j => (A i j - A j i) / 2, fun i j => by ring, ?_⟩
  have hb := hL.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hSi : Integrable (fun x => ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)
      (volume.restrict Ω) := by
    refine integrable_sum2 _ (fun i j => ?_)
    have := ((hG2 i j).const_mul (1 / 2 : ℝ)).add ((hG2 j i).const_mul (1 / 2 : ℝ))
    refine (this.ae_eq (Filter.Eventually.of_forall fun x => ?_)).integrable_sq
    simp only [Pi.add_apply]
    ring
  have hAi : Integrable (fun x => ∑ i, ∑ j, (G i j x - A i j) ^ 2) (volume.restrict Ω) :=
    integrable_sum2 _ fun i j => ((hG2 i j).sub (memLp_const (A i j))).integrable_sq
  calc ∫ x in Ω, ∑ i, ∑ j, (G i j x - (A i j - A j i) / 2) ^ 2
      ≤ ∫ x in Ω, (2 * ∑ i, ∑ j, (G i j x - A i j) ^ 2 +
          2 * ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) := by
        refine integral_mono (integrable_sum2 _ fun i j =>
          ((hG2 i j).sub (memLp_const _)).integrable_sq)
          ((hAi.const_mul 2).add (hSi.const_mul 2)) fun x => ?_
        exact sum_sub_skew_sq_le (fun i j => G i j x) A
    _ = 2 * (∫ x in Ω, ∑ i, ∑ j, (G i j x - A i j) ^ 2) +
          2 * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
        rw [integral_add (hAi.const_mul 2) (hSi.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ (2 * C₀ + 2) * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
        linarith

end Rigidity.KornProof
