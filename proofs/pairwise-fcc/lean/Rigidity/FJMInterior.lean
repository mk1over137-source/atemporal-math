/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.TruncationSO
import Rigidity.PiolaSplit
import Rigidity.HarmonicRigidityScaled

/-!
# Interior rigidity estimate (Lemma 3.7 of the notes, `propFJMinterior`, `p = 2`)

For `u ∈ W^{1,2}(Q; ℝⁿ)`, `Q = cube x₀ (2r)`, `q = cube x₀ (r/2)`, there is a matrix `A` with
`∫_q |Du - A|² ≤ c ∫_Q dist²(Du, SO(n))`, `c = c(n)` (Frobenius norm).

Proof (as in the notes, with the steps in the opposite order):
1. Lipschitz truncation `v` of `u` (`TruncationSO.exists_lipschitz_truncation_SO_distSO`):
   `∫_Q |Du - Dv|² + ∫_Q dist²(Dv, SO(n)) ≲ ∫_Q dist²(Du, SO(n))`, `Lip v ≤ L(n)`.
2. Harmonic split of `v` via the Piola identity (`PiolaSplit.lipschitz_harmonic_split`):
   `w` harmonic on `Q` with `∫_Q |Dv - Dw|² ≤ ∫_Q |Dv - cof Dv|² ≲ ∫_Q dist²(Dv, SO(n))`
   (`CofDist.exists_fnorm_sub_cofL_le` with `M = √n L`, since `|Dv| ≤ √n ‖Dv‖ ≤ √n L`).
3. `∫_Q dist²(Dw, SO(n)) ≤ 2 ∫_Q dist²(Dv, SO(n)) + 2 ∫_Q |Dv - Dw|²`
   (`TruncationSO.distSO_sq_le_of_sub`), and the scaled harmonic rigidity lemma
   (`Harmonic.harmonic_rigidity_cube`, `p = 2`) gives `A` with
   `∫_q |Dw - A|² ≤ c ∫_Q dist²(Dw, SO(n))`.
4. `|Du - A|² ≤ 3 (|Du - Dv|² + |Dv - Dw|² + |Dw - A|²)`, integrated over `q ⊆ Q`.

No scaling to `r = 1` is needed (all ingredients are already stated on arbitrary cubes).

## Main results

* `fjm_interior_integrable`: the estimate together with integrability of `|Du - A|²` on `q`;
* `fjm_interior`: the estimate (Bochner integrals);
* `fjm_interior_lintegral`: the same with lower Lebesgue integrals, in the shape
  `∫⁻_{cube x r} |Du - A|² ≤ c ∫⁻_{cube x (4r)} dist²(Du, SO(n))` for `u ∈ W^{1,2}(Ω)` and
  `cube x (4r) ⊆ Ω` (the shape used by the localization Lemma 3.2 with `λ = 4`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.FJMInterior

open CofDist TruncationSO

variable {n : ℕ}

lemma isBounded_cube (x₀ : E n) (s : ℝ) : Bornology.IsBounded (cube x₀ s) :=
  (isCompact_ccube x₀ s).isBounded.subset (cube_subset_ccube x₀ s)

/-- `|X + Y + Z|² ≤ 3 (|X|² + |Y|² + |Z|²)` (Frobenius norm). -/
lemma fnorm_add_add_sq_le (X Y Z : E n →L[ℝ] E n) :
    fnorm (X + Y + Z) ^ 2 ≤ 3 * (fnorm X ^ 2 + fnorm Y ^ 2 + fnorm Z ^ 2) := by
  have h1 := fnorm_add_le (X + Y) Z
  have h2 := fnorm_add_le X Y
  have h0 := fnorm_nonneg (X + Y + Z)
  have hX := fnorm_nonneg X
  have hY := fnorm_nonneg Y
  have hZ := fnorm_nonneg Z
  have : fnorm (X + Y + Z) ≤ fnorm X + fnorm Y + fnorm Z := by linarith
  have h3 : fnorm (X + Y + Z) ^ 2 ≤ (fnorm X + fnorm Y + fnorm Z) ^ 2 :=
    pow_le_pow_left₀ h0 this 2
  nlinarith [sq_nonneg (fnorm X - fnorm Y), sq_nonneg (fnorm Y - fnorm Z),
    sq_nonneg (fnorm X - fnorm Z)]

/-- **Lemma 3.7, `p = 2`**, with integrability of `|Du - A|²` on the small cube. -/
theorem fjm_interior_integrable [NeZero n] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E n) (r : ℝ), 0 < r → ∀ (u : E n → E n)
      (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ (2 * r))) →
      ∃ A : E n →L[ℝ] E n,
        IntegrableOn (fun x => fnorm (jacL G x - A) ^ 2) (cube x₀ (r / 2)) ∧
        ∫ x in cube x₀ (r / 2), fnorm (jacL G x - A) ^ 2 ≤
          c * ∫ x in cube x₀ (2 * r), distSO (jacL G x) ^ 2 := by
  obtain ⟨L, C1, hL, hC1, hT⟩ := exists_lipschitz_truncation_SO_distSO (n := n)
  obtain ⟨c2, hc2, hcof⟩ := exists_fnorm_sub_cofL_le (n := n) (√n * L)
  obtain ⟨c3, hc3, hH⟩ := Harmonic.harmonic_rigidity_cube n (p := 2) (by norm_num)
  refine ⟨3 * (C1 + c2 ^ 2 * C1 + c3 ^ 2 * (2 * C1 + 2 * (c2 ^ 2 * C1))), by positivity, ?_⟩
  intro x₀ r hr u G hu hG hw
  -- step 1: truncation
  obtain ⟨v, hvL, -, hi1, hI1, hdv, hDv⟩ := hT x₀ (2 * r) (by positivity) u G hu hG hw
  -- step 2: harmonic split of `v`
  obtain ⟨w, -, -, hharm, -, hw2, hi2, hI2⟩ :=
    PiolaSplit.lipschitz_harmonic_split (isOpen_cube x₀ (2 * r)) (isBounded_cube x₀ (2 * r)) hvL
  -- step 3: harmonic rigidity for `w`
  have hw2' : IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ (2 : ℝ)) (cube x₀ (2 * r)) := by
    simpa only [Real.rpow_two] using hw2
  obtain ⟨hdw, A, hA⟩ := hH x₀ r hr w hharm hw2'
  simp only [Real.rpow_two] at hdw hA
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hA
  set Q := cube x₀ (2 * r) with hQ
  set q := cube x₀ (r / 2) with hq
  have hqQ : q ⊆ Q := cube_mono x₀ (by linarith)
  set D := ∫ x in Q, distSO (jacL G x) ^ 2 with hD
  have hD0 : 0 ≤ D := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  have hM : ∀ x, fnorm (fderiv ℝ v x) ≤ √n * L := by
    intro x
    have h1 := norm_fderiv_le_of_lipschitz ℝ hvL (x₀ := x)
    rw [Real.coe_toNNReal L hL] at h1
    exact (fnorm_le_sqrt_mul_opNorm _).trans (by gcongr)
  have hcofsq : ∀ x, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) ^ 2 ≤
      c2 ^ 2 * distSO (fderiv ℝ v x) ^ 2 := by
    intro x
    rw [← mul_pow]
    exact pow_le_pow_left₀ (fnorm_nonneg _) (hcof _ (hM x)) 2
  have hI2' : ∫ x in Q, fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 ≤ c2 ^ 2 * C1 * D := by
    refine hI2.trans ?_
    calc ∫ x in Q, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) ^ 2
        ≤ ∫ x in Q, c2 ^ 2 * distSO (fderiv ℝ v x) ^ 2 :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hdv.const_mul _)
            (ae_of_all _ hcofsq)
      _ = c2 ^ 2 * ∫ x in Q, distSO (fderiv ℝ v x) ^ 2 := integral_const_mul _ _
      _ ≤ c2 ^ 2 * (C1 * D) := by gcongr
      _ = c2 ^ 2 * C1 * D := by ring
  set a := ∫ x in q, fnorm (fderiv ℝ w x - A) ^ 2 with ha
  set b := ∫ x in Q, distSO (fderiv ℝ w x) ^ 2 with hb
  have ha0 : 0 ≤ a := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  have hb0 : 0 ≤ b := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  have hab : a ≤ c3 ^ 2 * b := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg a) hA 2
    rwa [Real.sq_sqrt ha0, mul_pow, Real.sq_sqrt hb0] at h
  have hb' : b ≤ 2 * C1 * D + 2 * (c2 ^ 2 * C1 * D) := by
    calc b ≤ ∫ x in Q, (2 * distSO (fderiv ℝ v x) ^ 2 +
          2 * fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
            ((hdv.const_mul 2).add (hi2.const_mul 2))
            (ae_of_all _ fun x => distSO_sq_le_of_sub _ _)
      _ = 2 * (∫ x in Q, distSO (fderiv ℝ v x) ^ 2) +
          2 * ∫ x in Q, fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 := by
          rw [integral_add (hdv.const_mul 2) (hi2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (C1 * D) + 2 * (c2 ^ 2 * C1 * D) := by gcongr
      _ = 2 * C1 * D + 2 * (c2 ^ 2 * C1 * D) := by ring
  -- integrability of `|Dw - A|²` on `q`
  have hi3 : IntegrableOn (fun x => fnorm (fderiv ℝ w x - A) ^ 2) q := by
    have hfin : volume q ≠ ⊤ := (volume_cube_lt_top x₀ (r / 2)).ne
    refine Integrable.mono' (((hw2.mono_set hqQ).const_mul 2).add
      (integrableOn_const (C := 2 * fnorm A ^ 2) hfin))
      ((continuous_fnorm.measurable.comp
        ((measurable_fderiv ℝ w).sub_const A)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change fnorm (fderiv ℝ w x - A) ^ 2 ≤ 2 * fnorm (fderiv ℝ w x) ^ 2 + 2 * fnorm A ^ 2
    have h1 := fnorm_sub_le (fderiv ℝ w x) A
    have h0 := fnorm_nonneg (fderiv ℝ w x - A)
    have h3 : fnorm (fderiv ℝ w x - A) ^ 2 ≤ (fnorm (fderiv ℝ w x) + fnorm A) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    nlinarith [sq_nonneg (fnorm (fderiv ℝ w x) - fnorm A)]
  -- step 4: assembly on `q`
  have hi1q := hi1.mono_set hqQ
  have hi2q := hi2.mono_set hqQ
  have h12 : IntegrableOn (fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2 +
      fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) q := hi1q.add hi2q
  have hsum : IntegrableOn (fun x => 3 * (fnorm (jacL G x - fderiv ℝ v x) ^ 2 +
      fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 + fnorm (fderiv ℝ w x - A) ^ 2)) q :=
    (h12.add hi3).const_mul 3
  have hpt : ∀ x, fnorm (jacL G x - A) ^ 2 ≤ 3 * (fnorm (jacL G x - fderiv ℝ v x) ^ 2 +
      fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 + fnorm (fderiv ℝ w x - A) ^ 2) := by
    intro x
    have e : jacL G x - A = (jacL G x - fderiv ℝ v x) + (fderiv ℝ v x - fderiv ℝ w x) +
        (fderiv ℝ w x - A) := by abel
    rw [e]
    exact fnorm_add_add_sq_le _ _ _
  have hmeas : AEStronglyMeasurable (fun x => fnorm (jacL G x - A) ^ 2) (volume.restrict q) :=
    (continuous_fnorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_jacL fun i j => ((hG i j).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hqQ le_rfl))).sub aestronglyMeasurable_const)).pow 2
  refine ⟨A, hsum.mono' hmeas (ae_of_all _ fun x => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have hmono : ∀ {f : E n → ℝ}, IntegrableOn f Q → (∀ x, 0 ≤ f x) →
      ∫ x in q, f x ≤ ∫ x in Q, f x := fun hf h0 =>
    setIntegral_mono_set hf (ae_of_all _ h0) (Filter.Eventually.of_forall hqQ)
  calc ∫ x in q, fnorm (jacL G x - A) ^ 2
      ≤ ∫ x in q, 3 * (fnorm (jacL G x - fderiv ℝ v x) ^ 2 +
          fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 + fnorm (fderiv ℝ w x - A) ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hsum (ae_of_all _ hpt)
    _ = 3 * ((∫ x in q, fnorm (jacL G x - fderiv ℝ v x) ^ 2) +
          (∫ x in q, fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) + a) := by
        rw [integral_const_mul, integral_add h12 hi3, integral_add hi1q hi2q]
    _ ≤ 3 * ((∫ x in Q, fnorm (jacL G x - fderiv ℝ v x) ^ 2) +
          (∫ x in Q, fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) + a) := by
        have h1' := hmono hi1 fun x => by positivity
        have h2' := hmono hi2 fun x => by positivity
        linarith
    _ ≤ 3 * (C1 * D + c2 ^ 2 * C1 * D + c3 ^ 2 * (2 * C1 * D + 2 * (c2 ^ 2 * C1 * D))) := by
        gcongr
        exact hab.trans (by gcongr)
    _ = 3 * (C1 + c2 ^ 2 * C1 + c3 ^ 2 * (2 * C1 + 2 * (c2 ^ 2 * C1))) * D := by ring

/-- **Lemma 3.7 of the notes (`propFJMinterior`), `p = 2`**: for `u ∈ W^{1,2}(Q; ℝⁿ)`,
`Q = cube x₀ (2r)`, there is a matrix `A` with
`∫_{cube x₀ (r/2)} |Du - A|² ≤ c ∫_Q dist²(Du, SO(n))`, `c` depending only on `n`. -/
theorem fjm_interior [NeZero n] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E n) (r : ℝ), 0 < r → ∀ (u : E n → E n)
      (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ (2 * r))) →
      ∃ A : E n →L[ℝ] E n,
        ∫ x in cube x₀ (r / 2), fnorm (jacL G x - A) ^ 2 ≤
          c * ∫ x in cube x₀ (2 * r), distSO (jacL G x) ^ 2 := by
  obtain ⟨c, hc, h⟩ := fjm_interior_integrable (n := n)
  refine ⟨c, hc, fun x₀ r hr u G hu hG hw => ?_⟩
  obtain ⟨A, -, hA⟩ := h x₀ r hr u G hu hG hw
  exact ⟨A, hA⟩

/-- **Lemma 3.7, `p = 2`, lintegral form on `Ω`**: for `u ∈ W^{1,2}(Ω; ℝⁿ)` (components and
weak partials in `L²(Ω)`) and every cube with `cube x (4r) ⊆ Ω` there is `A` with
`∫⁻_{cube x r} |Du - A|² ≤ c ∫⁻_{cube x (4r)} dist²(Du, SO(n))`.  This is `fjm_interior` with
radius `2r` (no openness of `Ω` is needed: the hypotheses are restricted to the open cube). -/
theorem fjm_interior_lintegral [NeZero n] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Set (E n)} (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
      ∀ (x : E n) (r : ℝ), 0 < r → cube x (4 * r) ⊆ Ω →
      ∃ A : E n →L[ℝ] E n,
        ∫⁻ y in cube x r, ENNReal.ofReal (fnorm (jacL G y - A) ^ 2) ≤
          ENNReal.ofReal c * ∫⁻ y in cube x (4 * r), ENNReal.ofReal (distSO (jacL G y)) ^ 2 := by
  obtain ⟨c, hc, h⟩ := fjm_interior_integrable (n := n)
  refine ⟨c, hc, fun {Ω} u G hu hG hw x r hr hsub => ?_⟩
  have e1 : 2 * (2 * r) = 4 * r := by ring
  have e2 : 2 * r / 2 = r := by ring
  have hsub' : cube x (2 * (2 * r)) ⊆ Ω := by rwa [e1]
  have hres : volume.restrict (cube x (2 * (2 * r))) ≤ volume.restrict Ω :=
    Measure.restrict_mono hsub' le_rfl
  have hG' : ∀ i j, MemLp (G i j) 2 (volume.restrict (cube x (2 * (2 * r)))) :=
    fun i j => (hG i j).mono_measure hres
  obtain ⟨A, hint, hA⟩ := h x (2 * r) (by positivity) u G
    (fun j => (hu j).mono_measure hres) hG'
    (fun i j => (hw i j).restrict (isOpen_cube _ _) hsub')
  have hdint := integrableOn_distSO_jacL_sq hG'
  rw [e1] at hA hdint
  rw [e2] at hA hint
  refine ⟨A, ?_⟩
  have hR : ∫⁻ y in cube x (4 * r), ENNReal.ofReal (distSO (jacL G y)) ^ 2 =
      ENNReal.ofReal (∫ y in cube x (4 * r), distSO (jacL G y) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdint (ae_of_all _ fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (distSO_nonneg _)]
  rw [hR, ← ENNReal.ofReal_mul hc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)]
  exact ENNReal.ofReal_le_ofReal hA

end Rigidity.FJMInterior
