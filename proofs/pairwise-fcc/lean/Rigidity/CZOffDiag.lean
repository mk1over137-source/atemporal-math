-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZHarmonic

/-!
# Calderón–Zygmund, step 2b: the off-diagonal (Hörmander) estimate, dual form

Let `b ∈ L¹ ∩ L²(ℝⁿ;ℝⁿ)` vanish (a.e.) outside the cube `Q = Q(x₀,r)` and have mean zero, and let
`B ∈ L²` be such that for every `g ∈ L²` there is `G ∈ L²` with `‖G‖₂ ≤ ‖g‖₂`, `G` curl-free and
`div(G − g) = 0` in `ℝⁿ`, and `∫ B·g = ∫ b·G` (in the application `B = Pb`, `G = Pg` with `P` the
Helmholtz projection).  Then (`offDiag_estimate`)
`∫_{ℝⁿ ∖ Q(x₀,2r)} ∑ᵢ |Bᵢ| ≤ C(n) ∫ ∑ᵢ |bᵢ|`.

Proof: on the annuli `A_m = Q(x₀, 2^{m+2} r) ∖ Q(x₀, 2^{m+1} r)` test with
`g = 1_{A_m} (Bᵢ/|Bᵢ|)ᵢ`.  Since `g = 0` on `Q(x₀, ρ)`, `ρ = 2^{m+1} r`, the field `G` is a
harmonic gradient there (`CZHarmonic`), so `|DG| ≲ ρ^{-n-1} ∫_{Q(x₀,ρ)} |G| ≲ ρ^{-1}` on
`Q(x₀, ρ/2) ⊇ Q`; with the mean zero of `b`, `∫_{A_m} ∑|Bᵢ| = ∫ b·G ≲ (r/ρ) ‖b‖₁ = 2^{-m-1} ‖b‖₁`.
Sum over `m`.  The `L²` bound enters through `|Gᵢ| ≤ (Gᵢ² + 1)/2` (no Cauchy–Schwarz needed).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace Rigidity
namespace CZ

open Rigidity.Mollifier

variable {n : ℕ}

local notation "𝔼" => E n

lemma pd_eq_zero_of_notMem {φ : 𝔼 → ℝ} {U : Set 𝔼} (ht : tsupport φ ⊆ U) {x : 𝔼}
    (hx : x ∉ U) (i : Fin n) : pd φ i x = 0 := by
  have : x ∉ tsupport φ := fun h => hx (ht h)
  change fderiv ℝ φ x (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]; rfl

/-- A field that is curl-free in `ℝⁿ` is curl-free in every `U`. -/
lemma curlFree_univ_restrict {F : Fin n → 𝔼 → ℝ} (h : CurlFree univ F) (U : Set 𝔼) :
    CurlFree U F := by
  intro φ hφ hc ht i j
  have e : ∀ k l, ∫ x in U, F k x * pd φ l x = ∫ x, F k x * pd φ l x := fun k l =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [pd_eq_zero_of_notMem ht hx, mul_zero]
  have := h φ hφ hc (subset_univ _) i j
  simp only [Measure.restrict_univ] at this
  rw [e, e, this]

/-- If `div(G − g) = 0` in `ℝⁿ` and `g = 0` on `U`, then `div G = 0` in `U`. -/
lemma divFree_of_sub {G g : Fin n → 𝔼 → ℝ} (h : DivFree univ (fun i x => G i x - g i x))
    {U : Set 𝔼} (hg : ∀ i, ∀ x ∈ U, g i x = 0) : DivFree U G := by
  intro φ hφ hc ht
  have := h φ hφ hc (subset_univ _)
  simp only [Measure.restrict_univ] at this
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [pd_eq_zero_of_notMem ht hx], ← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp [hg _ x hx]
  · simp [pd_eq_zero_of_notMem ht hx]

lemma volume_cube_ne_top (x₀ : 𝔼) (r : ℝ) : volume (cube x₀ r) ≠ ⊤ := by
  rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- **Local gradient bound.** If `G ∈ L²` is curl-free in `ℝⁿ`, divergence-free in `Q(x₀,ρ)` and
`∫ |G|² ≤ M`, then `G` has a smooth harmonic representative `H` on `Q(x₀,ρ)` with
`‖DHᵢ‖ ≤ C ρ^{-n-1} (M + (2ρ)ⁿ)/2` on `Q(x₀,ρ/2)`. -/
theorem local_grad_bound [NeZero n] {x₀ : 𝔼} {ρ : ℝ} (hρ : 0 < ρ) {G : Fin n → 𝔼 → ℝ}
    (hG : ∀ i, MemLp (G i) 2) (hc : CurlFree univ G) (hd : DivFree (cube x₀ ρ) G) {M : ℝ}
    (hM : ∫ x, ∑ j, G j x ^ 2 ≤ M) :
    ∃ H : Fin n → 𝔼 → ℝ, (∀ i, H i =ᵐ[volume.restrict (cube x₀ ρ)] G i) ∧
      (∀ i, ContDiffOn ℝ ∞ (H i) (cube x₀ ρ)) ∧
      ∀ i, ∀ y ∈ cube x₀ (ρ / 2),
        ‖fderiv ℝ (H i) y‖ ≤ gradConst n * (ρ⁻¹) ^ (n + 1) * ((M + (2 * ρ) ^ n) / 2) := by
  have : IsFiniteMeasure (volume.restrict (cube x₀ ρ)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top x₀ ρ)
  have hint : ∀ i, IntegrableOn (G i) (cube x₀ ρ) := fun i =>
    ((hG i).restrict (cube x₀ ρ)).integrable (by norm_num)
  obtain ⟨H, hHG, hHs, -, hgrad⟩ :=
    harmonic_rep_of_curlFree_divFree hρ hint (curlFree_univ_restrict hc _) hd
  refine ⟨H, hHG, hHs, fun i y hy => (hgrad i y hy).trans ?_⟩
  have hK : 0 ≤ gradConst n * (ρ⁻¹) ^ (n + 1) := by
    have := gradConst_nonneg n; positivity
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hsq : Integrable (fun x => G i x ^ 2) := (hG i).integrable_sq
  have hsum : Integrable (fun x => ∑ j, G j x ^ 2) :=
    integrable_finsetSum _ fun j _ => (hG j).integrable_sq
  have h1 : ∫ x in cube x₀ ρ, |G i x| ≤ ∫ x in cube x₀ ρ, (G i x ^ 2 + 1) / 2 := by
    refine setIntegral_mono_on (hint i).abs
      ((hsq.integrableOn.add (integrableOn_const (volume_cube_ne_top x₀ ρ))).div_const 2)
      (measurableSet_cube x₀ ρ) fun x _ => ?_
    nlinarith [sq_nonneg (|G i x| - 1), sq_abs (G i x)]
  have h2 : ∫ x in cube x₀ ρ, (G i x ^ 2 + 1) / 2 =
      ((∫ x in cube x₀ ρ, G i x ^ 2) + (2 * ρ) ^ n) / 2 := by
    rw [integral_div, integral_add hsq.integrableOn
      (integrableOn_const (volume_cube_ne_top x₀ ρ)), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, volume_cube_toReal x₀ hρ.le]
  have h3 : ∫ x in cube x₀ ρ, G i x ^ 2 ≤ ∫ x, G i x ^ 2 :=
    setIntegral_le_integral hsq (Eventually.of_forall fun x => sq_nonneg _)
  have h4 : ∫ x, G i x ^ 2 ≤ ∫ x, ∑ j, G j x ^ 2 :=
    integral_mono hsq hsum fun x =>
      Finset.single_le_sum (f := fun j => G j x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h2] at h1
  linarith

/-- **Pairing with a mean-zero field.** If `b` vanishes outside `Q(x₀,r)`, has mean zero, and `G`
agrees on `Q(x₀,ρ)` (`2r ≤ ρ`) with a smooth `H` with `‖DHᵢ‖ ≤ D` on `Q(x₀,ρ/2)`, then
`∫ b·G ≤ D n r ∫ ∑ |bᵢ|`. -/
theorem pairing_le {x₀ : 𝔼} {r ρ D : ℝ} (hr : 0 < r) (hrρ : 2 * r ≤ ρ)
    {b G H : Fin n → 𝔼 → ℝ} (hb1 : ∀ i, Integrable (b i)) (hb2 : ∀ i, MemLp (b i) 2)
    (hbsupp : ∀ i, ∀ᵐ x, x ∉ cube x₀ r → b i x = 0) (hbmean : ∀ i, ∫ x, b i x = 0)
    (hG : ∀ i, MemLp (G i) 2)
    (hHG : ∀ i, H i =ᵐ[volume.restrict (cube x₀ ρ)] G i)
    (hHs : ∀ i, ContDiffOn ℝ ∞ (H i) (cube x₀ ρ))
    (hD : ∀ i, ∀ y ∈ cube x₀ (ρ / 2), ‖fderiv ℝ (H i) y‖ ≤ D) :
    ∫ x, ∑ i, b i x * G i x ≤ D * (n * r) * ∫ x, ∑ i, |b i x| := by
  rw [integral_finsetSum (f := fun i x => b i x * G i x) _
      fun i _ => (hb2 i).integrable_mul (hG i),
    integral_finsetSum (f := fun i x => |b i x|) _ fun i _ => (hb1 i).abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsub : cube x₀ r ⊆ cube x₀ (ρ / 2) := cube_mono x₀ (by linarith)
  have hsub' : cube x₀ (ρ / 2) ⊆ cube x₀ ρ := cube_mono x₀ (by linarith)
  have hx₀ : x₀ ∈ cube x₀ (ρ / 2) := fun j => by simp; linarith
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD i x₀ hx₀)
  set c := H i x₀ with hc
  have hHG' : H i =ᵐ[volume.restrict (cube x₀ r)] G i :=
    ae_restrict_of_ae_restrict_of_subset (hsub.trans hsub') (hHG i)
  have hbG : Integrable (fun x => b i x * G i x) := (hb2 i).integrable_mul (hG i)
  have hbH : IntegrableOn (fun x => b i x * H i x) (cube x₀ r) := by
    refine hbG.integrableOn.congr_fun_ae ?_
    filter_upwards [hHG'] with x hx
    rw [hx]
  have e1 : ∫ x, b i x * G i x = ∫ x in cube x₀ r, b i x * (H i x - c) := by
    have hmean : ∫ x in cube x₀ r, b i x = 0 := by
      rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hbsupp i)]
      exact hbmean i
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [hbsupp i] with x hx hx'
      rw [hx hx', zero_mul])]
    simp_rw [mul_sub]
    rw [integral_sub hbH ((hb1 i).integrableOn.mul_const c), integral_mul_const, hmean,
      zero_mul, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hHG'] with x hx
    rw [hx]
  rw [e1]
  have hdiff : ∀ x ∈ cube x₀ (ρ / 2), DifferentiableAt ℝ (H i) x := fun x hx =>
    ((hHs i).contDiffAt ((isOpen_cube x₀ ρ).mem_nhds (hsub' hx))).differentiableAt (by simp)
  have hpt : ∀ x ∈ cube x₀ r, b i x * (H i x - c) ≤ |b i x| * (D * (n * r)) := by
    intro x hx
    have hmv := (convex_cube x₀ (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff (hD i)
      hx₀ (hsub hx)
    have hnorm : ‖x - x₀‖ ≤ n * r :=
      norm_le_of_forall_abs_le (x - x₀) hr.le fun j => by simpa using (hx j).le
    rw [Real.norm_eq_abs] at hmv
    calc b i x * (H i x - c) ≤ |b i x| * |H i x - c| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |b i x| * (D * (n * r)) := by
          gcongr
          exact hmv.trans (mul_le_mul_of_nonneg_left hnorm hD0)
  calc ∫ x in cube x₀ r, b i x * (H i x - c)
      ≤ ∫ x in cube x₀ r, |b i x| * (D * (n * r)) :=
        setIntegral_mono_on (hbH.sub ((hb1 i).integrableOn.mul_const c) |>.congr_fun
          (fun x _ => by simp only [Pi.sub_apply, mul_sub]) (measurableSet_cube x₀ r))
          ((hb1 i).abs.integrableOn.mul_const _) (measurableSet_cube x₀ r) hpt
    _ = D * (n * r) * ∫ x in cube x₀ r, |b i x| := by
        rw [integral_mul_const, mul_comm]
    _ ≤ D * (n * r) * ∫ x, |b i x| := by
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (hb1 i).abs (Eventually.of_forall fun x => abs_nonneg _))
          (mul_nonneg hD0 (by positivity))

/-! ### The test fields and the annuli -/

/-- The test field `1_A (Bᵢ/|Bᵢ|)ᵢ`. -/
def testField (A : Set 𝔼) (B : Fin n → 𝔼 → ℝ) : Fin n → 𝔼 → ℝ :=
  fun i => A.indicator fun x => B i x / |B i x|

lemma mul_div_abs_self' (t : ℝ) : t * (t / |t|) = |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [mul_div_assoc', div_eq_iff (abs_ne_zero.2 ht), abs_mul_abs_self]

lemma div_abs_sq_le_one (t : ℝ) : (t / |t|) ^ 2 ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [div_pow, sq_abs, div_self (pow_ne_zero 2 ht)]

lemma testField_memLp {A : Set 𝔼} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤)
    {B : Fin n → 𝔼 → ℝ} (hB : ∀ i, AEStronglyMeasurable (B i)) (i : Fin n) :
    MemLp (testField A B i) 2 := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  refine (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 ?_
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
  · exact (((hB i).aemeasurable.div (hB i).aemeasurable.norm).aestronglyMeasurable).restrict
  · rw [Real.norm_eq_abs, abs_div, abs_abs]; exact div_self_le_one _

lemma testField_sum_mul (A : Set 𝔼) (B : Fin n → 𝔼 → ℝ) (x : 𝔼) :
    ∑ i, B i x * testField A B i x = A.indicator (fun x => ∑ i, |B i x|) x := by
  by_cases hx : x ∈ A
  · simp [testField, indicator_of_mem hx, mul_div_abs_self']
  · simp [testField, indicator_of_notMem hx]

lemma testField_sum_sq_le (A : Set 𝔼) (B : Fin n → 𝔼 → ℝ) (x : 𝔼) :
    ∑ i, testField A B i x ^ 2 ≤ A.indicator (fun _ => (n : ℝ)) x := by
  by_cases hx : x ∈ A
  · simp only [testField, indicator_of_mem hx]
    calc ∑ i, (B i x / |B i x|) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => div_abs_sq_le_one _
      _ = n := by simp
  · simp [testField, indicator_of_notMem hx]

/-- The annulus `Q(x₀, 2^{m+2} r) ∖ Q(x₀, 2^{m+1} r)`. -/
def annulus (x₀ : 𝔼) (r : ℝ) (m : ℕ) : Set 𝔼 :=
  cube x₀ (2 ^ (m + 2) * r) \ cube x₀ (2 ^ (m + 1) * r)

lemma measurableSet_annulus (x₀ : 𝔼) (r : ℝ) (m : ℕ) : MeasurableSet (annulus x₀ r m) :=
  (measurableSet_cube _ _).diff (measurableSet_cube _ _)

/-- Constant of the off-diagonal estimate. -/
def offDiagConst (n : ℕ) : ℝ := gradConst n * n ^ 2 * 4 ^ n

lemma offDiagConst_nonneg (n : ℕ) [NeZero n] : 0 ≤ offDiagConst n := by
  have := gradConst_nonneg n
  unfold offDiagConst
  positivity

/-- The duality hypothesis of the off-diagonal estimate: `B = Pb` for the Helmholtz projection
`P`, phrased without `P`. -/
def DualHyp (b B : Fin n → 𝔼 → ℝ) : Prop :=
  ∀ g : Fin n → 𝔼 → ℝ, (∀ i, MemLp (g i) 2) → ∃ G : Fin n → 𝔼 → ℝ,
    (∀ i, MemLp (G i) 2) ∧ (∫ x, ∑ i, G i x ^ 2) ≤ ∫ x, ∑ i, g i x ^ 2 ∧
    CurlFree univ G ∧ DivFree univ (fun i x => G i x - g i x) ∧
    ∫ x, ∑ i, B i x * g i x = ∫ x, ∑ i, b i x * G i x

lemma const_algebra (K t r : ℝ) (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    K * ((t * r)⁻¹) ^ (n + 1) * ((n * (4 * (t * r)) ^ n + (2 * (t * r)) ^ n) / 2) * (n * r) =
      K * n * t⁻¹ * ((n * 4 ^ n + 2 ^ n) / 2) := by
  rw [mul_pow, mul_pow, mul_pow, inv_pow, pow_succ]
  field_simp
  ring

/-- **One annulus.** `∫_{A_m} ∑|Bᵢ| ≤ C 2^{-m-1} ∫ ∑|bᵢ|`. -/
theorem annulus_bound [NeZero n] {x₀ : 𝔼} {r : ℝ} (hr : 0 < r) {b B : Fin n → 𝔼 → ℝ}
    (hb1 : ∀ i, Integrable (b i)) (hb2 : ∀ i, MemLp (b i) 2)
    (hbsupp : ∀ i, ∀ᵐ x, x ∉ cube x₀ r → b i x = 0) (hbmean : ∀ i, ∫ x, b i x = 0)
    (hB : ∀ i, MemLp (B i) 2) (hdual : DualHyp b B) (m : ℕ) :
    ∫⁻ x in annulus x₀ r m, ENNReal.ofReal (∑ i, |B i x|) ≤
      ENNReal.ofReal (offDiagConst n * ((2 : ℝ) ^ (m + 1))⁻¹ * ∫ x, ∑ i, |b i x|) := by
  set t : ℝ := 2 ^ (m + 1) with ht
  have ht1 : 2 ≤ t := by
    rw [ht]; calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  set ρ : ℝ := t * r with hρdef
  have hρ : 0 < ρ := by positivity
  have h2ρ : (2 : ℝ) ^ (m + 2) * r = 2 * ρ := by rw [hρdef, ht, pow_succ]; ring
  set A := annulus x₀ r m with hA
  have hAm : MeasurableSet A := measurableSet_annulus x₀ r m
  have hAsub : A ⊆ cube x₀ (2 * ρ) := fun x hx => by
    have := hx.1; rwa [h2ρ] at this
  have hAf : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cube_ne_top x₀ (2 * ρ)) (measure_mono hAsub)
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  set g := testField A B with hg_def
  have hg : ∀ i, MemLp (g i) 2 := testField_memLp hAm hAf fun i => (hB i).aestronglyMeasurable
  obtain ⟨G, hG, hGg, hcurl, hdiv, heq⟩ := hdual g hg
  have hd : DivFree (cube x₀ ρ) G := divFree_of_sub hdiv fun i x hx =>
    indicator_of_notMem (fun (h : x ∈ A) => h.2 hx) _
  have hM : ∫ x, ∑ j, G j x ^ 2 ≤ n * (4 * ρ) ^ n := by
    refine hGg.trans ?_
    calc ∫ x, ∑ j, g j x ^ 2 ≤ ∫ x, A.indicator (fun _ => (n : ℝ)) x :=
          integral_mono (integrable_finsetSum _ fun j _ => (hg j).integrable_sq)
            ((integrable_indicator_iff hAm).2 (integrableOn_const hAf))
            (testField_sum_sq_le A B)
      _ = volume.real A * n := by rw [integral_indicator_const _ hAm, smul_eq_mul]
      _ ≤ (4 * ρ) ^ n * n := by
          gcongr
          calc volume.real A ≤ volume.real (cube x₀ (2 * ρ)) :=
                measureReal_mono hAsub (volume_cube_ne_top _ _)
            _ = (4 * ρ) ^ n := by
                rw [measureReal_def, volume_cube_toReal x₀ (by positivity)]; ring
      _ = n * (4 * ρ) ^ n := mul_comm _ _
  obtain ⟨H, hHG, hHs, hgrad⟩ := local_grad_bound hρ hG hcurl hd hM
  have h2r : 2 * r ≤ ρ := by rw [hρdef]; nlinarith
  have hpair := pairing_le hr h2r hb1 hb2 hbsupp hbmean hG hHG hHs hgrad
  have hfint : IntegrableOn (fun x => ∑ i, |B i x|) A :=
    integrable_finsetSum _ fun i _ => (((hB i).restrict A).integrable (by norm_num)).abs
  have hlhs : ∫ x in A, ∑ i, |B i x| = ∫ x, ∑ i, B i x * g i x := by
    rw [← integral_indicator hAm]
    exact integral_congr_ae (Eventually.of_forall fun x => (testField_sum_mul A B x).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hfint
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hlhs, heq]
  refine hpair.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun x => Finset.sum_nonneg fun i _ => abs_nonneg _))
  -- the constant
  have hK := gradConst_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h24 : (2 : ℝ) ^ n ≤ n * 4 ^ n :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) n).trans
      (le_mul_of_one_le_left (by positivity) hn1)
  have e : gradConst n * (ρ⁻¹) ^ (n + 1) * ((n * (4 * ρ) ^ n + (2 * ρ) ^ n) / 2) * (n * r) =
      gradConst n * n * t⁻¹ * ((n * 4 ^ n + 2 ^ n) / 2) :=
    const_algebra _ t r hr (by positivity) n
  rw [e]
  calc gradConst n * n * t⁻¹ * ((n * 4 ^ n + 2 ^ n) / 2)
      ≤ gradConst n * n * t⁻¹ * (n * 4 ^ n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = offDiagConst n * t⁻¹ := by unfold offDiagConst; ring

/-! ### Summation over the annuli -/

lemma two_pow_mul_mono {r : ℝ} (hr : 0 < r) {k l : ℕ} (h : k ≤ l) :
    (2 : ℝ) ^ k * r ≤ 2 ^ l * r :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr.le

/-- **Off-diagonal (Hörmander) estimate, dual form.** -/
theorem offDiag_estimate [NeZero n] {x₀ : 𝔼} {r : ℝ} (hr : 0 < r) {b B : Fin n → 𝔼 → ℝ}
    (hb1 : ∀ i, Integrable (b i)) (hb2 : ∀ i, MemLp (b i) 2)
    (hbsupp : ∀ i, ∀ᵐ x, x ∉ cube x₀ r → b i x = 0) (hbmean : ∀ i, ∫ x, b i x = 0)
    (hB : ∀ i, MemLp (B i) 2) (hdual : DualHyp b B) :
    ∫⁻ x in (cube x₀ (2 * r))ᶜ, ENNReal.ofReal (∑ i, |B i x|) ≤
      ENNReal.ofReal (offDiagConst n * ∫ x, ∑ i, |b i x|) := by
  set nb := ∫ x, ∑ i, |b i x| with hnb
  have hnb0 : 0 ≤ nb := integral_nonneg fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hc0 := offDiagConst_nonneg n
  set S : ℕ → Set 𝔼 := fun K => cube x₀ (2 ^ (K + 1) * r) \ cube x₀ (2 * r) with hS
  have hSK : ∀ K, ∫⁻ x in S K, ENNReal.ofReal (∑ i, |B i x|) ≤
      ENNReal.ofReal (offDiagConst n * nb * (1 - ((2 : ℝ) ^ K)⁻¹)) := by
    intro K
    induction K with
    | zero => simp [hS]
    | succ K ih =>
      have hunion : S (K + 1) = S K ∪ annulus x₀ r K := by
        ext x
        simp only [hS, annulus, mem_union, Set.mem_sdiff]
        have h1 : cube x₀ (2 ^ (K + 1) * r) ⊆ cube x₀ (2 ^ (K + 1 + 1) * r) :=
          cube_mono x₀ (two_pow_mul_mono hr (by omega))
        have h2 : cube x₀ (2 * r) ⊆ cube x₀ (2 ^ (K + 1) * r) :=
          cube_mono x₀ (by simpa using two_pow_mul_mono hr (by omega : 1 ≤ K + 1))
        constructor
        · rintro ⟨hx1, hx2⟩
          by_cases hx : x ∈ cube x₀ (2 ^ (K + 1) * r)
          · exact Or.inl ⟨hx, hx2⟩
          · exact Or.inr ⟨hx1, hx⟩
        · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
          · exact ⟨h1 hx1, hx2⟩
          · exact ⟨hx1, fun h => hx2 (h2 h)⟩
      have hdisj : Disjoint (S K) (annulus x₀ r K) :=
        Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1
      rw [hunion, lintegral_union (measurableSet_annulus x₀ r K) hdisj]
      have hpos : 0 ≤ 1 - ((2 : ℝ) ^ K)⁻¹ :=
        sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      calc _ ≤ ENNReal.ofReal (offDiagConst n * nb * (1 - ((2 : ℝ) ^ K)⁻¹)) +
            ENNReal.ofReal (offDiagConst n * ((2 : ℝ) ^ (K + 1))⁻¹ * nb) :=
            add_le_add ih (annulus_bound hr hb1 hb2 hbsupp hbmean hB hdual K)
        _ = ENNReal.ofReal (offDiagConst n * nb * (1 - ((2 : ℝ) ^ K)⁻¹) +
            offDiagConst n * ((2 : ℝ) ^ (K + 1))⁻¹ * nb) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ = ENNReal.ofReal (offDiagConst n * nb * (1 - ((2 : ℝ) ^ (K + 1))⁻¹)) := by
            congr 1
            rw [pow_succ]
            field_simp
            ring
  have hmono : Monotone S := by
    refine monotone_nat_of_le_succ fun K x hx => ⟨?_, hx.2⟩
    exact cube_mono x₀ (two_pow_mul_mono hr (by omega)) hx.1
  have hcomp : (cube x₀ (2 * r))ᶜ = ⋃ K, S K := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, hS, Set.mem_sdiff]
    constructor
    · intro hx
      obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (‖x - x₀‖ / r) (by norm_num : (1 : ℝ) < 2)
      refine ⟨K, fun i => ?_, hx⟩
      have h1 := abs_apply_sub_le x x₀ i
      rw [div_lt_iff₀ hr] at hK
      calc |x i - x₀ i| ≤ ‖x - x₀‖ := h1
        _ < 2 ^ K * r := hK
        _ ≤ 2 ^ (K + 1) * r := two_pow_mul_mono hr (by omega)
    · rintro ⟨K, -, hx⟩
      exact hx
  rw [hcomp, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun K => (hSK K).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))

end CZ
end Rigidity
