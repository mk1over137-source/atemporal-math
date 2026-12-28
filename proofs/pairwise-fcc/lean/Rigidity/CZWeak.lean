-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZDecomposition

/-!
# Calderón–Zygmund, step 4: weak type (1,1) on dyadic step functions

For `P` with the properties `IsHelmholtz` and a dyadic step function `f`,
`|{|Pf|₁ > 2t}| ≤ C(n) t⁻¹ ‖f‖₁` (`weak_one_one`, norms `|·|₁ = ∑ᵢ |·ᵢ|`).

Proof: `f = g + ∑_Q b_Q` (`cz_decomposition`), so `Pf = Pg + ∑_Q P b_Q` a.e.  Chebyshev and
`‖Pg‖₂ ≤ ‖g‖₂` bound `|{|Pg|₁ > t}|`; the doubled cubes have total measure `≤ 2ⁿ t⁻¹ ‖f‖₁`; off
them the off-diagonal estimate (`offDiag_estimate`) bounds `∫ |∑ P b_Q|₁ ≤ C ∑ ‖b_Q‖₁`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open Rigidity.Whitney
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

lemma sq_nrm1_le (F : Fin n → E n → ℝ) (x : E n) : nrm1 F x ^ 2 ≤ n * ∑ i, F i x ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |F i x|)
  simpa [nrm1, sq_abs] using this

lemma aestronglyMeasurable_nrm1 {μ : Measure (E n)} {F : Fin n → E n → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) : AEStronglyMeasurable (nrm1 F) μ := by
  unfold nrm1
  exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ => (hF i).norm

/-- Chebyshev for an `L²` field: `|{|G|₁ > t}| ≤ n t⁻² ∫ |G|²`. -/
lemma volume_lt_nrm1_le {G : Fin n → E n → ℝ} (hG : IsL2 G) {t : ℝ} (ht : 0 < t) :
    volume {x | t < nrm1 G x} ≤ ENNReal.ofReal (n * (∫ x, ∑ i, G i x ^ 2) / t ^ 2) := by
  set h : E n → ℝ := fun x => n * ∑ i, G i x ^ 2 with hh
  have hint : Integrable h :=
    (integrable_finsetSum _ fun i _ => (hG i).integrable_sq).const_mul _
  have h0 : ∀ x, 0 ≤ h x := fun x => by positivity
  have hsub : {x | t < nrm1 G x} ⊆ {x | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (h x)} := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have := sq_nrm1_le G x
    have h2 : t ^ 2 ≤ nrm1 G x ^ 2 := pow_le_pow_left₀ ht.le (le_of_lt hx) 2
    exact h2.trans this
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable
    hint.aemeasurable) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans
    (le_of_eq ?_)
  change (∫⁻ a, ENNReal.ofReal (h a)) / ENNReal.ofReal (t ^ 2) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0),
    ← ENNReal.ofReal_div_of_pos (by positivity), hh, integral_const_mul]

/-- Markov on a set: `|{h > t} ∩ E| ≤ t⁻¹ ∫_E h`. -/
lemma volume_lt_inter_le {h : E n → ℝ} (hm : AEMeasurable h) {t : ℝ} (ht : 0 < t) (E : Set (E n)) :
    volume ({x | t < h x} ∩ E) ≤ (∫⁻ x in E, ENNReal.ofReal (h x)) / ENNReal.ofReal t := by
  refine (Measure.le_restrict_apply E _).trans ?_
  refine (measure_mono (Set.ofPred_subset_ofPred_of_imp fun x (hx : t < h x) => ?_)).trans
    (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable hm.restrict)
      (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top)
  exact ENNReal.ofReal_le_ofReal hx.le

/-- The constant of the weak (1,1) estimate. -/
def weakConst (n : ℕ) : ℝ := n * (1 + 4 ^ n) + 2 ^ n + 2 * offDiagConst n

lemma weakConst_nonneg (n : ℕ) [NeZero n] : 0 ≤ weakConst n := by
  have := offDiagConst_nonneg n
  unfold weakConst
  positivity

/-- **Weak type (1,1)** on dyadic step functions. -/
theorem weak_one_one [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {k₀ : ℤ} {M : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → Fin n → ℝ}
    {t : ℝ} (ht : 0 < t) :
    volume {x | 2 * t < nrm1 (P (stepFn k₀ M c)) x} ≤
      ENNReal.ofReal (weakConst n / t * ∫ x, nrm1 (stepFn k₀ M c) x) := by
  obtain ⟨S, g, hdec, hgL2, hg2, hvol, hb1⟩ := cz_decomposition (k₀ := k₀) (M := M) (c := c) ht
  set f := stepFn k₀ M c with hf_def
  set A := ∫ x, nrm1 f x with hA
  have hA0 : 0 ≤ A := integral_nonneg (nrm1_nonneg f)
  set b : ℤ × (Fin n → ℤ) → Fin n → E n → ℝ := fun p => bpart f p with hb_def
  have hbL2 : ∀ p, IsL2 (b p) := fun p => bpart_memLp 2 (stepFn_memLp 2) p
  have hfeq : f = g + ∑ p ∈ S, b p := by
    funext i x
    simp only [Pi.add_apply, Finset.sum_apply]
    exact hdec i x
  -- `Pf = Pg + ∑ P b_Q` a.e.
  set G := P g with hG_def
  set B : Fin n → E n → ℝ := fun i x => ∑ p ∈ S, P (b p) i x with hB_def
  have hPf : ∀ i, P f i =ᵐ[volume] fun x => G i x + B i x := by
    intro i
    rw [hfeq]
    filter_upwards [hP.add g (∑ p ∈ S, b p) hgL2 (IsHelmholtz.isL2_sum S fun p _ => hbL2 p) i,
      hP.sum_ae S (fun p _ => hbL2 p) i] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  have hle : ∀ᵐ x, nrm1 (P f) x ≤ nrm1 G x + nrm1 B x := by
    have := ae_all_iff.2 hPf
    filter_upwards [this] with x hx
    unfold nrm1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [hx i]; exact abs_add_le _ _
  have hsub : {x | 2 * t < nrm1 (P f) x} ≤ᵐ[volume]
      ({x | t < nrm1 G x} ∪ {x | t < nrm1 B x} : Set (E n)) := by
    filter_upwards [hle] with x hx (h : 2 * t < nrm1 (P f) x)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    linarith
  -- the good part
  have hGood : volume {x | t < nrm1 G x} ≤ ENNReal.ofReal (n * (1 + 4 ^ n) / t * A) := by
    refine (volume_lt_nrm1_le (hP.memLp g hgL2) ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := (hP.norm_le g hgL2).trans hg2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ↑n * (∫ x, ∑ i, G i x ^ 2) * t ≤ ↑n * ((1 + 4 ^ n) * t * A) * t := by gcongr
      _ = ↑n * (1 + 4 ^ n) * A * t ^ 2 := by ring
  -- the doubled cubes
  set Qs : ℤ × (Fin n → ℤ) → Set (E n) := fun p => cube (dctr p.1 p.2) (2 * (2 ^ p.1 / 2))
    with hQs
  have hvolQ : volume (⋃ p ∈ S, Qs p) ≤ ENNReal.ofReal (2 ^ n / t * A) := by
    refine (measure_biUnion_finset_le S Qs).trans ?_
    have e : ∀ p ∈ S, volume (Qs p) = ENNReal.ofReal (2 ^ n * ((2 : ℝ) ^ p.1) ^ n) := by
      intro p _
      rw [hQs, volume_cube, ← ENNReal.ofReal_pow (by positivity [two_zpow_pos p.1])]
      congr 1
      ring
    rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by
      positivity [two_zpow_pos p.1]]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, div_mul_eq_mul_div, le_div_iff₀ ht]
    have := mul_le_mul_of_nonneg_left hvol (by positivity : (0 : ℝ) ≤ 2 ^ n)
    linarith
  -- the bad part off the doubled cubes
  have hBm : AEMeasurable (nrm1 B) := by
    refine (aestronglyMeasurable_nrm1 fun i => ?_).aemeasurable
    exact Finset.aestronglyMeasurable_fun_sum S fun p _ =>
      (hP.memLp (b p) (hbL2 p) i).aestronglyMeasurable
  have hoff : ∀ p ∈ S, ∫⁻ x in (Qs p)ᶜ, ENNReal.ofReal (nrm1 (P (b p)) x) ≤
      ENNReal.ofReal (offDiagConst n * ∫ x, nrm1 (b p) x) := by
    intro p _
    have hr : (0 : ℝ) < 2 ^ p.1 / 2 := by positivity [two_zpow_pos p.1]
    exact offDiag_estimate hr
      (fun i => memLp_one_iff_integrable.1 (bpart_memLp 1 (stepFn_memLp 1) p i)) (hbL2 p)
      (fun i => bpart_ae_eq_zero p i) (fun i => integral_bpart stepFn_integrable p i)
      (hP.memLp (b p) (hbL2 p)) (hP.dualHyp (hbL2 p))
  have hBad : volume ({x | t < nrm1 B x} ∩ (⋃ p ∈ S, Qs p)ᶜ) ≤
      ENNReal.ofReal (2 * offDiagConst n / t * A) := by
    refine (volume_lt_inter_le hBm ht _).trans ?_
    have hpt : ∀ x, ENNReal.ofReal (nrm1 B x) ≤
        ∑ p ∈ S, ENNReal.ofReal (nrm1 (P (b p)) x) := by
      intro x
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => nrm1_nonneg _ x]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold nrm1
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    have h1 : ∫⁻ x in (⋃ p ∈ S, Qs p)ᶜ, ENNReal.ofReal (nrm1 B x) ≤
        ∑ p ∈ S, ENNReal.ofReal (offDiagConst n * ∫ x, nrm1 (b p) x) := by
      calc ∫⁻ x in (⋃ p ∈ S, Qs p)ᶜ, ENNReal.ofReal (nrm1 B x)
          ≤ ∫⁻ x in (⋃ p ∈ S, Qs p)ᶜ, ∑ p ∈ S, ENNReal.ofReal (nrm1 (P (b p)) x) :=
            lintegral_mono fun x => hpt x
        _ = ∑ p ∈ S, ∫⁻ x in (⋃ p ∈ S, Qs p)ᶜ, ENNReal.ofReal (nrm1 (P (b p)) x) :=
            lintegral_finsetSum' S fun p _ =>
              (ENNReal.measurable_ofReal.comp_aemeasurable
                (aestronglyMeasurable_nrm1 fun i =>
                  (hP.memLp (b p) (hbL2 p) i).aestronglyMeasurable).aemeasurable).restrict
        _ ≤ ∑ p ∈ S, ∫⁻ x in (Qs p)ᶜ, ENNReal.ofReal (nrm1 (P (b p)) x) :=
            Finset.sum_le_sum fun p hp => lintegral_mono_set
              (compl_subset_compl.2 (subset_biUnion_of_mem (u := Qs) hp))
        _ ≤ _ := Finset.sum_le_sum hoff
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (offDiagConst_nonneg n)
      (integral_nonneg (nrm1_nonneg _))] at h1
    refine (ENNReal.div_le_div_right h1 _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos ht]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb1 (offDiagConst_nonneg n)).trans_eq (by ring)
  -- assemble
  calc volume {x | 2 * t < nrm1 (P f) x}
      ≤ volume ({x | t < nrm1 G x} ∪ {x | t < nrm1 B x}) := measure_mono_ae hsub
    _ ≤ volume {x | t < nrm1 G x} + volume {x | t < nrm1 B x} := measure_union_le _ _
    _ ≤ volume {x | t < nrm1 G x} + (volume (⋃ p ∈ S, Qs p) +
          volume ({x | t < nrm1 B x} ∩ (⋃ p ∈ S, Qs p)ᶜ)) := by
        gcongr
        calc volume {x | t < nrm1 B x}
            ≤ volume ((⋃ p ∈ S, Qs p) ∪ ({x | t < nrm1 B x} ∩ (⋃ p ∈ S, Qs p)ᶜ)) :=
              measure_mono fun x hx => by
                by_cases h : x ∈ ⋃ p ∈ S, Qs p
                · exact Or.inl h
                · exact Or.inr ⟨hx, h⟩
          _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (n * (1 + 4 ^ n) / t * A) + (ENNReal.ofReal (2 ^ n / t * A) +
          ENNReal.ofReal (2 * offDiagConst n / t * A)) := by gcongr
    _ = ENNReal.ofReal (weakConst n / t * A) := by
        have h1 : 0 ≤ n * (1 + 4 ^ n) / t * A := by positivity
        have h2 : 0 ≤ 2 ^ n / t * A := by positivity
        have h3 : 0 ≤ 2 * offDiagConst n / t * A := by
          have := offDiagConst_nonneg n; positivity
        rw [← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_add h1 (add_nonneg h2 h3)]
        congr 1
        unfold weakConst
        ring

end CZ
end Rigidity
