/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.PacketProduct

/-!
# Symmetrizing disjoint labeled products

Every permutation has the same summed marginal and pair energy.
At each configuration at most one permutation contributes. This gives
the full factorial entropy correction, including at zeros of the density.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace Thermal.Packet

variable {n : ℕ} {f : Fin n → ℝ → ℝ}

section Average

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X} {u : ι → X → ℝ}

private def average (u : ι → X → ℝ) (x : X) := (∑ i, u i x) / (Fintype.card ι : ℝ)

private theorem avg_meas (hu : ∀ i, Measurable (u i)) : Measurable (average u) :=
  (Finset.measurable_fun_sum _ (fun i _ => hu i)).div_const _

omit [MeasurableSpace X] in
private theorem avg_nonneg (hu : ∀ i x, 0 ≤ u i x) (x : X) : 0 ≤ average u x :=
  div_nonneg (Finset.sum_nonneg (fun i _ => hu i x)) (Nat.cast_nonneg _)

private theorem avg_integral [Nonempty ι] {c : ℝ}
    (hi : ∀ i, Integrable (u i) μ) (he : ∀ i, ∫ x, u i x ∂μ = c) :
    Integrable (average u) μ ∧ (∫ x, average u x ∂μ) = c := by
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).div_const _, ?_⟩
  unfold average
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by positivity)

private theorem avg_density (hm : ∀ i, Measurable (u i)) (hp : ∀ i x, 0 ≤ u i x) :
    μ.withDensity (fun x => ENNReal.ofReal (average u x)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) •
        ∑ i, μ.withDensity (fun x => ENNReal.ofReal (u i x)) := by
  ext s hs
  simp only [smul_apply, smul_eq_mul, sum_apply, withDensity_apply _ hs]
  have he (x : X) : ENNReal.ofReal (average u x) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * ∑ i, ENNReal.ofReal (u i x) := by
    rw [average, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i x)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal)]

private theorem avg_marginal [Nonempty ι] {ν : Measure ℝ} {ρ : ℝ → ℝ}
    {μ : Measure (Fin n → ℝ)} {v : ι → (Fin n → ℝ) → ℝ}
    (hm : ∀ i, Measurable (v i)) (hp : ∀ i x, 0 ≤ v i x)
    (hs : ∀ i, HasSummedMarginal μ ν (v i) ρ) :
    HasSummedMarginal μ ν (average v) ρ := by
  unfold HasSummedMarginal at hs ⊢
  rw [avg_density hm hp]
  simp_rw [Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
    Measure.map_finset_sum (measurable_pi_apply _).aemeasurable]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul]

omit [MeasurableSpace X] in
private theorem avg_log [Nonempty ι]
    (hd : ∀ i j, i ≠ j → ∀ x, u i x ≠ 0 → u j x = 0) (x : X) :
    average u x * log (average u x) =
      average (fun i y => u i y * log (u i y) - u i y * log (Fintype.card ι : ℝ)) x := by
  unfold average
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : u i x = 0
  · simp [hx]
  · rw [Finset.sum_eq_single i (fun j _ hj => hd i j hj.symm x hx)
      (fun h => False.elim (h (Finset.mem_univ _))), log_div hx (by positivity), mul_sub]

private theorem avg_entropy [Nonempty ι] {a : ℝ}
    (hd : ∀ i j, i ≠ j → ∀ x, u i x ≠ 0 → u j x = 0)
    (h1 : ∀ i, ∫ x, u i x ∂μ = 1)
    (hi : ∀ i, Integrable (fun x => u i x * log (u i x)) μ)
    (he : ∀ i, ∫ x, u i x * log (u i x) ∂μ = a) :
    Integrable (fun x => average u x * log (average u x)) μ ∧
      (∫ x, average u x * log (average u x) ∂μ) = a - log (Fintype.card ι : ℝ) := by
  have hu (i) := Integrable.of_integral_ne_zero ((h1 i).trans_ne one_ne_zero)
  simp_rw [avg_log hd]
  refine avg_integral (fun i => (hi i).sub ((hu i).mul_const _)) (fun i => ?_)
  rw [integral_sub (hi i) ((hu i).mul_const _), he, integral_mul_const, h1, one_mul]

private theorem avg_energy [Nonempty ι] {b : ℝ} {H : X → ℝ}
    (hi : ∀ i, Integrable (fun x => u i x * H x) μ)
    (he : ∀ i, 2 * (∫ x, u i x * H x ∂μ) = b) :
    Integrable (fun x => average u x * H x) μ ∧ (2 * ∫ x, average u x * H x ∂μ) = b := by
  have hq (i) : (∫ x, u i x * H x ∂μ) = b / 2 := by linarith only [he i]
  have ht (x) : average u x * H x = average (fun i y => u i y * H y) x := by
    rw [average, average, div_mul_eq_mul_div, Finset.sum_mul]
  simp_rw [ht]
  obtain ⟨ha, hb⟩ := avg_integral (u := fun i y => u i y * H y) hi hq
  exact ⟨ha, by rw [hb]; ring⟩

end Average

private theorem relabel_energy (σ : Equiv.Perm (Fin n)) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, energy (f (σ i)) (f (σ j))) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, energy (f i) (f j) := by
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Equiv.sum_comp σ (fun j => energy (f (σ i)) (f j))]

private theorem relabel_disjoint (hd : ∀ i j, i ≠ j → ∀ x, f i x ≠ 0 → f j x = 0)
    (σ τ : Equiv.Perm (Fin n)) (hne : σ ≠ τ) (x : Fin n → ℝ)
    (hx : joint (f ∘ σ) x ≠ 0) : joint (f ∘ τ) x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, σ i = τ i from fun h => hne (Equiv.ext h))
  have h : ∀ j, j ∈ Finset.univ → f (σ j) (x j) ≠ 0 := Finset.prod_ne_zero_iff.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hd _ _ hi _ (h i (Finset.mem_univ i)))

/-- Averaging the labeled products over every permutation preserves the
energy and lowers the entropy integral by the logarithm of the factorial. -/
theorem mixture (h : ∀ i, UnitLaw (f i)) (hc : ∀ i j, Integrable (cross (f i) (f j)))
    (hd : ∀ i j, i ≠ j → ∀ x, f i x ≠ 0 → f j x = 0) :
    ∃ P : (Fin n → ℝ) → ℝ, let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    Measurable P ∧ (∀ x, 0 ≤ P x) ∧ (∫ x, P x ∂μ) = 1 ∧
    HasSummedMarginal μ volume P (fun x => ∑ i, f i x) ∧
    Integrable (fun x => P x * log (P x)) μ ∧ Integrable (fun x => P x * pairSum x) μ ∧
    (∫ x, P x * log (P x) ∂μ) = (∑ i, entropy (f i)) - log (n.factorial : ℝ) ∧
    2 * (∫ x, P x * pairSum x ∂μ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, energy (f i) (f j) := by
  let u := fun σ : Equiv.Perm (Fin n) => joint (f ∘ σ)
  have hu (σ : Equiv.Perm (Fin n)) :=
    product (f := f ∘ σ) (fun i => h (σ i)) (fun i j => hc (σ i) (σ j))
  have he (σ : Equiv.Perm (Fin n)) :
      (∑ i, entropy (f (σ i))) = ∑ i, entropy (f i) := Equiv.sum_comp σ (entropy ∘ f)
  have hs (σ : Equiv.Perm (Fin n)) (x : ℝ) :
      (∑ i, f (σ i) x) = ∑ i, f i x := Equiv.sum_comp σ (fun i => f i x)
  simp only [Function.comp_apply, he, hs, relabel_energy, forall_and] at hu
  obtain ⟨hm, hp, h1, hmarg, hiJ, hiH, eJ, eH⟩ := hu
  have hI (σ) := Integrable.of_integral_ne_zero ((h1 σ).trans_ne one_ne_zero)
  obtain ⟨hi, hE⟩ := avg_entropy (u := u) (relabel_disjoint hd) h1 hiJ eJ
  obtain ⟨hg, hG⟩ := avg_energy (u := u) (H := pairSum) hiH eH
  rw [Fintype.card_perm, Fintype.card_fin] at hE
  exact ⟨average u, avg_meas hm, avg_nonneg hp, (avg_integral hI h1).2,
    avg_marginal hm hp hmarg, hi, hg, hE, hG⟩

end Thermal.Packet
