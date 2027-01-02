/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLaw

@[expose] public section

/-!
# Entropy comparison when one density may vanish

Use the original pointwise Hellinger estimate only on the positive part of the
reference. The support condition handles the remaining zero cases.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {u s : Circle → ℝ}

/-- The finite pairing hypotheses for an independent reference density. -/
structure LogReference (ν : Measure Circle) (u s : Circle → ℝ) : Prop where
  meas : Measurable s
  nn : ∀ z, 0 ≤ s z
  support : ∀ z, 0 < u z → 0 < s z
  cross : Integrable (fun z => u z * log (s z)) ν

/-- The finite-branch integral. Use under support domination and integrability. -/
def relative {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) : ℝ :=
  ∫ x, f x * log (f x / g x) ∂μ

/-- Compute the relative entropy without dividing on the zero set of f. -/
theorem relative_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (he : Integrable (fun x => f x * log (f x)) μ)
    (hc : Integrable (fun x => f x * log (g x)) μ) :
    Integrable (fun x => f x * log (f x / g x)) μ ∧
    relative μ f g = (∫ x, f x * log (f x) ∂μ) - ∫ x, f x * log (g x) ∂μ := by
  have eq : (fun x => f x * log (f x / g x)) =ᵐ[μ]
      fun x => f x * log (f x) - f x * log (g x) := by
    filter_upwards [hs] with x hx
    rcases (hf x).eq_or_lt with h | h
    · simp [← h]
    rw [log_div h.ne' (hx h).ne', mul_sub]
  exact ⟨(he.sub' hc).congr eq.symm, (integral_congr_ae eq).trans (integral_sub he hc)⟩

theorem LogReference.of_bound (a : Profile ν u) (hm : Measurable s)
    (h : ∀ z, 0 < s z) {C : ℝ} (hc : ∀ z, |log (s z)| ≤ C) : LogReference ν u s :=
  ⟨hm, fun z => (h z).le, fun z _ => h z,
    a.mass.mul_bdd hm.log.aestronglyMeasurable
      (ae_of_all _ fun z => (norm_eq_abs _).trans_le (hc z))⟩

theorem LogReference.of_mul_le (a : Profile ν u) (b : Profile ν s)
    {p : ℝ} (hp : 0 < p) (h : ∀ z, p * u z ≤ s z) : LogReference ν u s := by
  refine ⟨b.meas, b.nn, fun z hz => (mul_pos hp hz).trans_le (h z), ?_⟩
  refine (b.ent.norm.div_const p).mono' (a.meas.mul b.meas.log).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (u z), abs_of_nonneg (a.nn z),
    Real.norm_eq_abs (s z), abs_of_nonneg (b.nn z), le_div_iff₀ hp]
  calc
    _ = p * u z * ‖log (s z)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

/-- Equal mass suffices, with no normalization of the background measure. -/
theorem LogReference.nonneg (r : LogReference ν u s) (a : Profile ν u)
    (hs : Integrable s ν) (hm : (∫ z, u z ∂ν) = ∫ z, s z ∂ν) :
    0 ≤ relative ν u s := by
  have hi := (relative_eq a.nn (ae_of_all _ r.support) a.ent r.cross).1
  have h (z) : u z - s z ≤ u z * log (u z / s z) := by
    rcases (a.nn z).eq_or_lt with h | h
    · simpa only [← h, zero_mul, zero_sub, neg_nonpos] using r.nn z
    linarith only [sqrt_gap_le (a.nn z) (r.support z h),
      sq_nonneg (√(u z) - √(s z))]
  have he := integral_mono (a.mass.sub' hs) hi h
  rw [integral_sub a.mass hs, hm, sub_self] at he
  exact he

end Thermal.Stability.Rate
