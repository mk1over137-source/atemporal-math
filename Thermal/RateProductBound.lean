/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLowerDensity

@[expose] public section

/-!
# An extra contribution from one fixed label

Use a product only between the singleton and the whole group. No
product assumption on the coordinates of the latter is made.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {d D γ : ℝ} {ν : Measure Circle}
  {x : Fin (m + 1) → Circle}

/-- Split at any designated index. -/
theorem split_integral [SigmaFinite ν] (i : Fin (m + 1)) {f : Circle → ℝ}
    {g : (Fin m → Circle) → ℝ} (hf : Integrable f ν)
    (hg : Integrable g (Measure.pi fun _ => ν)) :
    Integrable (fun y => f (y i) * g (others i y)) (Measure.pi fun _ => ν) ∧
      (∫ y, f (y i) * g (others i y) ∂Measure.pi (fun _ => ν)) =
        (∫ z, f z ∂ν) * ∫ u, g u ∂Measure.pi (fun _ => ν) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ => Circle) (fun _ => ν) i
  have hi := hf.mul_prod hg
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  exact (h.integral_comp' (fun z => f z.1 * g z.2)).trans (integral_prod_mul f g)

/-- Coefficient of the single extra term. -/
def extraCoeff (m : ℕ) (γ : ℝ) : ℝ := branchCoeff m γ * crossFloor m γ

theorem extraCoeff_pos (m : ℕ) (γ : ℝ) : 0 < extraCoeff m γ :=
  mul_pos (branchCoeff_pos m γ) (crossFloor_pos m γ)

/-- One extra density. There is no sum over the distinguished index. -/
def extraDensity (i : Fin (m + 1)) (γ D : ℝ) (hb : ‖south d‖ < 1)
    (x : Fin (m + 1) → Circle) :=
  extraCoeff m γ * (windowSlice d D γ (x i) * groupSlice m γ hb D (others i x))

theorem south_width_pos (hb : ‖south d‖ < 1) : 0 < d := by
  rw [south, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hb
  linarith [le_abs_self (1 - d)]

theorem extra_support (i : Fin (m + 1)) (hb : ‖south d‖ < 1)
    (hp : 0 < extraDensity i γ D hb x) :
    x i ∈ window D ∧ others i x ∈ groupBall m D := by
  have h := pos_of_mul_pos_right hp (extraCoeff_pos m γ).le
  exact ⟨windowSlice_support (pos_of_mul_pos_left h (groupSlice_nonneg γ hb D _)),
    groupSlice_support hb (pos_of_mul_pos_right h (windowSlice_nonneg (south_width_pos hb).le D γ _))⟩

theorem extra_integral [IsFiniteMeasure ν] (i : Fin (m + 1))
    (hγ : 0 ≤ γ) (hD : 0 < D) (hb : ‖south d‖ < 1) :
    Integrable (extraDensity i γ D hb) (Measure.pi fun _ => ν) ∧
      (∫ y, extraDensity i γ D hb y ∂Measure.pi (fun _ => ν)) =
        extraCoeff m γ * ((∫ z, windowSlice d D γ z ∂ν) *
          ∫ u, groupSlice m γ hb D u ∂Measure.pi (fun _ => ν)) := by
  obtain ⟨hi, he⟩ := split_integral (ν := ν) i (windowSlice_int d hD γ) (groupSlice_int m hγ hb D)
  refine ⟨hi.const_mul _, ?_⟩
  unfold extraDensity
  rw [integral_const_mul, he]

end Thermal.Stability.Rate
