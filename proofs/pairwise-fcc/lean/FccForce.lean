module

public import FccTransmit

/-! P33 and P36. Boundary losses in the linear term cost five inverse powers. -/

public section

open scoped Classical

namespace Fcc

/-- Actual linear term less its infinite-lattice value, per displacement. -/
@[expose] noncomputable def slopeLoss (V : ℝ → ℝ) (α L : ℝ) (X : Finset Point)
    (E : Point → Finset Edge) (c : Point → Edge → ℝ) (u : Point → Point → Point)
    (v : Point) : ℝ :=
  deriv V ‖v‖ * (∑ x ∈ X, linearTerm α L X E c u x v) -
    ‖v‖ * deriv V ‖v‖ / 6 * ∑ e ∈ actualEdges α X, contactChange e

private theorem shell_loss_eq {α L B : ℝ} {X : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {u : Point → Point → Point} (hf : family B E c)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    (V : ℝ → ℝ) (r : ℝ) (S : Finset Point)
    (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r}) :
    (∑ v ∈ S, slopeLoss V α L X E c u v) =
      deriv V r * ∑ e ∈ actualEdges α X,
        (received α L X E c u S e - S.card * r / 6) * contactChange e := by
  have hsub : ↑S ⊆ lattice := fun v hv => ((Set.ext_iff.mp hS v).mp hv).1
  have hn (v : Point) (hv : v ∈ S) : ‖v‖ = r := ((Set.ext_iff.mp hS v).mp hv).2
  simp only [slopeLoss]
  rw [Finset.sum_sub_distrib]
  have h₁ (v : Point) (hv : v ∈ S) :
      deriv V ‖v‖ * (∑ x ∈ X, linearTerm α L X E c u x v) =
      deriv V r * (∑ x ∈ X, linearTerm α L X E c u x v) := by rw [hn v hv]
  have h₂ (v : Point) (hv : v ∈ S) :
      ‖v‖ * deriv V ‖v‖ / 6 * (∑ e ∈ actualEdges α X, contactChange e) =
      r * deriv V r / 6 * (∑ e ∈ actualEdges α X, contactChange e) := by rw [hn v hv]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, ← Finset.mul_sum,
    linear_shell hf hu S hsub, Finset.sum_const, nsmul_eq_mul]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  ring

private theorem scale_shell {p B K s α r b d : ℝ} (hα : 0 < α) (hr : 1 < r)
    (hd : 0 ≤ d)
    (hp : |p| ≤ K * (r ^ 9)⁻¹) (he : d ≤ B * s * r ^ 4 * b) :
    |p| * (d * α) ≤ s * (K * B * α * b * (r ^ 5)⁻¹) := by
  have hpos : 0 < r := by linarith
  calc
    _ ≤ K * (r ^ 9)⁻¹ * (B * s * r ^ 4 * b * α) :=
      mul_le_mul hp (mul_le_mul_of_nonneg_right he hα.le) (by positivity)
        ((abs_nonneg _).trans hp)
    _ = _ := by field_simp

/-- The discrepancy bound times the contact error and the slope on one shell. -/
theorem shellLoss {α L B K r : ℝ} {X : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {u : Point → Point → Point} (hf : family B E c)
    (hα : 0 < α) (hs : separated α X)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    (hb : shellBalance α L B X E c u) (V : ℝ → ℝ) (hr : 1 < r)
    (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    (hp : |deriv V r| ≤ K * (r ^ 9)⁻¹) :
    |∑ v ∈ S, slopeLoss V α L X E c u v| ≤
      S.card * (K * B * α * (bad α L X).card * (r ^ 5)⁻¹) := by
  rw [shell_loss_eq hf hu V r S hS, abs_mul]
  have hm := (hb r S hr hS).2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (scale_shell hα hr
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) hp hm)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_change hs _ he) (abs_nonneg _)

end Fcc
