module

public import FccCharts

/-! P26. Finite averaging after the edge coefficients have been pulled back to one support. -/

public section

namespace Fcc

/-- Averaging representations on the same edge set preserves the variation identity,
the total absolute mass bound and the bound on each individual coefficient. -/
theorem meanRepresentation (G : Finset OrthogonalMap) (hG : G.Nonempty) (v : Point)
    (E : Finset Edge) (c : OrthogonalMap → Edge → ℝ) (C : ℝ)
    (hrep : ∀ R ∈ G, represents v E (c R))
    (hmass : ∀ R ∈ G, (∑ e ∈ E, |c R e|) ≤ C * ‖v‖)
    (hbound : ∀ R ∈ G, ∀ e ∈ E, |c R e| ≤ C) :
    let d := fun e => (∑ R ∈ G, c R e) / (G.card : ℝ)
    represents v E d ∧ (∑ e ∈ E, |d e|) ≤ C * ‖v‖ ∧ ∀ e ∈ E, |d e| ≤ C := by
  have hcard : 0 < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  have mean_le (f : OrthogonalMap → ℝ) (B : ℝ) (h : ∀ R ∈ G, f R ≤ B) :
      (∑ R ∈ G, f R) / (G.card : ℝ) ≤ B := by
    rw [div_le_iff₀ hcard, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul G f B h
  have triangle (e : Edge) :
      |(∑ R ∈ G, c R e) / (G.card : ℝ)| ≤ (∑ R ∈ G, |c R e|) / (G.card : ℝ) := by
    rw [abs_div, abs_of_pos hcard]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard.le
  refine ⟨?_, ?_, ?_⟩
  · intro w
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm,
      Finset.sum_congr rfl (fun R hR => (hrep R hR w).symm),
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
  · refine (Finset.sum_le_sum (s := E) (fun e _ => triangle e)).trans ?_
    rw [← Finset.sum_div, Finset.sum_comm]
    exact mean_le _ _ hmass
  · intro e he
    exact (triangle e).trans (mean_le _ _ (fun R hR => hbound R hR e he))

end Fcc
