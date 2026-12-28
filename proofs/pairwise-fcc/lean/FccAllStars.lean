import FccFindHexagon
import FccContactEstimate

/-! Every separated shell with a strict gap and at least four contacts per vertex
is the cubic or the hexagonal star. Only the open covering estimate remains for
the all-sites assertion. -/
namespace Fcc.Goel

theorem shellClassProof : shellClass := by
  intro S hc hu hg hd
  have hf := Set.finite_of_ncard_ne_zero (show S.ncard ≠ 0 by rw [hc]; decide)
  have hs : S.Pairwise fun p q => 1 ≤ dist p q := by
    intro p hp q hq hne
    have he := norm_sub_sq_real p q
    rw [← dist_eq_norm, hu p hp, hu q hq] at he
    rcases hg hp hq hne with e | e <;> nlinarith only [dist_nonneg (x := p) (y := q), he, e]
  apply hexCompletes hc hu hs
  apply findHexagon hc hu hg
  intro v hv
  obtain ⟨u, hi, hn⟩ := hd v hv
  have hsub : Set.range u ⊆ {w ∈ S | inner ℝ w v = 1/2} := by
    rintro _ ⟨i,rfl⟩
    exact hn i
  have h := Set.ncard_le_ncard hsub (hf.subset fun w hw => hw.1)
  rw [Set.ncard_range_of_injective hi, Nat.card_fin] at h
  exact h

theorem halesOfCover (h : shellCoverNear) : Hales12 :=
  halesOfShell countNearProof h shellClassProof

end Fcc.Goel

