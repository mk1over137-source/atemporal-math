module

public import FccMove
public import FccIdeal
public import FccBoundary

/-! P32. Reindex a shell across one chart transition, allowing extra zero entries. -/

public section

open scoped Classical

namespace Fcc

private theorem edge_reflect {r : ℝ} {u w : Point → Point} {d z : Point}
    {R : OrthogonalMap} (hr : 1 < r) (hd : ‖d‖ = 1) (hz : ‖z‖ ≤ 6 * r)
    (hinj : Set.InjOn w (Metric.ball 0 (40 * r)))
    (hu : ∀ p ∈ lattice, ‖p‖ ≤ 3 * r → u p = w (z + R p))
    {e : Edge} (he : unitBond e) (hs : ∀ p ∈ e, ‖p‖ ≤ 3 * r) :
    Sym2.map (fun t => z + t) (Sym2.map R e) = s(0, d) ↔
      Sym2.map u e = s(w 0, w d) := by
  obtain ⟨i, hi, j, hj, _, rfl⟩ := he
  have hm (p : Point) (hp : p ∈ s(i, j)) : z + R p ∈ Metric.ball (0 : Point) (40 * r) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_add_le z (R p), R.norm_map p, hs p hp]
  have h0 : (0 : Point) ∈ Metric.ball (0 : Point) (40 * r) := Metric.mem_ball_self (by linarith)
  have hd' : d ∈ Metric.ball (0 : Point) (40 * r) := by
    rw [Metric.mem_ball, dist_zero_right, hd]
    linarith
  have hi' : i ∈ s(i, j) := Sym2.mem_iff.mpr (.inl rfl)
  have hj' : j ∈ s(i, j) := Sym2.mem_iff.mpr (.inr rfl)
  simp only [Sym2.map_mk, Sym2.eq_iff, hu i hi (hs i hi'), hu j hj (hs j hj'),
    hinj.eq_iff (hm i hi') h0, hinj.eq_iff (hm i hi') hd',
    hinj.eq_iff (hm j hj') h0, hinj.eq_iff (hm j hj') hd']

/-- At a matched root the two ordered shell sums agree for every unit target
based at the reference origin. -/
theorem emitted_transition {B r : ℝ} {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    {u w : Point → Point} {z d : Point} (hf : family B E c) (hr : 1 < r)
    (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    (hd : ‖d‖ = 1) (hz : ‖z‖ ≤ 6 * r) (hinj : Set.InjOn w (Metric.ball 0 (40 * r)))
    (R : OrthogonalMap) (hR : R '' lattice = lattice)
    (hu : ∀ p ∈ lattice, ‖p‖ ≤ 3 * r → u p = w (z + R p)) :
    (∑ v ∈ S, emitted E c u v s(w 0, w d)) =
      ∑ v ∈ S, emitted E c (fun t => z + t) v s(0, d) := by
  have hs (v : Point) : v ∈ S ↔ v ∈ lattice ∧ ‖v‖ = r := Set.ext_iff.mp hS v
  have hsub (v : Point) (hv : v ∈ S) : R v ∈ S :=
    (hs _).mpr ⟨hR.subset (Set.mem_image_of_mem R ((hs v).mp hv).1),
      (R.norm_map v).trans ((hs v).mp hv).2⟩
  have he : S.image R = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hsub)
    (Finset.card_image_of_injective S R.injective).ge
  refine Finset.sum_bij (fun v _ => R v) hsub (fun _ _ _ _ ht => R.injective ht) ?_ ?_
  · intro v hv
    rw [← he] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a, ha, rfl⟩
  intro v hv
  obtain ⟨hl, hv'⟩ := (hs v).mp hv
  have hlen : 1 < ‖v‖ := hv'.symm ▸ hr
  obtain ⟨hsupp, hz₁, -, -, -, heq⟩ := hf v hl hlen
  have hz₂ := (hf (R v) ((hs _).mp (hsub v hv)).1 (by rwa [R.norm_map])).2.1
  unfold emitted
  apply idealSupported R
  · intro e he'
    simp [hz₁ e he']
  · intro e he'
    simp [hz₂ e he']
  · intro e
    rw [heq R hR e]
    by_cases he' : e ∈ E v
    · obtain ⟨he₁, he₂, _⟩ := hsupp e he'
      have hiff := edge_reflect hr hd hz hinj hu he₁ (by
        rw [← hv']; exact fun _ hp => nearSegment_norm hlen.le he₂ hp)
      simp only [hiff]
    · simp [hz₁ e he']

end Fcc
