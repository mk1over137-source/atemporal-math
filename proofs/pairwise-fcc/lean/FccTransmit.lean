module

public import FccChanges

/-! P30–P36. Gather the linear cost first at physical edges and then by shell. -/

public section

open scoped Classical

namespace Fcc

/-- A retained template edge maps to a physical contact. -/
theorem mapsToEdge {α T C : ℝ} {X : Finset Point} {x v : Point} {u : Point → Point}
    {e : Edge} (hu : chart α T C X x u) (hr : 1 < ‖v‖) (ht : 40 * ‖v‖ ≤ T)
    (he : unitBond e) (hs : nearSegment v e) : Sym2.map u e ∈ actualEdges α X := by
  obtain ⟨i, hi, j, hj, hd, rfl⟩ := he
  have hi' := nearSegment_norm hr.le hs (show i ∈ s(i,j) by simp)
  have hj' := nearSegment_norm hr.le hs (show j ∈ s(i,j) by simp)
  have hm : i ∈ latticePatch (6 * T + 2) :=
    ⟨hi, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hn : j ∈ latticePatch (6 * T + 2) :=
    ⟨hj, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hc := hu.2.1.2.1 i hm j ⟨⟨hj, by rwa [dist_eq_norm]⟩, hn⟩
  obtain ⟨hjX, hne, hlen⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_image.mpr ⟨(u i, u j), Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨hu.2.1.1 hm, hjX, hne.symm⟩, hlen⟩, rfl⟩

/-- Reconstruction in the receiving-edge order. No source edge is lost. -/
theorem emit_sum {α : ℝ} {X : Finset Point} (E : Point → Finset Edge) (c : Point → Edge → ℝ)
    (v : Point) (u : Point → Point)
    (hm : ∀ f ∈ E v, Sym2.map u f ∈ actualEdges α X) :
    (∑ f ∈ E v, c v f * (edgeLength u f - 1)) =
      ∑ e ∈ actualEdges α X, emitted E c u v e * contactChange e := by
  unfold emitted
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left (hm f hf)]
  congr 2
  induction f using Sym2.inductionOn
  simp only [Sym2.map_mk, pairLength, change_pair, dist_comm]

/-- Retained linear contribution before multiplication by the potential slope. -/
@[expose] noncomputable def linearTerm (α L : ℝ) (X : Finset Point)
    (E : Point → Finset Edge) (c : Point → Edge → ℝ) (u : Point → Point → Point)
    (x v : Point) : ℝ :=
  if retained α L X x v then
    ∑ f ∈ E v, c v f * (edgeLength (u x) f - 1) else 0

private theorem linear_row {α L B : ℝ} {X : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {u : Point → Point → Point} (hf : family B E c)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    {x v : Point} (hx : x ∈ X) (hv : v ∈ lattice) :
    linearTerm α L X E c u x v =
      ∑ e ∈ actualEdges α X,
        (if retained α L X x v then emitted E c (u x) v e else 0) * contactChange e := by
  by_cases h : retained α L X x v
  · simp only [linearTerm, ite_eq_left h]
    refine emit_sum E c v _ ?_
    intro f he
    obtain ⟨hf', hs, -⟩ := (hf v hv h.2.1).1 f he
    exact mapsToEdge (hu x hx h.1) h.2.1 (by linarith [h.2.2]) hf' hs
  · simp [linearTerm, h]

/-- Sum over all roots and all vectors in the shell, including the two orientations. -/
theorem linear_shell {α L B : ℝ} {X : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {u : Point → Point → Point} (hf : family B E c)
    (hu : ∀ x ∈ X, 2 ≤ chartRadius α L X x → chart α (40 * chartRadius α L X x) B X x (u x))
    (S : Finset Point) (hS : (S : Set Point) ⊆ lattice) :
    (∑ v ∈ S, ∑ x ∈ X, linearTerm α L X E c u x v) =
      ∑ e ∈ actualEdges α X, received α L X E c u S e * contactChange e := by
  unfold received
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := actualEdges α X)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm (s := actualEdges α X)]
  exact Finset.sum_congr rfl fun v hv => linear_row hf hu hx (hS hv)

end Fcc
