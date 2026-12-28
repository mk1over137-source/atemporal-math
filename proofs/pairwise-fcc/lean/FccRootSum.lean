module

public import FccEmit
public import FccRetained

/-! P32. Finite support on both sides of a chart. -/

public section

open scoped Classical

namespace Fcc

/-- Reindex through a partial bijection containing both supports. -/
theorem sumAcrossPatch {X : Finset Point} {w : Point → Point} {r a : ℝ}
    {f : lattice → ℝ} {g : Point → ℝ} (hr : 1 < r) (hf : HasSum f a)
    (hzero : ∀ z : lattice, f z ≠ 0 → ‖z.val‖ ≤ 6 * r)
    (hm : ∀ z ∈ lattice, ‖z‖ ≤ 6 * r → w z ∈ X)
    (hi : Set.InjOn w (Metric.ball 0 (40 * r)))
    (hcover : ∀ x ∈ X, g x ≠ 0 → ∃ z ∈ lattice, ‖z‖ ≤ 6 * r ∧ w z = x)
    (he : ∀ z : lattice, ‖z.val‖ ≤ 6 * r → g (w z.val) = f z) :
    (∑ x ∈ X, g x) = a := by
  obtain ⟨_, _, hpack⟩ := packingProof.1
  have hfin := (hpack lattice latticeSpaced 0 (6 * r) (by linarith)).1
  have hpre := hfin.preimage (Subtype.val_injective (p := fun z => z ∈ lattice)).injOn
  let S := hpre.toFinset
  have hs (z : lattice) : z ∈ S ↔ ‖z.val‖ ≤ 6 * r := by
    simp [S, Metric.mem_closedBall]
  have hb (z : lattice) (hz : z ∈ S) : z.val ∈ Metric.ball (0 : Point) (40 * r) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [(hs z).mp hz]
  have hz : ∀ z ∉ S, f z = 0 :=
    fun z h => by_contra fun hn => h ((hs z).mpr (hzero z hn))
  rw [hf.unique (hasSum_sum_of_ne_finset_zero hz)]
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => w z.val) ?_ ?_ ?_ ?_
  · exact fun z h _ => hm _ z.property ((hs z).mp h)
  · exact fun z h _ t h' _ ht => Subtype.ext (hi (hb z h) (hb t h') ht)
  · intro x hx hn
    obtain ⟨z, hl, hzr, rfl⟩ := hcover x hx hn
    exact ⟨⟨z, hl⟩, (hs _).mpr hzr, (he ⟨z, hl⟩ hzr) ▸ hn, rfl⟩
  exact fun z h _ => (he z ((hs z).mp h)).symm

/-- A reference root contributing to an edge based at zero lies close to zero. -/
theorem idealRootNear {B r : ℝ} {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    {d : Point} (hf : family B E c) (hr : 1 < r)
    (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    (z : lattice) (hne : ∑ v ∈ S, emitted E c (fun t => z.val + t) v s(0, d) ≠ 0) :
    ‖z.val‖ ≤ 6 * r := by
  obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hl, hr'⟩ := (Set.ext_iff.mp hS v).mp hv
  obtain ⟨e, he, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : Sym2.map (fun t => z.val + t) e = s(0, d) :=
    by_contra fun ht => hn (ite_eq_right ht)
  obtain ⟨p, hp, hzero⟩ := Sym2.mem_map.mp
    (show (0 : Point) ∈ Sym2.map (fun t => z.val + t) e by simp [heq])
  have hv' : 1 < ‖v‖ := by rwa [hr']
  have ht := nearSegment_norm hv'.le ((hf v hl hv').1 e he).2.1 hp
  rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
  linarith

end Fcc
