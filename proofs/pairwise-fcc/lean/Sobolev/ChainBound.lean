/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Chain argument for finite covers of connected sets

If finitely many open sets `U i`, `i ∈ t`, cover a preconnected set `Ω` and each meets `Ω`, and
`edist (α i) (α j) ≤ δ` whenever `U i ∩ U j ∩ Ω ≠ ∅`, then `edist (α i) (α j) ≤ #t * δ` for all
`i, j ∈ t` (chain of overlapping sets of length `≤ #t`). Used in the proof of Theorem 5.5 of
Conti-Zwicknagl (weighted Poincaré inequality).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open Set
open scoped ENNReal

namespace Sobolev

theorem chain_bound {X : Type*} [TopologicalSpace X] {Ω : Set X} (hΩ : IsPreconnected Ω)
    {ι : Type*} (t : Finset ι) (U : ι → Set X) (hU : ∀ i ∈ t, IsOpen (U i))
    (hcov : Ω ⊆ ⋃ i ∈ t, U i) (hmeet : ∀ i ∈ t, (U i ∩ Ω).Nonempty)
    {Y : Type*} [PseudoEMetricSpace Y] (α : ι → Y) {δ : ℝ≥0∞}
    (hδ : ∀ i ∈ t, ∀ j ∈ t, (U i ∩ U j ∩ Ω).Nonempty → edist (α i) (α j) ≤ δ) :
    ∀ i ∈ t, ∀ j ∈ t, edist (α i) (α j) ≤ t.card * δ := by
  -- overlap graph on the index set
  let G : SimpleGraph t := SimpleGraph.fromRel fun a b => (U a ∩ U b ∩ Ω).Nonempty
  have hadj : ∀ a b : t, G.Adj a b → edist (α a) (α b) ≤ δ := by
    rintro a b ⟨-, h | h⟩
    · exact hδ a a.2 b b.2 h
    · rw [edist_comm]; exact hδ b b.2 a a.2 h
  have hwalk : ∀ {a b : t} (p : G.Walk a b), edist (α a) (α b) ≤ p.length * δ := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c h p ih =>
      calc edist (α a) (α c) ≤ edist (α a) (α b) + edist (α b) (α c) := edist_triangle _ _ _
        _ ≤ δ + p.length * δ := add_le_add (hadj _ _ h) ih
        _ = (p.cons h).length * δ := by simp [add_mul, add_comm]
  have hreach : ∀ a b : t, G.Reachable a b := by
    intro a b
    by_contra hb
    obtain ⟨x, hxΩ, hxu, hxv⟩ := hΩ (⋃ c ∈ {c | G.Reachable a c}, U c)
      (⋃ c ∈ {c | ¬ G.Reachable a c}, U c)
      (isOpen_biUnion fun c _ => hU c c.2) (isOpen_biUnion fun c _ => hU c c.2)
      (fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
        by_cases h : G.Reachable a ⟨i, hi⟩
        · exact Or.inl (mem_biUnion h hxi)
        · exact Or.inr (mem_biUnion h hxi))
      (let ⟨y, hy, hyΩ⟩ := hmeet a a.2; ⟨y, hyΩ, mem_biUnion (SimpleGraph.Reachable.refl a) hy⟩)
      (let ⟨y, hy, hyΩ⟩ := hmeet b b.2; ⟨y, hyΩ, mem_biUnion hb hy⟩)
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxu
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxv
    refine hd ?_
    by_cases hcd : c = d
    · exact hcd ▸ hc
    · exact hc.trans (SimpleGraph.Adj.reachable ⟨hcd, Or.inl ⟨x, ⟨hxc, hxd⟩, hxΩ⟩⟩)
  intro i hi j hj
  obtain ⟨p, hp⟩ := (hreach ⟨i, hi⟩ ⟨j, hj⟩).exists_isPath
  calc edist (α i) (α j) ≤ p.length * δ := hwalk p
    _ ≤ t.card * δ := by
      gcongr
      have := hp.length_lt
      simp only [Fintype.card_coe] at this
      exact_mod_cast this.le

end Sobolev
