/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.Packet

/-!
# Disjoint translated copies and their interactions
-/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Thermal.Packet

variable {n : ℕ} {f g : ℝ → ℝ}

private theorem translate (h : UnitLaw f) (a : ℝ) :
    let p := fun x => f (x + a)
    UnitLaw p ∧ energy p p = energy f f ∧ entropy p = entropy f := by
  have hc : cross (fun x => f (x + a)) (fun x => f (x + a)) =
      fun z => cross f f (z + (a,a)) := by
    ext z
    simp [cross]
  refine ⟨⟨h.meas.comp (measurable_id.add_const _), fun _ => h.pos _, ?_,
    h.ent.comp_add_right a, ?_, h.compact.comp_homeomorph (Homeomorph.addRight a)⟩, ?_, ?_⟩
  · exact (integral_add_right_eq_self f a).trans h.mass
  · rw [hc]
    exact h.diag.comp_add_right _
  · dsimp only [energy]
    rw [hc, integral_add_right_eq_self]
  · exact integral_add_right_eq_self (fun x => f x * log (f x)) a

private theorem apart (h : UnitLaw f) (k : UnitLaw g)
    (hd : Disjoint (tsupport f) (tsupport g)) : Integrable (cross f g) := by
  let S := tsupport f ×ˢ tsupport g
  have hc : IsCompact S := h.compact.isCompact.prod k.compact.isCompact
  have hl : ContinuousOn (fun z : ℝ × ℝ => -log |z.1 - z.2|) S := by
    refine ContinuousOn.neg (ContinuousOn.log (by fun_prop) ?_)
    intro z hz
    exact abs_ne_zero.mpr (sub_ne_zero.mpr fun he =>
      Set.disjoint_left.mp hd hz.1 (he.symm ▸ hz.2))
  have hi : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) := h.int.mul_prod k.int
  have ht := (hi.integrableOn.mul_continuousOn hl hc).integrable_indicator hc.measurableSet
  refine ht.congr (ae_of_all _ fun z => ?_)
  by_cases hx : f z.1 = 0
  · simp [hx, cross, Set.indicator]
  by_cases hy : g z.2 = 0
  · simp [hy, cross, Set.indicator]
  exact indicator_of_mem (show z ∈ S from
    ⟨subset_tsupport f hx, subset_tsupport g hy⟩) _

private theorem separation {R : ℝ} (hR : tsupport f ⊆ Metric.closedBall 0 R)
    {i j : Fin n} (hij : i < j) :
    Disjoint (tsupport fun x => f (x + (i : ℝ) * (2 * R + 1)))
      (tsupport fun x => f (x + (j : ℝ) * (2 * R + 1))) := by
  have bound (k : Fin n) {x : ℝ}
      (hx : x ∈ tsupport fun y => f (y + (k : ℝ) * (2 * R + 1))) :
      |x + (k : ℝ) * (2 * R + 1)| ≤ R := by
    let e := Homeomorph.addRight ((k : ℝ) * (2 * R + 1))
    change x ∈ tsupport (f ∘ e) at hx
    rw [tsupport_comp_eq_preimage] at hx
    simpa [Real.dist_eq, e] using Metric.mem_closedBall.mp (hR hx)
  refine Set.disjoint_left.mpr fun {x} hx hy => ?_
  have ha := bound i hx
  have hb := bound j hy
  have hpos := (abs_nonneg _).trans ha
  have hji : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2, mul_le_mul_of_nonneg_right hji hpos]

/-- Separate translates so that even their closed supports are disjoint. -/
theorem copies (n : ℕ) (h : UnitLaw f) :
    ∃ p : Fin n → ℝ → ℝ, (∀ i, UnitLaw (p i)) ∧
      (∀ i j, Integrable (cross (p i) (p j))) ∧
      (∀ i j, i ≠ j → ∀ x, p i x ≠ 0 → p j x = 0) ∧
      (∀ i, energy (p i) (p i) = energy f f) ∧ (∀ i, entropy (p i) = entropy f) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    h.compact.isCompact.isBounded
  let a := fun i : Fin n => (i : ℝ) * (2 * R + 1)
  let p := fun (i : Fin n) x => f (x + a i)
  have hd (i j : Fin n) (hij : i ≠ j) : Disjoint (tsupport (p i)) (tsupport (p j)) :=
    (lt_or_gt_of_ne hij).elim (separation hR) fun h' => (separation hR h').symm
  have hp (i) : UnitLaw (p i) := (translate h (a i)).1
  refine ⟨p, hp, ?_, ?_, fun i => (translate h (a i)).2.1, fun i => (translate h (a i)).2.2⟩
  · intro i j
    by_cases he : i = j
    · subst j
      exact (hp i).diag
    exact apart (hp i) (hp j) (hd i j he)
  · exact fun i j hij x hx => by
      by_contra hy
      exact Set.disjoint_left.mp (hd i j hij) (subset_tsupport _ hx) (subset_tsupport _ hy)

end Thermal.Packet
