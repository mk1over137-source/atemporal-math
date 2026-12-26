/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientEmbedCircle
import AmbientOrdinary
import AmbientCoordinates

/-! # Parametrizing the two-edge arcs of a join polygon

Use the section where the first coordinates in the two planes sum to one.
Each arc goes from binding vertex i to page vertex i, then to binding vertex
i+1. On the half-open arc, only the initial endpoint can have zero page
weight. All other points determine their page uniquely. -/

namespace PetalAmbient
open Topology PetalGrid PetalArc PetalCyclic Finset
noncomputable section

variable {m : ℕ} (r q : Fin (m+1) → ℕ)

private def segment (a p : ℕ) (s : ℝ) : Space :=
  ((1-s) • dir a, s • dir p)

private theorem segment_cont (a p : ℕ) : Continuous (segment a p) := by
  unfold segment
  fun_prop

private def walk : C(Fin (m+1) × unitInterval, Space) where
  toFun x := if 2*x.2.val ≤ 1 then segment (r x.1) (q x.1) (2*x.2.val)
    else segment (r (x.1+1)) (q x.1) (2-2*x.2.val)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    refine Continuous.if_le ?_ ?_ ?_ continuous_const ?_
    · exact (segment_cont (r i) (q i)).comp (show Continuous (fun t : unitInterval => 2*t.val)
        by fun_prop)
    · exact (segment_cont (r (i+1)) (q i)).comp
        (show Continuous (fun t : unitInterval => 2-2*t.val) by fun_prop)
    · fun_prop
    intro t h
    change 2*t.val = 1 at h
    change segment (r i) (q i) (2*t.val) = segment (r (i+1)) (q i) (2-2*t.val)
    rw [h, show (2:ℝ)-1 = 1 by norm_num]
    simp [segment]

private theorem walk_end (i : Fin (m+1)) : walk r q (i,1) = walk r q (i+1,0) := by
  norm_num [walk, segment]

private theorem full_next (hm : m ≠ 0) (i : Fin (m+1)) : Next univ i (i+1) := by
  have hv := Fin.val_add_one i
  have hi : i = Fin.last m ↔ i.val = m := by simp [Fin.ext_iff]
  refine ⟨mem_univ _, mem_univ _, ?_, fun z _ hz => ?_⟩
  · intro e
    have he := congrArg Fin.val e
    split at hv <;> omega
  · unfold turn at hz
    split at hv <;> omega

private theorem segment_eq {a b p v : ℕ} {s t : ℝ} (h : segment a p s = segment b v t) :
    s = t ∧ (s = 1 ∨ a = b) ∧ (s = 0 ∨ p = v) := by
  simp only [segment, dir, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h
  obtain ⟨⟨_, ha⟩, rfl, hp⟩ := h
  refine ⟨rfl, or_iff_not_imp_left.mpr (fun hs => ?_), or_iff_not_imp_left.mpr
    (fun hs => ?_)⟩
  · exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hs)) ha
  · exact_mod_cast mul_left_cancel₀ hs hp

private theorem walk_left (i : Fin (m+1)) (t : unitInterval) (ht : 2*t.val ≤ 1) :
    walk r q (i,t) = segment (r i) (q i) (2*t.val) :=
  ite_eq_left ht

private theorem walk_right (i : Fin (m+1)) (t : unitInterval) (ht : 1 ≤ 2*t.val) :
    walk r q (i,t) = segment (r (i+1)) (q i) (2-2*t.val) := by
  rcases ht.eq_or_lt with h | h
  · rw [walk_left r q i t h.symm.le, ← h, show (2:ℝ)-1 = 1 by norm_num]
    simp [segment]
  · exact ite_eq_right h.not_ge

variable {r q}

private theorem mixed_ne {i j : Fin (m+1)} {s t : unitInterval}
    (hne : q i = q j → r i ≠ r (j+1)) (ht : 1 < 2*t.val) (ht' : t.val < 1) :
    segment (r i) (q i) (2*s.val) ≠ segment (r (j+1)) (q j) (2-2*t.val) := by
  intro h
  obtain ⟨e, ha, hp⟩ := segment_eq h
  exact hne (hp.resolve_left (by linarith)) (ha.resolve_left (by linarith))

private theorem walk_inj (hm : m ≠ 0) (hr : Function.Injective r) (hq : Function.Injective q)
    (x y : Fin (m+1) × unitInterval) (hx : x.2.val < 1) (hy : y.2.val < 1)
    (h : walk r q x = walk r q y) : x = y := by
  have hne {i j} (e : q i = q j) : r i ≠ r (j+1) := by
    rw [hq e]
    exact hr.ne (full_next hm j).2.2.1
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  change s.val < 1 at hx
  change t.val < 1 at hy
  rcases le_or_gt (2*s.val) 1 with hs | hs <;>
    rcases le_or_gt (2*t.val) 1 with ht | ht
  · rw [walk_left r q i s hs, walk_left r q j t ht] at h
    obtain ⟨e, ha, hp⟩ := segment_eq h
    refine Prod.ext ?_ (Subtype.ext (show s.val = t.val by linarith))
    rcases ha with he | he
    · exact hq (hp.resolve_left (by linarith))
    · exact hr he
  · rw [walk_left r q i s hs, walk_right r q j t ht.le] at h
    exact (mixed_ne hne ht hy h).elim
  · rw [walk_right r q i s hs.le, walk_left r q j t ht] at h
    exact (mixed_ne hne hs hx h.symm).elim
  · rw [walk_right r q i s hs.le, walk_right r q j t ht.le] at h
    obtain ⟨e, _, hp⟩ := segment_eq h
    exact Prod.ext (hq (hp.resolve_left (by linarith)))
      (Subtype.ext (show s.val = t.val by linarith))

/-- Section of the join cone on which the two radial weights sum to one. -/
def sectionOne (E : Set (ℕ × ℕ)) : Set Space :=
  {z | z ∈ carrier E ∧ z.1.1 + z.2.1 = 1}

private theorem segment_mem {a p : ℕ} {E : Set (ℕ × ℕ)} {s : ℝ}
    (he : (a,p) ∈ E) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : segment a p s ∈ sectionOne E := by
  refine ⟨⟨a, p, he, 1-s, s, sub_nonneg.mpr h₁, h₀, rfl⟩, ?_⟩
  simp [segment, dir]

private theorem walk_range (r q : Fin (m+1) → ℕ) :
    Set.range (walk r q) = sectionOne (polygon r q univ) := by
  have next (i : Fin (m+1)) : i+1 = i ∨ Next univ i (i+1) := by
    by_cases hm : m = 0
    · subst m
      exact .inl (Fin.ext (by omega))
    exact .inr (full_next hm i)
  ext z
  constructor
  · rintro ⟨⟨i,t⟩, rfl⟩
    rcases le_total (2*t.val) 1 with ht | ht
    · rw [walk_left r q i t ht]
      exact segment_mem ⟨i, mem_univ _, i, mem_univ _, .inl rfl, rfl⟩
        (by linarith [t.property.1]) ht
    · rw [walk_right r q i t ht]
      exact segment_mem ⟨i+1, mem_univ _, i, mem_univ _, next i, rfl⟩
        (by linarith [t.property.2]) (by linarith)
  · rintro ⟨⟨_,_,⟨i,_,j,_,h,e⟩,u,s,hu,hs,rfl⟩,hsum⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [dir, Prod.smul_mk, smul_eq_mul, mul_one] at hsum
    have he : u = 1-s := by linarith
    subst u
    rcases h with rfl | h
    · let t : unitInterval := ⟨s/2, by constructor <;> linarith⟩
      refine ⟨(i,t), ?_⟩
      have he : 2*t.val = s := by change 2*(s/2) = s; ring
      rw [walk_left r q i t (by linarith), he]
      rfl
    · have hm : m ≠ 0 := by
        rintro rfl
        exact h.2.2.1 (Fin.ext (by omega))
      have he := succ_unique h (full_next hm j)
      subst i
      let t : unitInterval := ⟨1-s/2, by constructor <;> linarith⟩
      refine ⟨(j,t), ?_⟩
      have he : 2-2*t.val = s := by change 2-2*(1-s/2) = s; ring
      rw [walk_right r q j t (by linarith), he]
      rfl

/-- The affine section is an embedded circle for any two injective labellings
of the binding and pages with at least two vertices on each side. -/
theorem polygon_section_embedding (hm : m ≠ 0) (hr : Function.Injective r)
    (hq : Function.Injective q) :
    ∃ g : Circle → Space, IsEmbedding g ∧ Set.range g = sectionOne (polygon r q univ) := by
  rw [← walk_range]
  exact circle_of_arcs (walk_end r q) (walk_inj hm hr hq)

end
end PetalAmbient
