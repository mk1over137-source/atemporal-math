module

public import FccShellSum
public import FccShellError
public import FccCentres

/-! P30. The last inequality in the stress statement from the local P29 bounds. -/

public section

open scoped Classical

namespace Fcc

/-- The chart distortion is measured relative to the undeformed bond length. -/
theorem chartRadiusError {α T B : ℝ} {X : Finset Point} {x v : Point}
    {u : Point → Point} (h : chart α T B X x u) (hv : ‖v‖ < T) :
    |dist (u v) x - ‖v‖| ≤ B * α * ‖v‖ := by
  have ht := lt_of_le_of_lt (norm_nonneg _) hv
  have hd := h.2.2.2.2.1 v (by simpa using hv) 0 (Metric.mem_ball_self ht)
  rwa [h.1, dist_zero_right] at hd

/-- A single estimate controls all finite selections of shells, even when the
cutoff differs from one root to the next. Its constants precede κ and L. -/
theorem retainedTaylor (hb : bondStrainClaim) (B : ℝ) (hB : 0 < B) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ (E : Point → Finset Edge) (c : Point → Edge → ℝ),
    family B E c → ∀ (α L : ℝ), 0 < α → α < min a (1 / 10) →
      ∀ X : Finset Point, separated α X → ∀ u : Point → Point → Point,
      (∀ x ∈ X, 2 ≤ chartRadius α L X x →
        chart α (40 * chartRadius α L X x) B X x (u x)) →
      ∀ (κ : ℝ) (V : ℝ → ℝ), admissible κ α V →
        ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
          (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then
            |bondError V E c (u x) x v| else 0) ≤ D * α ^ ((1 : ℝ) / 4) * strain α X := by
  obtain ⟨t, C, ht, hC, hlocal⟩ := hb B hB
  obtain ⟨K, hK, hp⟩ := shellSlope
  obtain ⟨M, hM, hsum⟩ := sumRetained
  refine ⟨min t ((1 / 40) / B), M * ((1024 + K) * C), by positivity, by positivity, ?_⟩
  intro E c hf α L hα ha X hsep u hu κ V hV S hS
  obtain ⟨hat, ha'⟩ := lt_min_iff.mp ha
  obtain ⟨ht', hsmall⟩ := lt_min_iff.mp hat
  have hs := spaced_of_separated ha' hsep
  rw [mul_assoc M]
  refine hsum X hs α _ (by positivity) _ ?_ S hS
  intro x hx v hv hn
  by_cases hr : retained α L X x v
  · rw [ite_eq_left hr]
    obtain ⟨hrx, hlen, hr'⟩ := hr
    have hch := hu x hx hrx
    obtain ⟨he, -, hrep, -⟩ := hf v hv hlen
    have hT : 40 * ‖v‖ ≤ 40 * chartRadius α L X x := by linarith
    obtain ⟨-, hl, hd⟩ := hlocal α _ hα ht' X x (u x) hsep hch v hv hlen hT (E v) (c v)
      hrep (by simpa only [Real.norm_eq_abs] using he)
    refine ⟨hlen, shellError hV hα ha' hv hlen hK (hp κ α hα ha' V hV v hv hlen)
      ?_ hl hd⟩
    refine (chartRadiusError hch (v := v) (by linarith)).trans ?_
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [(lt_div_iff₀ hB).mp hsmall]
  · exact (hn (ite_eq_right hr)).elim

end Fcc
