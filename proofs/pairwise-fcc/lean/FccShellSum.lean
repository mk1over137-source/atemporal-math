module

public import FccMultiplicity
public import FccSeries

/-! P30, P33. Summability after the multiplicity loss. -/

public section

open scoped Classical

namespace Fcc

/-- Uniform inverse-power bounds on arbitrary finite lists of nonzero lattice sites. -/
theorem finiteShellSums (n : ℕ) (hn : 3 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
      (∑ v ∈ S.filter (fun v => 1 < ‖v‖), (‖v‖ ^ n)⁻¹) ≤ K := by
  obtain ⟨K, hK, hk⟩ := packingProof.2 (n : ℝ) (by exact_mod_cast hn)
  refine ⟨K, hK, ?_⟩
  intro S hS
  let Z := S.filter fun v => 1 < ‖v‖
  let i : Z → {v : Point // v ∈ lattice ∧ 1 ≤ dist v 0} := fun v =>
    ⟨v.val, hS (Finset.mem_filter.mp v.property).1,
      by rw [dist_zero_right]; exact (Finset.mem_filter.mp v.property).2.le⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  obtain ⟨hs, ht⟩ := hk lattice latticeSpaced 0 1 le_rfl
  have h := (hs.sum_le_tsum (Z.attach.image i)
    (fun _ _ => Real.rpow_nonneg dist_nonneg _)).trans ht
  rw [Finset.sum_image hi.injOn, Real.one_rpow, mul_one] at h
  simp only [i, dist_zero_right, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at h
  rw [← Finset.sum_attach]
  exact h

/-- The sum over centres of the weighted local cost is of order r⁻⁶. -/
private theorem sumOneDirection {X : Finset Point} {α K D r : ℝ}
    (hK : 0 ≤ K) (hr : 1 < r) (f : Point → ℝ)
    (hf : ∀ x ∈ X, f x ≤ K * (r ^ 9)⁻¹ * localStrain α r X x)
    (hm : (∑ x ∈ X, localStrain α r X x) ≤ D * r ^ 3 * strain α X) :
    (∑ x ∈ X, f x) ≤ K * D * strain α X * (r ^ 6)⁻¹ := by
  have hp : 0 < r := zero_lt_one.trans hr
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K * (r ^ 9)⁻¹)).trans_eq ?_
  field_simp

/-- A cost dominated on retained bonds can be summed without a
uniform cutoff on the lengths. -/
theorem sumRetained :
    ∃ D : ℝ, 0 < D ∧ ∀ X : Finset Point, spaced X → ∀ α K : ℝ, 0 ≤ K →
      ∀ (f : Point → Point → ℝ), (∀ x ∈ X, ∀ v ∈ lattice, f x v ≠ 0 →
        1 < ‖v‖ ∧ f x v ≤ K * (‖v‖ ^ 9)⁻¹ * localStrain α ‖v‖ X x) →
      ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
        (∑ x ∈ X, ∑ v ∈ S, f x v) ≤ D * K * strain α X := by
  obtain ⟨B, hB, hb⟩ := finiteShellSums 6 (by decide)
  obtain ⟨C, hC, hc⟩ := localStrainSum
  refine ⟨C * B, by positivity, ?_⟩
  intro X hs α K hK f hf S hS
  have hq := strain_nonneg α X
  rw [Finset.sum_comm]
  have hcut : (∑ v ∈ S.filter (fun v => 1 < ‖v‖), ∑ x ∈ X, f x v) =
      ∑ v ∈ S, ∑ x ∈ X, f x v := by
    apply Finset.sum_filter_of_ne
    intro v hv hne
    by_contra hn
    exact hne (Finset.sum_eq_zero fun x hx => by
      by_contra he; exact hn (hf x hx v (hS hv) he).1)
  rw [← hcut]
  have hu := mul_le_mul_of_nonneg_left (hb S hS)
    (by positivity : 0 ≤ K * C * strain α X)
  rw [Finset.mul_sum] at hu
  refine le_trans (Finset.sum_le_sum ?_) (hu.trans_eq (by ring))
  intro v hv
  obtain ⟨hv', hr⟩ := Finset.mem_filter.mp hv
  refine sumOneDirection hK hr _ ?_ (hc X hs α _ hr.le)
  intro x hx
  by_cases he : f x v = 0
  · rw [he]
    exact mul_nonneg (by positivity) (strain_nonneg _ _)
  exact (hf x hx v (hS hv') he).2

end Fcc
