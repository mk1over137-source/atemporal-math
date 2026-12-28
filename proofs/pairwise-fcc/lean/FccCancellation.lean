module

public import FccShellProof

/-! P36. Subtract the unit shell from the stress sum and sum the contact support inequality. -/

public section

namespace Fcc

/-- Every nonzero FCC vector has length at least one. -/
theorem norm_vec_ge_one (v : Vec) : 1 ≤ ‖v.val‖ := by
  obtain ⟨n, hn⟩ := norm_sq_nat v.val v.property.1
  have hp : 0 < (n : ℝ) := hn ▸ sq_pos_of_pos (norm_pos_iff.mpr v.property.2)
  have hn' : 0 < n := by exact_mod_cast hp
  rw [← one_le_sq_iff₀ (norm_nonneg _), hn]
  exact_mod_cast Nat.succ_le_of_lt hn'

/-- A constant weight on the unit shell counts both orientations. -/
theorem hasSum_unitShell (p : ℝ) :
    HasSum (fun v : Vec => if ‖v.val‖ = 1 then p else 0) (12 * p) := by
  let S := {v : Vec | ‖v.val‖ = 1}
  have hi : Subtype.val '' S = {v ∈ lattice | ‖v‖ = 1} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property.1, hx⟩
    · rintro ⟨hv, he⟩
      have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
      exact ⟨⟨v, hv, hv0⟩, he, rfl⟩
  have hf : S.Finite := Set.Finite.of_finite_image
    (hi.symm ▸ shell_finite 1) Subtype.val_injective.injOn
  have hc : hf.toFinset.card = 12 := by
    rw [← Set.ncard_eq_toFinset_card S hf,
      ← Set.ncard_image_of_injective S Subtype.val_injective, hi]
    exact shellCount.2.2.1
  have hc' : (∑ v ∈ hf.toFinset, if ‖v.val‖ = 1 then p else 0) = 12 * p := by
    calc
      _ = ∑ _v ∈ hf.toFinset, p := Finset.sum_congr rfl fun _ hv =>
        ite_eq_left (hf.mem_toFinset.mp hv)
      _ = _ := by simp [hc, nsmul_eq_mul]
  rw [← hc']
  exact hasSum_sum_of_ne_finset_zero fun _ hv => ite_eq_right (mt hf.mem_toFinset.mpr hv)

private theorem outside_slope (V : ℝ → ℝ)
    (hs : HasSum (fun v : Vec => ‖v.val‖ * deriv V ‖v.val‖) 0) :
    HasSum (fun v : Vec => if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      (-2 * deriv V 1) := by
  have h := (hs.sub (hasSum_unitShell (deriv V 1))).div_const 6
  rw [show (0 - 12 * deriv V 1) / 6 = -2 * deriv V 1 by ring] at h
  apply h.congr_fun
  intro v
  rcases (norm_vec_ge_one v).eq_or_lt with he | ht
  · simp [← he]
  · simp [ht, ht.ne']

private theorem contact_bound (κ α : ℝ) (V : ℝ → ℝ)
    (hw : ∀ t : ℝ, |t| ≤ α → -1 + deriv V 1 * t + κ * t ^ 2 ≤ V (1 + t))
    (X : Finset Point) (hX : separated α X) :
    missing α X + deriv V 1 * (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1)) +
        2 * κ * strain α X ≤
      12 * (X.card : ℝ) + (∑ x ∈ X, ∑ y ∈ contacts α X x, V (dist x y)) := by
  have h : (∑ x ∈ X, ∑ y ∈ contacts α X x,
      (-1 + deriv V 1 * (dist x y - 1) + κ * (dist x y - 1) ^ 2)) ≤
      ∑ x ∈ X, ∑ y ∈ contacts α X x, V (dist x y) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hy', hne, hdist⟩ := Finset.mem_filter.mp hy
    have hs := hX x hx y hy' hne.symm
    have ht : |dist x y - 1| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [add_sub_cancel] using hw _ ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_neg_one, Finset.sum_neg_distrib] at h
  rw [missing, strain, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- P36. The unit-shell derivative cancels the noncontact slope and contacts have quadratic cost. -/
theorem cancellation : cancellationClaim := by
  intro κ α _ _ _ V hV
  obtain ⟨_, _, _, _, _, hw, _, _, _, hs⟩ := hV
  exact ⟨outside_slope V hs, contact_bound κ α V hw⟩

end Fcc
