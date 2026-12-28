module

public import FccGrid

/-! P04. A seventh inverse power dominates both first moments away from the unit shell. -/

public section

namespace Fcc

/-- Unit nearest-neighbour distance implies the spacing required for packing. -/
theorem latticeSpaced : spaced lattice := by
  intro x hx y hy hne
  rw [dist_eq_norm]
  exact le_trans (by norm_num : (9 : ℝ) / 10 ≤ 1)
    (norm_vec_ge_one ⟨x - y, sub_mem_lattice hx hy, sub_ne_zero.mpr hne⟩)

private theorem seventhSummable (hp : packingClaim) :
    Summable (fun v : Vec => (‖v.val‖ ^ 7)⁻¹) := by
  obtain ⟨_, _, ht⟩ := hp.2 7 (by norm_num)
  let i : Vec → {x : Point // x ∈ lattice ∧ 1 ≤ dist x 0} :=
    fun v => ⟨v.val, v.property.1, by simpa using norm_vec_ge_one v⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hs := (ht lattice latticeSpaced 0 1 le_rfl).1.comp_injective hi
  simpa only [Function.comp_def, i, dist_zero_right, Real.rpow_neg (norm_nonneg _),
    Real.rpow_ofNat] using hs

private theorem outsideWell (v : Vec) (hv : 1 < ‖v.val‖) : 1 + 1 / 10 ≤ ‖v.val‖ := by
  obtain ⟨n, hn⟩ := norm_sq_nat v.val v.property.1
  have h : (1 : ℝ) < n := by nlinarith
  have hn' : (2 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (show 1 < n by exact_mod_cast h)
  nlinarith

private theorem radialBound {α A B r v d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : α ≤ A) (hr : 0 ≤ r)
    (hmid : r ≤ Real.sqrt (7 / 2) → |v| + |d| ≤ B)
    (hfar : Real.sqrt (7 / 2) ≤ r → |d| ≤ α * (r ^ 9)⁻¹ / 9 ∧ |v| ≤ α * (r ^ 8)⁻¹ / 72) :
    r * (|v| + |d|) ≤ (256 * B + A) * (r ^ 7)⁻¹ := by
  rcases hr.eq_or_lt with he | hr0
  · simp [← he]
  rw [le_mul_inv_iff₀ (by positivity), mul_right_comm, ← pow_succ', show 7 + 1 = 8 from rfl]
  rcases le_total r (Real.sqrt (7 / 2)) with h | h
  · have h2 : r ≤ 2 := h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    calc
      _ ≤ 2 ^ 8 * B :=
        mul_le_mul (pow_le_pow_left₀ hr h2 8) (hmid h) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  · obtain ⟨hd, hv⟩ := hfar h
    have hr1 : 1 ≤ r := (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 7 / 2)).trans h
    have h9 : α * (r ^ 9)⁻¹ ≤ A * (r ^ 8)⁻¹ :=
      mul_le_mul ha (inv_anti₀ (by positivity) (pow_le_pow_right₀ hr1 (by decide)))
        (by positivity) hA
    have h8 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (r ^ 8)⁻¹)
    calc
      _ ≤ r ^ 8 * (A * (r ^ 8)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [abs_nonneg v]
      _ = A := by field_simp
      _ ≤ _ := by linarith

private theorem subtractUnit {g : Vec → ℝ} {G : ℝ} (hg : HasSum g G)
    (h0 : ∀ v : Vec, ‖v.val‖ = 1 → 0 ≤ g v) (f : ℝ → ℝ) {s : ℝ}
    (hf : HasSum (fun v : Vec => f ‖v.val‖) s)
    (hb : ∀ v : Vec, 1 < ‖v.val‖ → |f ‖v.val‖| ≤ g v) :
    |s - 12 * f 1| ≤ G := by
  rw [← Real.norm_eq_abs]
  apply (hf.sub (hasSum_unitShell (f 1))).norm_le_of_bounded hg
  intro v
  rcases (norm_vec_ge_one v).eq_or_lt with he | ht
  · simpa [← he] using h0 v he.symm
  · simpa [ht.ne', Real.norm_eq_abs] using hb v ht

/-- P04. Uniformly summable first moment, bulk error and contact slope from P03 and packing. -/
theorem latticeSumOfTail (ht : tailClaim) (hp : packingClaim) : latticeSumClaim := by
  intro κ hk
  obtain ⟨C, hC, hbounds⟩ := ht κ hk
  let g := fun v : Vec => (256 * C + 1) * (‖v.val‖ ^ 7)⁻¹
  have hg : Summable g := (seventhSummable hp).mul_left _
  have hg0 (v : Vec) : 0 ≤ g v := by unfold g; positivity
  have hg' : 0 ≤ ∑' v, g v := tsum_nonneg hg0
  refine ⟨(∑' v, g v) + 1, g, by linarith, hg, ?_⟩
  intro α ha ha' V hV
  obtain ⟨_, hfar, hmid, _⟩ := hbounds α ha ha' V hV
  obtain ⟨_, _, h1, _, _, _, _, _, _, hs⟩ := hV
  let A := α ^ ((1 : ℝ) / 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : A ≤ 1 := Real.rpow_le_one ha.le (by linarith) (by norm_num)
  have hαA : α ≤ A := Real.self_le_rpow_of_le_one ha.le (by linarith) (by norm_num)
  have h (v : Vec) (hv : 1 < ‖v.val‖) :
      ‖v.val‖ * |V ‖v.val‖| ≤ g v * A ∧ |‖v.val‖ * deriv V ‖v.val‖| ≤ g v * A := by
    have hm (hq : ‖v.val‖ ≤ Real.sqrt (7 / 2)) :=
      hmid ‖v.val‖ ⟨by linarith [outsideWell v hv], hq⟩
    have hb := radialBound hA (mul_nonneg hC.le hA) hαA (norm_nonneg _) hm (hfar _)
    rw [← mul_assoc, ← add_one_mul, mul_right_comm, mul_add] at hb
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans hb,
      (le_add_of_nonneg_left (by positivity)).trans hb⟩
  have hm (v : Vec) : ‖v.val‖ * |V ‖v.val‖| ≤ g v := by
    rcases (norm_vec_ge_one v).eq_or_lt with he | ht
    · simp [g, ← he, h1, hC.le]
    · exact (h v ht).1.trans (mul_le_of_le_one_right (hg0 v) hA')
  have hv : Summable (fun v : Vec => V ‖v.val‖) := by
    apply Summable.of_norm_bounded hg
    intro v
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (norm_vec_ge_one v)).trans (hm v)
  refine ⟨hv, hm, ?_⟩
  have hu := subtractUnit (hg.hasSum.mul_right A) (fun v _ => mul_nonneg (hg0 v) hA)
  have he := hu V hv.hasSum fun v ht =>
    (le_mul_of_one_le_left (abs_nonneg _) ht.le).trans (h v ht).1
  have hd := hu (fun r => r * deriv V r) hs fun v ht => (h v ht).2
  rw [h1] at he
  rw [one_mul] at hd
  unfold bulk
  change _ ≤ _ * A ∧ _ ≤ _ * A
  simp only [abs_le] at he hd ⊢
  constructor <;> constructor <;> linarith

end Fcc
