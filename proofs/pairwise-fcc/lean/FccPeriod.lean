module

public import FccBall
public import FccPeriodRigid
public import FccStress

/-!
P40–42. Combine the ball limit with the periodic comparison and both directions
of the equality criterion. The conditional hypotheses are P08, P37 and P16–21.
-/

public section

namespace Fcc

private theorem rigid_row (V : ℝ → ℝ) {P : Set Point} {R : OrthogonalMap} {p x : Point}
    (he : P = (fun z => p + R z) '' lattice) (hx : x ∈ P) :
    ∑' y, outgoing V P x y = ∑' v : Vec, V ‖v.val‖ := by
  obtain ⟨u, hu, rfl⟩ := he.subset hx
  let g : Vec → P := fun v => ⟨p + R (u + v.val),
    he.symm ▸ Set.mem_image_of_mem (fun z => p + R z) (add_mem_lattice hu v.property.1)⟩
  have hi : Function.Injective g := by
    intro v w h
    exact Subtype.ext (add_left_cancel (R.injective (add_left_cancel (congrArg Subtype.val h))))
  have hs : Function.support (outgoing V P (p + R u)) ⊆ Set.range g := by
    intro y hy
    have hn : y.val ≠ p + R u := by
      intro h
      exact hy (ite_eq_left h)
    have hm := he.subset y.property
    obtain ⟨w, hw, h⟩ := hm
    have hne : w ≠ u := by rintro rfl; exact hn h.symm
    refine ⟨⟨w - u, sub_mem_lattice hw hu, sub_ne_zero.mpr hne⟩, Subtype.ext ?_⟩
    change p + R (u + (w - u)) = y.val
    rwa [add_sub_cancel]
  rw [← hi.tsum_eq hs]
  refine tsum_congr fun v => ?_
  have hn : (g v).val ≠ p + R u := by
    intro h
    have h' : u + v.val = u := R.injective (add_left_cancel h)
    exact v.property.2 (by simpa using h')
  rw [outgoing, ite_eq_right hn]
  change V (dist (p + R u) (p + R (u + v.val))) = _
  simp [dist_add_left]

private theorem motif_mem (A : BasisMap) {B : Finset Point} {x : Point} (hx : x ∈ B) :
    x ∈ crystal A B :=
  ⟨x, hx, 0, by simp [show grid 0 = 0 by ext; simp [grid]]⟩

/-- If the whole crystal is a rigid copy, every motif site sees the same FCC row. -/
theorem period_of_rigid (V : ℝ → ℝ) {A : BasisMap} {B : Finset Point}
    {R : OrthogonalMap} {p : Point} (he : crystal A B = (fun z => p + R z) '' lattice) :
    periodEnergy V A B = bulk V := by
  have hB : B.Nonempty := by
    have hl : (0 : Point) ∈ lattice := ⟨0, by simp, by ext; simp [grid]⟩
    obtain ⟨x, hx, _⟩ := he.symm.subset (Set.mem_image_of_mem (fun z => p + R z) hl)
    exact ⟨x, hx⟩
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  rw [periodEnergy, Finset.sum_congr rfl (fun _ hx => rigid_row V he (motif_mem A hx)),
    Finset.sum_const, nsmul_eq_mul, bulk]
  field_simp

/-- The exact ball and periodic limits use a common smallness threshold.
The remaining inputs are the contact degree estimate, coercivity and chart construction. -/
theorem limitOfCoercive (hd : degreeClaim) (hco : coerciveClaim) (hchart : chartClaim) :
    limitClaim := by
  intro κ hk
  obtain ⟨a, L, c, ha, hc, hctrl⟩ := periodControlOfCoercive hd hco κ hk
  obtain ⟨_, _, _, _, hsum⟩ := latticeSumProof κ hk
  refine ⟨a, ha, ?_⟩
  intro α hα hsmall V hV
  have ht := (lt_min_iff.mp hsmall).2
  have hcost := hctrl α hα hsmall V hV
  refine ⟨ballOfSummable (hsum α hα ht V hV).1, ?_⟩
  intro A B hB
  obtain ⟨_, hs, _⟩ := cutProof κ α hk hα ht V hV A B hB
  refine ⟨hs, bulk_le_period hα.le hc.le hcost hB.2 hs, ?_⟩
  constructor
  · intro he
    have hq := quiet_translate hα hc hcost hB.2 hs he
    obtain ⟨x, hx⟩ := hB.1
    obtain ⟨R, hR⟩ := quiet_rigid hchart hq (motif_mem A hx)
    exact ⟨R, x, hR⟩
  · rintro ⟨R, p, he⟩
    exact period_of_rigid V he

end Fcc
