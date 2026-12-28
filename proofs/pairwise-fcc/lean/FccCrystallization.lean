module

public import FccEnergy
public import FccLimitReduction
public import FccDiscrete

/-! Geometry suffices for the finite, thermodynamic and periodic conclusions. -/

public section

namespace Fcc

/-- All analytic estimates and the finite to periodic argument from four geometric inputs. -/
theorem mainOfGeometry (hd : degreeClaim) (hp : patchClaim) (hc : chartClaim)
    (hb : bondStrainClaim) : mainClaim := by
  have hco := coerciveOfAssembly packingProof hd (assemblyOfGeometry hd hp hc hb)
  exact assemble latticeSumProof (lowerOfDegree hd hco) upperProof (limitOfCoercive hd hco hc)

/-- Expand the two inputs that reduce to exact kissing and rotation alignment. -/
theorem mainOfAlignment
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hp : patchClaim) (hc : chartClaim)
    (halign : ∀ B : ℝ, 0 < B → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (α T : ℝ), 0 < α → α < a → ∀ (X : Finset Point) (x : Point) (u : Point → Point),
      separated α X → chart α T B X x u → ∀ v ∈ lattice, 1 < ‖v‖ → 40 * ‖v‖ ≤ T →
      ∀ (E : Finset Edge) (c : Edge → ℝ), represents v E c →
      (∀ e ∈ E, unitBond e ∧ nearSegment v e ∧ |c e| ≤ B) →
        let Q := localStrain α ‖v‖ X x
        alignedBounds C Q u v E) : mainClaim :=
  mainOfGeometry (degreeOfKissing hk) hp hc (bondStrainOfAlignment halign)

end Fcc
