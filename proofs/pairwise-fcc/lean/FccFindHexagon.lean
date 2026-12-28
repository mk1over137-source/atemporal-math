module
public import FccRingEdges
public import FccTwoAngles

/-! From the four contact gaps to the required great hexagon. -/
@[expose] public section

namespace Fcc.Goel.Ring

theorem ringOfValues {S : Set E3} (h : Shell S)
    (law : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → x = alpha ∨ x = ordinary) :
    hasHexagon S :=
  ringByEdges h (listFour h) law

end Fcc.Goel.Ring

namespace Fcc.Goel
open Fcc.Goel.Ring

theorem findHexagon {S : Set E3} (hc : S.ncard = 12) (hu : ∀ v ∈ S, ‖v‖ = 1)
    (hg : S.Pairwise fun v w => inner ℝ v w = 1/2 ∨ inner ℝ v w < 1/8)
    (hd : ∀ v ∈ S, 4 ≤ {w ∈ S | inner ℝ w v = 1/2}.ncard) :
    hasHexagon S := by
  have h : Shell S := ⟨hc, hu, hg, hd⟩
  exact ringOfValues h (fun g => twoValues h g)

end Fcc.Goel

