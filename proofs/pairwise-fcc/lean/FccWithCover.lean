import FccAllStars
import FccWithRigidity

/-! A reduction of the energy theorem to one covering estimate. -/
namespace Fcc

theorem mainOfCover (h : Goel.shellCoverNear) : mainClaim :=
  mainOfHales (Goel.halesOfCover h)

end Fcc

