import FccMeshExits
import FccMeshVolume
import FccMeshBound
import FccMeshConstants
import FccDegree
import FccExposure
import FccKissing

/-! The P38 coefficient from discrete projections and frontier points on opposite rays. -/

namespace Fcc

/-- The surface estimate with the full factor one quarter and a common positive threshold. -/
theorem surfaceProof : surfaceClaim := by
  have h := degreeOfKissing Kissing3D.kissingBound3
  obtain ⟨e, he, hexp⟩ := exposureOfDegree h
  obtain ⟨a, ha, hdeg⟩ := h
  refine ⟨min a e, lt_min ha he, ?_⟩
  intro α hα hsmall X hne hs
  obtain ⟨hae, hb⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha', he'⟩ := lt_min_iff.mp hae
  refine ⟨?_, (hdeg α hα (lt_min ha' hb) X hs).2⟩
  have hex := (hexp α hα (lt_min he' hb) X hne hs).1
  obtain ⟨hf, hlo⟩ := cloudSize hα hb hs
  have hhi := cloudBound (deficient α X) (gridCloud α X) hf
    (fun _ hc => twoExits hα hb hs hex hc)
  have hDX : deficient α X ⊆ X := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hDX, Nat.cast_sub (Finset.card_le_card hDX)] at hlo
  have hn : (1:ℝ) ≤ X.card := by exact_mod_cast Finset.one_le_card.mpr hne
  apply surfaceFromCloud (by linarith) (by linarith) hn (by positivity) hlo
  exact_mod_cast hhi

end Fcc

