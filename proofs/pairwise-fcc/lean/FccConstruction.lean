module

public import FccUniformChart
public import FccFrame
public import FccLifts
import FccGradient
import FccInterpolateCells

/-! Assemble the discrete transport and affine mesh before invoking the analytic estimate. -/

public section

namespace Fcc

/-- Construct and interpolate at a clean site, before invoking any rigidity theorem. -/
theorem constructionOfTransport (h : transportClaim) :
    ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      ∀ x ∈ X, ∀ T : ℝ, 10 ≤ T → (∀ y ∈ bad α L X, 100 * T ≤ dist y x) →
        ∃ u : Point → Point, u 0 = x ∧ construction α T C X u := by
  obtain ⟨L, a, C, hL, ha, hC, hh⟩ := sitesOfTransport h
  obtain ⟨K, hk, hg⟩ := meshConstruction
  have hk' := zero_lt_one.trans_le hk
  refine ⟨L, a, K * (3 * C), hL, ha, by positivity, ?_⟩
  intro α hα hs X hX x hx T ht hfar
  obtain ⟨U, h₀, hu⟩ := hh α hα hs X hX x hx T ht hfar
  let w := fun z => (U z).1
  refine ⟨meshMap w, (meshAtSites w (centre_mem one_pos).1).trans h₀, hg α T _ X w ?_⟩
  exact ⟨fun z hz => (hu z hz).1, fun z hz y hy => ((hu z hz).2.2 y hy).1,
    fun _ hf hsub => siteMotion hu (mul_nonneg hC.le hα.le) hf hsub⟩

end Fcc
