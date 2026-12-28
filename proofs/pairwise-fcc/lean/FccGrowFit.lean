module

public import FccGrowLevel

/-! P11. Normalize by the initial frame, propagate the fit of the root
cell, then undo the normalization. The initial frame may reverse orientation. -/

public section

open Finset Metric

namespace Fcc

private theorem initialFits :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → ∀ X x σ P u A, separated α X → rawPatch ε X x σ P u A →
      (∀ z ∈ P, ‖z‖ ≤ 9 → Set.BijOn u (star (barlow σ) z) (contacts α X (u z))) →
      fitsWithin σ (fun z => A.symm (u z - x)) (C * α) := by
  obtain ⟨ε, C, he, hc, h⟩ := cellProof
  refine ⟨ε, C, he, hc, ?_⟩
  intro α ha X x σ P u A hsep hm hs F hF hsub
  obtain ⟨_, _, _, hp, _, _, hx, he⟩ := hm
  have hp' (z : Point) (hz : z ∈ F) : z ∈ P :=
    hp ⟨(hsub hz).1, closedBall_subset_closedBall (by norm_num) (hsub hz).2⟩
  apply (h F hF).2 _ _ ha.le
  · intro z hz
    rw [← A.isometry.dist_eq, A.apply_symm_apply, dist_sub_eq_dist_add_left, add_comm]
    exact he z (hp' z hz)
  intro i hi j hj hd
  have hn := (hsub hi).2
  rw [mem_closedBall, dist_zero_right] at hn
  have hu := (hs i (hp' i hi) hn).mapsTo
    (show j ∈ star (barlow σ) i from ⟨(hsub hj).1, (dist_comm _ _).trans hd⟩)
  obtain ⟨hj', hne, hh⟩ := mem_filter.mp hu
  have hi' : u i ∈ X := (hx ⟨i, hp' i hi, rfl⟩).1
  have hlo := hsep (u i) hi' (u j) hj' hne.symm
  rw [A.symm.isometry.dist_eq, dist_sub_right, abs_le]
  constructor <;> linarith

private theorem unframe {u : Point → Point} {x p : Point} (hx : u 0 = x)
    {A R : OrthogonalMap} {d : ℝ} {z : Point}
    (h₀ : dist (A.symm (u 0 - x)) (p + R 0) ≤ d)
    (hz : dist (A.symm (u z - x)) (p + R z) ≤ d) :
    dist (u z) (x + (R.trans A) z) ≤ 2 * d := by
  simp only [hx, sub_self, map_zero, add_zero, dist_zero_left] at h₀
  have h := dist_triangle (A.symm (u z - x)) (p + R z) (R z)
  rw [dist_add_self_left] at h
  rw [LinearIsometryEquiv.trans_apply, add_comm, ← dist_sub_eq_dist_add_left,
    ← A.symm.isometry.dist_eq, A.symm_apply_apply]
  linarith

/-- The three finite geometry inputs suffice for quantitative matching.
The fit constants and tolerance are chosen before α and the configuration. -/
theorem upgradeOfGrowth
    (htri : ∃ K : ℝ, 1 ≤ K ∧ triangleBound K)
    (hroot : ∀ {σ : ℤ → Fin 3}, stacking σ → ∃ F : Finset Point, unitCell F ∧
      (F : Set Point) ⊆ barlow σ ∩ closedBall 0 9 ∧ seeded σ (F : Set Point) 0)
    (hstep : ∀ {σ : ℤ → Fin 3}, stacking σ → ∀ {J : Set Point}, growClosed σ J →
      ∀ {z : Point}, z ∈ barlow σ → ‖z‖ ≤ 5 → seeded σ J z →
      ∀ w ∈ star (barlow σ) z, seeded σ J w) : upgradeClaim := by
  obtain ⟨K, hk, ht⟩ := htri
  obtain ⟨N, hn⟩ := domainBound
  obtain ⟨ε, C, he, hc, h⟩ := initialFits
  have hk' := zero_lt_one.trans_le hk
  refine ⟨ε, 2 * (1 + 2 * K) ^ N * C, he, by positivity, ?_⟩
  intro α ha X x σ P u A hsep hm hs
  have hf := h α ha X x σ P u A hsep hm hs
  obtain ⟨hσ, h₀, _, hp, hp', _⟩ := hm
  obtain ⟨F, hF, hsub, hz, b, hb, hb', c, hd, hd', heq⟩ := hroot hσ
  obtain ⟨R, p, hr, hfit⟩ := hf F hF hsub
  obtain ⟨J, hj, hi, hh⟩ := stableFit (hn σ P hσ hp') hp hk ht (by positivity) hf hr p
  have hz' := hi _ (hfit _ hz)
  have hj₀ : seeded σ J 0 :=
    ⟨hz', b, hb, hi _ (hfit _ hb'), c, hd, hi _ (hfit _ hd'), heq⟩
  have hin := seededBall hσ hj₀ (fun _ => hstep hσ hj) hp
  refine ⟨R.trans A, ?_⟩
  intro z hzp hzn
  rw [mul_assoc, mul_assoc]
  exact unframe h₀ (hh 0 hz') (hh z (hin _ (hp' hzp).1 hzn))

end Fcc
