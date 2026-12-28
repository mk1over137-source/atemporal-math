module

public import FccGrowInput
public import FccType

/-! P11. Every site outside the origin has an inward unit step.
In a nonzero layer the three steps to the next layer inward have
zero mean horizontal component. On layer zero use the six planar steps. -/

public section

open Metric Finset

namespace Fcc

private theorem planeMinimum (i j : ℤ)
    (hm : ∀ x y : ℤ, typeForm 0 0 x y = 3 →
      typeForm 0 0 i j ≤ typeForm 0 0 (i + x) (j + y)) : i = 0 ∧ j = 0 := by
  have h₁ := hm 1 0 (by decide)
  have h₂ := hm (-1) 0 (by decide)
  have h₃ := hm 0 1 (by decide)
  have h₄ := hm 0 (-1) (by decide)
  have h₅ := hm 1 (-1) (by decide)
  have h₆ := hm (-1) 1 (by decide)
  unfold typeForm at *
  ring_nf at *
  omega

private theorem verticalMinimum (k l i j b d : ℤ)
    (ht : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2)
    (hv : (l - k) ^ 2 = 1) (hl : l ^ 2 + 1 ≤ k ^ 2)
    (hm : ∀ x y : ℤ, typeForm d (l - k) x y = 3 →
      typeForm b k i j ≤ typeForm (b + d) l (i + x) (j + y)) : False := by
  unfold typeForm at hm
  rw [hv] at hm
  rcases ht with rfl | rfl | rfl | rfl
  · linarith only [hl, hm 0 0 (by decide), hm (-1) 0 (by decide), hm 0 (-1) (by decide)]
  · linarith only [hl, hm 0 0 (by decide), hm 1 0 (by decide), hm 0 1 (by decide)]
  · linarith only [hl, hm (-1) (-1) (by decide), hm (-1) 0 (by decide), hm 0 (-1) (by decide)]
  · linarith only [hl, hm 1 1 (by decide), hm 1 0 (by decide), hm 0 1 (by decide)]

private theorem minStep {σ : ℤ → Fin 3} (hs : stacking σ) (k i j : ℤ)
    (hm : ∀ w ∈ star (barlow σ) (layerPoint σ k i j), ‖layerPoint σ k i j‖ ≤ ‖w‖)
    (l x y : ℤ) (hd : typeForm ((σ l).val - (σ k).val) (l - k) x y = 3) :
    typeForm (σ k).val k i j ≤ typeForm (σ l).val l (i + x) (j + y) := by
  have h₀ : layerPoint σ 0 0 0 = 0 := by ext n; fin_cases n <;> simp [layerPoint, hs.1]
  have hn (a b c : ℤ) :
      3 * ‖layerPoint σ a b c‖ ^ 2 = (typeForm (σ a).val a b c : ℝ) := by
    simpa [h₀, hs.1] using typeDist σ a b c 0 0 0
  have hh := typeDist σ l (i + x) (j + y) k i j
  rw [add_sub_cancel_left, add_sub_cancel_left, hd] at hh
  push_cast at hh
  have h := hm (layerPoint σ l (i + x) (j + y))
    ⟨⟨_, _, _, rfl⟩, by
      have hpos : 0 ≤ dist (layerPoint σ l (i + x) (j + y)) (layerPoint σ k i j) := dist_nonneg
      nlinarith⟩
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (show (0 : ℝ) ≤ 3 by norm_num)
  rw [hn, hn] at he
  exact_mod_cast he

private theorem uniqueMinimum {σ : ℤ → Fin 3} (hs : stacking σ)
    {z : Point} (hz : z ∈ barlow σ) (hm : ∀ w ∈ star (barlow σ) z, ‖z‖ ≤ ‖w‖) :
    z = 0 := by
  obtain ⟨k, i, j, rfl⟩ := hz
  have hx := minStep hs k i j hm
  by_cases hk : k = 0
  · subst k
    obtain ⟨rfl, rfl⟩ := planeMinimum i j (by simpa [hs.1] using hx 0)
    ext n
    fin_cases n <;> simp [layerPoint, hs.1]
  obtain ⟨l, hv, hl, hd⟩ : ∃ l : ℤ, (l - k) ^ 2 = 1 ∧ l ^ 2 + 1 ≤ k ^ 2 ∧ σ k ≠ σ l := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨k + 1, by ring, by linarith, hs.2 k⟩
    · exact ⟨k - 1, by ring, by linarith, by simpa using (hs.2 (k - 1)).symm⟩
  exfalso
  apply verticalMinimum k l i j (σ k).val ((σ l).val - (σ k).val) (by omega) hv hl
  rw [add_sub_cancel]
  exact hx l

/-- Propagation by a local star step stays in the radius-five patch.
The minimizing argument only needs a finite outer set covering that patch. -/
theorem seededBall {σ : ℤ → Fin 3} (hs : stacking σ) {J : Set Point}
    (hs₀ : seeded σ J 0) (step : ∀ z ∈ barlow σ, ‖z‖ ≤ 5 → seeded σ J z →
      ∀ w ∈ star (barlow σ) z, seeded σ J w)
    {P : Finset Point} (hp : barlow σ ∩ closedBall 0 12 ⊆ P) :
    ∀ z ∈ barlow σ, ‖z‖ ≤ 5 → z ∈ J := by
  classical
  intro z hz hn
  by_contra hx
  let D := P.filter fun v => v ∈ barlow σ ∧ ‖v‖ ≤ 5 ∧ ¬ seeded σ J v
  have hmem (w : Point) (hw : w ∈ barlow σ) (hh : ‖w‖ ≤ 5) (hu : ¬ seeded σ J w) :
      w ∈ D := mem_filter.mpr ⟨hp ⟨hw, by rw [mem_closedBall, dist_zero_right]; linarith⟩,
      hw, hh, hu⟩
  obtain ⟨v, hv, hm⟩ := exists_min_image D (fun p => ‖p‖)
    ⟨z, hmem z hz hn (fun h => hx h.1)⟩
  obtain ⟨_, hvb, hvn, hvs⟩ := mem_filter.mp hv
  have he : v = 0 := by
    apply uniqueMinimum hs hvb
    intro w hw
    by_contra! ht
    have hw' := ht.le.trans hvn
    exact ht.not_ge (hm w (hmem w hw.1 hw' fun h => hvs
      (step w hw.1 hw' h v ⟨hvb, (dist_comm _ _).trans hw.2⟩)))
  exact hvs (he.symm ▸ hs₀)

end Fcc
