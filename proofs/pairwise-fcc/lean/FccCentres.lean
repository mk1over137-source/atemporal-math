module

public import FccCollar

/-! P23. Choose one chart per active centre and fix one distortion constant. -/

public section

open scoped Classical

namespace Fcc

/-- Enlarge the three approximation constants and the distortion bound simultaneously. -/
theorem chart_mono {α T C D : ℝ} {X : Finset Point} {x : Point} {u : Point → Point}
    (h : chart α T C X x u) (hα : 0 ≤ α) (hC : 0 ≤ C) (hCD : C ≤ D) :
    chart α T D X x u := by
  obtain ⟨hu, ⟨hm, hc, hcon, hco, hi, hd⟩, hb, hinj, hd', hstar, hfill⟩ := h
  have hle := mul_le_mul_of_nonneg_right hCD hα
  refine ⟨hu, ⟨hm, hc, hcon, hco, ?_, ?_⟩, ?_, hinj, ?_, hstar, hfill⟩
  · intro F hF hP
    obtain ⟨hinter, R, b, hR, herr⟩ := hi F hF hP
    exact ⟨hinter, R, b, hR, fun z hz => (herr z hz).trans hle⟩
  · filter_upwards [hd] with z hz
    obtain ⟨hz', R, hR, he⟩ := hz
    exact ⟨hz', R, hR, he.trans hle⟩
  · intro a t ht hsub
    obtain ⟨hI, he, R, hR, hJ, hsq⟩ := hb a t ht hsub
    have hle' := mul_le_mul_of_nonneg_right hle ht.le
    exact ⟨hI, he.trans hle', R, hR, hJ,
      hsq.trans (pow_le_pow_left₀ (by positivity) hle' _)⟩
  · intro z hz w hw
    exact (hd' z hz w hw).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

/-- Active sites and their contact neighbours avoid all hexagonal sites. -/
theorem cubic_near_active {α L : ℝ} {X : Finset Point} {x : Point} (hα : α < 1 / 10)
    (hx : x ∈ X) (hr : 2 ≤ chartRadius α L X x) :
    hexType α X x = 0 ∧ ∀ y ∈ contacts α X x, hexType α X y = 0 := by
  have h (y : Point) (hy : y ∈ X) (hd : dist x y ≤ 2) : hexType α X y = 0 := by
    have nh : hexType α X y ≠ 1 := by
      intro h1
      have hb : y ∈ bad α L X := Finset.mem_filter.mpr ⟨hy, .inr h1⟩
      linarith [depth_le_dist hb x]
    simp only [hexType] at nh ⊢
    split at nh <;> simp_all
  refine ⟨h x hx (by simp), ?_⟩
  intro y hy
  obtain ⟨hy', _, hd⟩ := Finset.mem_filter.mp hy
  exact h y hy' (by linarith)

/-- P23, conditional only on P08 and the chart existence theorem. -/
theorem centreOfChart (hd : degreeClaim) (hc : chartClaim) : centreClaim := by
  obtain ⟨L, a, C, hL, ha, hC, -, hchart⟩ := hc
  obtain ⟨b, hb, hexp⟩ := exposureOfDegree hd
  obtain ⟨K, hK, hk⟩ := sitesNearSet
  let D := max C (K * (1 + 20000) ^ 3)
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  let t := min (min b (1 / 10)) (min a ((1 / 20) / D))
  have ht : 0 < t := by unfold t; positivity
  have ht' : D * t < 1 / 10 := by
    have h := (le_div_iff₀ hD).mp (show t ≤ (1 / 20) / D from
      (min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨L, t, D, hL, ht, hD, ht', ?_⟩
  intro α hα hsmall X hne hsep
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hsmall
  have he := (hexp α hα h1 X hne hsep).2
  have hB := he.mono (deficient_subset_bad (by linarith : 0 ≤ L) X)
  have hs := (lt_min_iff.mp h1).2
  refine ⟨hB, ?_, ?_⟩
  · have h := hk X (spaced_of_separated hs hsep) _ _ 20000 (by norm_num)
      (Finset.filter_subset _ X) (collarNear hB)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · have select (x : Point) (hx : x ∈ X) (hr : 2 ≤ chartRadius α L X x) :=
      hchart α hα (lt_min_iff.mp h2).1 X hsep x hx (40 * chartRadius α L X x)
        (by linarith) (fun y hy => by rw [dist_comm]; linarith [depth_le_dist hy x])
    choose! u hu using select
    exact ⟨u, fun x hx hr => ⟨chart_mono (hu x hx hr) hα.le hC.le (le_max_left _ _),
      cubic_near_active hs hx hr⟩⟩

end Fcc
