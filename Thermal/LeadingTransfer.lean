/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingShift

@[expose] public section

/-!
# Passing to the inclusive entropy cutoff
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Choose a single slack for the entropy cutoff and both profile estimates. -/
private theorem choose_slack {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 - ε < (1 - η) / exp (η / 2) ∧
      (1 + η) * exp (η / 2) < 1 + ε := by
  have hl : ContinuousAt (fun η : ℝ => (1 - η) / exp (η / 2)) 0 := by
    fun_prop (disch := positivity)
  have hu : ContinuousAt (fun η : ℝ => (1 + η) * exp (η / 2)) 0 := by fun_prop
  have ha := continuousAt_const.eventually_lt hl (show 1 - ε < _ by simpa using hε)
  have hb := hu.eventually_lt continuousAt_const (show _ < 1 + ε by simpa using hε)
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 ∧
      1 - ε < (1 - η) / exp (η / 2) ∧ (1 + η) * exp (η / 2) < 1 + ε := by
    exact eventually_mem_nhdsWithin.and
      (((eventually_lt_nhds zero_lt_one).and (ha.and hb)).filter_mono nhdsWithin_le_nhds)
  exact h.exists

variable {ν : Measure Circle} {n : ℕ} {γ t η : ℝ}

/-- An arbitrary competitor can have a smaller width than the fitted
one at the lower end of the entropy tail. The first shift bound pays
for that inequality. The second pays for the entropy slack. -/
private theorem compare_upper (hn : 2 ≤ n) (hg : γ < 1)
    (hη : 0 < η) (hx : 2 ≤ t - offset n γ - η)
    (hxγ : 1 ≤ γ * (t - offset n γ - η))
    {g y : ℝ} (hk : t ≤ y + offset n γ + η)
    (hu : g ≤ (1 + η) * profile n γ y) :
    g ≤ ((1 + η) * exp (η / 2)) * prediction n γ t := by
  let x := t - offset n γ - η
  have hy : x ≤ y := by dsimp only [x]; linarith
  have hx' : x ≤ t - offset n γ := sub_le_self _ hη.le
  have h₁ := (profile_shift hn hg hx hxγ hy).1
  have h₂ := (profile_shift hn hg hx hxγ hx').2
  rw [sub_sub_cancel] at h₂
  rw [mul_assoc, prediction]
  exact hu.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity))

/-- The trial uses the prescribed log width, with the opposite shift. -/
private theorem compare_trial (hn : 2 ≤ n) (hg : γ < 1)
    (hη : 0 < η) (hs : η < 1) (hx : 2 ≤ t - offset n γ)
    (hxγ : 1 ≤ γ * (t - offset n γ)) {g : ℝ}
    (hl : (1 - η) * profile n γ (t - offset n γ + η) ≤ g) :
    (1 - η) / exp (η / 2) * prediction n γ t ≤ g := by
  have h := (profile_shift hn hg hx hxγ (le_add_of_nonneg_right hη.le)).2
  rw [add_sub_cancel_left] at h
  have hp := div_pos (sub_pos.mpr hs) (exp_pos (η / 2))
  apply le_trans (mul_le_mul_of_nonneg_left h hp.le)
  rwa [← mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne']

/-- A positive trial furnishes a member of the strict tail. -/
private theorem trial_mem (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1)
    (hs : η < 1) {x : ℝ} (hx : 0 < x)
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} (hd : admissible ν P ρ)
    (hk : t ≤ Stability.joint ν γ P)
    (hl : (1 - η) * profile n γ x ≤ threshold n γ - deficit ν γ P ρ) :
    threshold n γ - deficit ν γ P ρ ∈ gaps ν n γ t :=
  ⟨P, ρ, hd, hk, (mul_pos (sub_pos.mpr hs) (profile_pos hn hγ.le hg hx)).trans_le hl, rfl⟩

/-- Both comparisons use the same tolerance and the same entropy
cutoff. Supremum attainment is unnecessary. -/
private theorem fitted_gap (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1)
    (hη : 0 < η) (hs : η < 1) (hx : 2 ≤ t - offset n γ - η)
    (hxγ : 1 ≤ γ * (t - offset n γ - η))
    (hb : BddAbove (gaps ν n γ t))
    (upper : ∀ g ∈ gaps ν n γ t, ∃ y : ℝ, t ≤ y + offset n γ + η ∧
      g ≤ (1 + η) * profile n γ y)
    (lower : ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ ∧
      t ≤ Stability.joint ν γ P ∧
      (1 - η) * profile n γ (t - offset n γ + η) ≤ threshold n γ - deficit ν γ P ρ)
    {ε : ℝ} (hl : 1 - ε < (1 - η) / exp (η / 2))
    (hu : (1 + η) * exp (η / 2) < 1 + ε) :
    (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ 0 < prediction n γ t ∧
      |sSup (gaps ν n γ t) / prediction n γ t - 1| < ε := by
  have hx' : 2 ≤ t - offset n γ := by linarith
  have hxγ' : 1 ≤ γ * (t - offset n γ) := by nlinarith
  have hp : 0 < prediction n γ t := profile_pos hn hγ.le hg (by linarith)
  have hh : ∀ g ∈ gaps ν n γ t, g ≤ ((1 + η) * exp (η / 2)) * prediction n γ t := by
    intro g hgt
    obtain ⟨y, hy, hy'⟩ := upper g hgt
    exact compare_upper hn hg hη hx hxγ hy hy'
  obtain ⟨P, ρ, hd, hk, hw⟩ := lower
  have hmem := trial_mem hn hγ hg hs (by linarith : 0 < t - offset n γ + η) hd hk hw
  have hl' := (compare_trial hn hg hη hs hx' hxγ' hw).trans (le_csSup hb hmem)
  have hu' := csSup_le ⟨_, hmem⟩ hh
  have h₁ := hl.trans_le ((le_div_iff₀ hp).mpr hl')
  have h₂ := ((div_le_iff₀ hp).mpr hu').trans_lt hu
  exact ⟨⟨_, hmem⟩, hb, hp, abs_lt.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩

/-- First take a uniform tail for one count. Compactness is used only
for an upper bound on the entropy offset. -/
private theorem fit_one [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) {a b ε : ℝ}
    (ha : 0 < a) (hb : b < 1) (hn : 2 ≤ n)
    (upper : fittedUpper ν n a b) (lower : realizingTrials ν n a b) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ γ ∈ Icc a b,
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ 0 < prediction n γ t ∧
        |sSup (gaps ν n γ t) / prediction n γ t - 1| < ε := by
  obtain ⟨δ, hδ, h₁, hl, hu⟩ := choose_slack hε
  obtain ⟨T, hT⟩ := upper δ hδ
  obtain ⟨X, hX⟩ := lower δ hδ
  have hc : ContinuousOn (offset n) (Icc a b) :=
    fun γ h => (offset_continuousAt n (ha.le.trans h.1)).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (X + K),
    eventually_ge_atTop (2 + K + δ), eventually_ge_atTop (1 / a + K + δ)] with t ht hx hy hz
  intro γ hγ
  have ho : offset n γ ≤ K := hK (mem_image_of_mem _ hγ)
  have hp : 0 < γ := ha.trans_le hγ.1
  have hx' : 2 ≤ t - offset n γ - δ := by linarith
  have hy' : 1 ≤ γ * (t - offset n γ - δ) := by
    rw [mul_comm, ← div_le_iff₀ hp]
    exact (one_div_le_one_div_of_le ha hγ.1).trans (by linarith)
  have hbd := gaps_bounded hν (show 0 < n by omega) hp (hγ.2.trans_lt hb) t
  refine fitted_gap hn hp (hγ.2.trans_lt hb) hδ h₁ hx' hy' hbd ?_ ?_ hl hu
  · rintro g ⟨P, ρ, hd, hk, hpos, rfl⟩
    obtain ⟨y, hy₁, hy₂⟩ := hT _ hγ P ρ hd (ht.trans hk) (sub_pos.mp hpos)
    exact ⟨y, hk.trans hy₁, hy₂⟩
  · obtain ⟨P, ρ, hd, hk, hg⟩ :=
      hX _ hγ (t - offset n γ + δ) (by linarith only [hx, ho, hδ])
    exact ⟨P, ρ, hd, (by linarith only [hk]), hg⟩

/-- Pass from the width scale to the entropy cutoff and take the supremum. -/
theorem from_width (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (upper : ∀ n : ℕ, 2 ≤ n → n ≤ N → fittedUpper ν n a b)
    (lower : ∀ n : ℕ, 2 ≤ n → n ≤ N → realizingTrials ν n a b) :
    compactLimit ν N a b := by
  intro ε hε
  have h : ∀ᶠ t : ℝ in atTop, ∀ n ∈ Icc (2 : ℕ) N, ∀ γ ∈ Icc a b,
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ 0 < prediction n γ t ∧
        |sSup (gaps ν n γ t) / prediction n γ t - 1| < ε := by
    refine (eventually_all_finite (finite_Icc 2 N)).mpr ?_
    rintro n ⟨hn, hn'⟩
    exact fit_one hν ha hb hn (upper n hn hn') (lower n hn hn') hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  exact ⟨T, fun n hn hn' γ hγ t ht => hT t ht n ⟨hn, hn'⟩ γ hγ⟩

end Thermal.Stability.Rate.Leading
