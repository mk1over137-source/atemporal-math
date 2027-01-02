/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingAboveBelt
public import Thermal.LeadingAboveFrame

@[expose] public section

/-!
# Sharp comparison outside the cores in the supercritical regime
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {g c L C : ℝ}
  {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- After pricing the optimizer, keep both the nominal and the actual
one-point masses with their complementary temperature coefficients. -/
theorem above_price (a : Track ν γ w g c L C) (hg : 1 / 2 < g)
    (hb : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ D > (0 : ℝ), ∀ᶠ j in atTop,
      (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop,
      (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ,
        balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) ≤
      (1 + ε) * budget γ w j + γ j * (∫ z in beltG δ, balancedPool m (w j).x z ∂ν) +
        (1 - γ j) * (∫ z in beltG δ, (w j).ρ z ∂ν) := by
  obtain ⟨D, hD, h⟩ := a.cost
  let η := ε / (4 * D)
  have hη : 0 < η := by unfold η; positivity
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hδ, above_remainder a hg hη, above_surplus a hg hη] with δ hd hr hs
  obtain ⟨B, -, hm⟩ := hb δ hd.1 (hd.2.trans (by norm_num))
  have ht := above_transfer a hg hd.1 hd.2 hm
  filter_upwards [h, hr, hs, ht.eventually_lt_const hη,
    a.param.eventually (Ioo_mem_nhds hg a.hl)] with j hj hr' hs' ht' hγ
  have hdj : 0 < width (w j).x := exp_pos _
  have hp : 4 * η * width (w j).x ≤ ε * budget γ w j := by
    refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 4 * η)).trans_eq ?_
    unfold η
    field_simp
  have d := profile_of_law (Nat.succ_pos m) (a.sel j).data
  have hu := beltMass_le m (a.sel j).hx hγ.1.le hγ.2.le d.nn d.mass δ
  linarith only [hr', hs', (div_lt_iff₀ hdj).mp ht', hp, hu]

end Thermal.Stability.Rate.Leading
