/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltPair

@[expose] public section

/-!
# Replacement on the single-belt events

Sum the finitely many marked estimates and divide out the number of
choices of singleton label. This gives the transfer for the full Gibbs
weight, independently of the optimizing comparison intensity.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ x δ : ℝ} {s : Circle → ℝ}

private theorem sum_residuals (hm : 0 < m) (hx : 0 ≤ x) (hd : δ ≤ 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hM : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    (∑ i, ∑ l, (((m + 1 : ℕ) : ℝ) *
        (∫ y in marked i l δ, balancedW ν m γ x s y ∂configBase ν (m + 1)) -
      oneMass ν i l γ x δ s) / width x) / ((m + 1 : ℕ) : ℝ) =
    ((∫ y in beltE m δ, balancedW ν m γ x s y ∂configBase ν (m + 1)) -
      beltMass ν m γ x δ s) / width x := by
  rw [belt_integral hd (balancedW_int ν m hx hγ hg hM hs hi)]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_oneMass _ hm hx hγ hg hM hs hi δ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sub, div_right_comm, mul_div_cancel_left₀ _ (by positivity)]

/-- For every comparison intensity satisfying the prescribed L¹ and
belt conditions, the one-point formula has an error little-oh of width. -/
theorem belt_transfer (hν : ν.real univ = 2 * π) (hm : 0 < m) : beltTransfer ν m := by
  intro γ x g δ s hl hu hδ hδ' hγ hx hs ht hc
  obtain ⟨C,hc⟩ := hc
  have hd : δ ≤ 1 := by linarith
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun l _ =>
      marked_limit hν i l hm hl hu hδ hd hγ hx hs ht hc))
  have h' := h.div_const ((m + 1 : ℕ) : ℝ)
  simp only [Finset.sum_const_zero, zero_div] at h'
  apply h'.congr'
  filter_upwards [hs, hx.eventually_ge_atTop 0, hγ.eventually (Ioo_mem_nhds hl hu)]
    with k hk hx' hg
  exact sum_residuals hm hx' hd (one_half_pos.trans hg.1).le hg.2.le hk.1 hk.2.1 hk.2.2

end Thermal.Stability.Rate.Leading.Belt
