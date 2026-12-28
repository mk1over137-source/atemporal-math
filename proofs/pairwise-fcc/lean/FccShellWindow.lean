module

public import FccTaylor
public import FccShellProof

/-! P30. A fixed relative tolerance keeps the two short shells below the tail
cutoff and keeps every longer shell above it. -/

public section

open MeasureTheory Set

namespace Fcc

/-- Integral squared lengths leave a uniform relative gap to the break in curvature. -/
theorem shell_window {r t α : ℝ} (hn : ∃ n : ℕ, r ^ 2 = (n : ℝ))
    (hr : 1 < r) (ha : α < 1 / 10) (ht : |t - r| ≤ r / 40) :
    1 + α ≤ t ∧ (r < 2 → t ≤ Real.sqrt (7 / 2)) ∧
      (2 ≤ r → Real.sqrt (7 / 2) ≤ t ∧ r ≤ 2 * t) := by
  obtain ⟨n, hn⟩ := hn
  have hn' : (1 : ℝ) < n := by nlinarith
  have h2 : (2 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (show 1 < n by exact_mod_cast hn')
  have h3 : 7 / 5 ≤ r := by nlinarith
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  refine ⟨by linarith, ?_, ?_⟩
  · intro hs
    have h : (n : ℝ) < 4 := by nlinarith
    have h4 : (n : ℝ) ≤ 3 := by
      exact_mod_cast Nat.le_of_lt_succ (show n < 4 by exact_mod_cast h)
    have h7 : r ≤ 7 / 4 := by nlinarith
    exact le_trans (by linarith : t ≤ 9 / 5)
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · intro hs
    have hq : Real.sqrt (7 / 2) ≤ 19 / 10 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨by linarith, by linarith⟩

private theorem curvature_rescale {r t A α d : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (ha : α ≤ A) (hm : r < 2 → d ≤ A)
    (ht : 2 ≤ r → r ≤ 2 * t ∧ d ≤ α * (t ^ 10)⁻¹) :
    d ≤ 1024 * A * (r ^ 10)⁻¹ := by
  rw [le_mul_inv_iff₀ (by positivity)]
  rcases lt_or_ge r 2 with h | h
  · have hpow := pow_le_pow_left₀ hr.le h.le 10
    refine (mul_le_mul_of_nonneg_right (hm h) (by positivity : 0 ≤ r ^ 10)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hpow hA]
  · obtain ⟨ht', hd⟩ := ht h
    have hp : 0 < t := by linarith
    have hpow := pow_le_pow_left₀ hr.le ht' 10
    have hdt := (le_mul_inv_iff₀ (by positivity)).mp hd
    rcases le_total d 0 with hd' | hd'
    · exact (mul_nonpos_of_nonpos_of_nonneg hd' (by positivity)).trans (by positivity)
    rw [mul_pow] at hpow
    nlinarith only [mul_le_mul_of_nonneg_left hpow hd', hdt, ha]

/-- Uniform Taylor error on both sides of the undeformed length. -/
theorem shell_taylor {κ α r s : ℝ} {V : ℝ → ℝ} (hV : admissible κ α V)
    (hα : 0 < α) (ha : α < 1 / 10) (hn : ∃ n : ℕ, r ^ 2 = (n : ℝ))
    (hr : 1 < r) (hs : |s - r| ≤ r / 40) :
    |V s - V r - deriv V r * (s - r)| ≤
      1024 * α ^ ((1 : ℝ) / 4) * (r ^ 10)⁻¹ * (s - r) ^ 2 := by
  have hpos := zero_lt_one.trans hr
  have hwin (t : ℝ) (ht : t ∈ uIcc r s) := shell_window hn hr ha
    (show |t - r| ≤ r / 40 by
      obtain ⟨hl, hu⟩ := abs_le.mp hs
      rcases mem_uIcc.mp ht with h | h <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)
  refine admissibleTaylor hV hα.le (hwin r left_mem_uIcc).1 (hwin s right_mem_uIcc).1
    (by positivity) ?_
  obtain ⟨_, _, _, _, _, _, hm, ht, _⟩ := hV
  have hA : α ≤ α ^ ((1 : ℝ) / 4) :=
    Real.self_le_rpow_of_le_one hα.le (by linarith) (by norm_num)
  rcases lt_or_ge r 2 with h | h
  · have hsub : uIcc r s ⊆ Icc (1 + α) (Real.sqrt (7 / 2)) :=
      fun t ht => ⟨(hwin t ht).1, (hwin t ht).2.1 h⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm] with z hz
    exact curvature_rescale (t := z) hpos (by positivity) hA (fun _ => hz)
      (fun hg => (h.not_ge hg).elim)
  · have hsub : uIcc r s ⊆ Ici (Real.sqrt (7 / 2)) :=
      fun t ht => ((hwin t ht).2.2 h).1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ht,
      ae_restrict_mem measurableSet_uIcc] with z hz hz'
    exact curvature_rescale hpos (by positivity) hA (fun hl => (hl.not_ge h).elim)
      (fun _ => ⟨((hwin z hz').2.2 h).2, hz⟩)

end Fcc
