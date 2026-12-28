module

public import FccInterfaces
public import Mathlib.Data.Nat.Find

public section

namespace Fcc

theorem assemble : assemblyTarget := by
  intro hsum hlo hhi hlim κ hk
  obtain ⟨_, _, _, _, hs⟩ := hsum κ hk
  obtain ⟨a, c, ha, hc, hl⟩ := hlo κ hk
  obtain ⟨C, hC, hu⟩ := hhi κ hk
  obtain ⟨b, hb, ht⟩ := hlim κ hk
  refine ⟨min a b, c, C, lt_min ha hb, hc, hC, ?_⟩
  intro α hα hsmall V hV
  obtain ⟨hab, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp hab
  refine ⟨(hs α hα hten V hV).1, ?_, ht α hα (lt_min hb' hten) V hV⟩
  intro N hN
  let P := fun k : ℕ => k ^ 3 ≤ N
  let n := Nat.findGreatest P N
  have h1 : P 1 := by simpa [P] using hN
  have hn : 1 ≤ n := Nat.le_findGreatest hN h1
  have hlow : n ^ 3 ≤ N := Nat.findGreatest_spec hN h1
  have hhigh : N < (n + 1) ^ 3 := by
    by_contra! h
    have hle : n + 1 ≤ N := (le_self_pow₀ (Nat.succ_pos n) (by decide : 3 ≠ 0)).trans h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self n) hle h
  obtain ⟨X, _, _, hX, hEX⟩ := (hu α hα hten V hV n hn).2 N hlow hhigh
  have hmem : energy V X - N * bulk V ∈ excesses V N := ⟨X, hX, rfl⟩
  have hne : (excesses V N).Nonempty := ⟨_, hmem⟩
  have hbound : c * (N : ℝ) ^ ((2 : ℝ) / 3) ∈ lowerBounds (excesses V N) := by
    rintro t ⟨Y, hY, rfl⟩
    have hpos : Y.Nonempty := Finset.card_pos.mp (hY.symm ▸ hN : 1 ≤ Y.card)
    simpa only [hY] using hl α hα (lt_min ha' hten) V hV Y hpos
  have hbb : BddBelow (excesses V N) := ⟨_, hbound⟩
  exact ⟨hne, hbb, le_csInf hne hbound, (csInf_le hbb hmem).trans ((le_abs_self _).trans hEX)⟩

end Fcc
