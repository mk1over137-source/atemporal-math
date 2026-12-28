-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from v3 (88417dd9481d309e49e7894b95a5f721a6781aad) on 27 December 2026.
-- Selected the layer proof, changed namespace and imports, and ported to Lean 4.37.1.
-- See third-party/goel/ for LICENSE, LICENSE-APACHE and NOTICE.
module

public import FccGoelSites

@[expose] public section
noncomputable section
open Set Metric
namespace Fcc.Goel

/-- Two common contacts occur only for basal contacts in the hexagonal star. -/
theorem double_cap : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', B a b = 9 →
    1 < ((Star ε ε').filter fun c => B a c = 9 ∧ B b c = 9).card →
    ε' = ε ∧ a ∈ Hex ∧ b ∈ Hex := by decide +kernel

/-- Two basal contacts generate the hexagon. -/
theorem hex_eq : ∀ a ∈ Hex, ∀ b ∈ Hex, B a b = 9 → Hex = {a, -a, b, -b, a - b, b - a} := by
  decide +kernel

theorem card_star : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (Star ε ε').card = 12 := by decide +kernel

/-- In a star, the antipode of a contact is a contact for basal vectors and in the cubic case. -/
theorem star_antipode : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ), ∀ Δ ∈ Star ε ε',
    (-Δ ∈ Star ε ε' ↔ Δ ∈ Hex ∨ ε' = -ε) := by decide +kernel

theorem starF_neg {v : E3} (hv : v ∈ starF) : -v ∈ starF := by
  obtain ⟨Δ, hΔ, rfl⟩ := hv
  exact ⟨-Δ, (star_antipode 1 (by decide) (-1) (by decide) Δ hΔ).mpr (Or.inr rfl), pos_neg Δ⟩

variable {σ : ℤ → ZMod 3} {P Δ : Z3}

theorem site_add_iff (hP : P ∈ Site σ) : P + Δ ∈ Site σ ↔
    (Δ.1 : ZMod 3) = σ (P.2.2 + Δ.2.2) - σ P.2.2 ∧
    (Δ.2.1 : ZMod 3) = σ (P.2.2 + Δ.2.2) - σ P.2.2 := by
  obtain ⟨h1, h2⟩ := hP
  constructor
  · rintro ⟨h3, h4⟩
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at h3 h4
    rw [h1] at h3
    rw [h2] at h4
    exact ⟨eq_sub_of_add_eq' h3, eq_sub_of_add_eq' h4⟩
  · rintro ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; rw [h1, h3]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; rw [h2, h4]; ring

theorem rebase_adj (h : Adj σ) (i : ℤ) : Adj fun j => σ (i + j) - σ i := by
  intro j he
  refine h (i + j) ?_
  have := sub_left_injective he
  rwa [← add_assoc] at this

theorem rebase_site (hP : P ∈ Site σ) {Q : Z3} :
    Q ∈ Site (fun j => σ (P.2.2 + j) - σ P.2.2) ↔ P + Q ∈ Site σ := (site_add_iff hP).symm

/-- A packing of layers seen from one of its sites is again a packing of layers. -/
theorem rebase (hP : P ∈ Site σ) : (fun y => y - pos P) '' Bar σ
    = Bar (fun j => σ (P.2.2 + j) - σ P.2.2) := by
  ext x
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    exact ⟨Q - P, (rebase_site hP).mpr (by rwa [add_sub_cancel]), pos_sub Q P⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, ⟨_, (rebase_site hP).mp hQ, rfl⟩, by simp only [pos_add, add_sub_cancel_left]⟩

end Fcc.Goel
