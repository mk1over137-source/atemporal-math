module

public import FccGoelStack
public import FccCompact

/-! P09. Translate Goel's integer layer coordinates into the frozen
specification. The only star classification used is Hales's all-sites theorem. -/

public section

namespace Fcc

private theorem positionLayer (σ : ℤ → ZMod 3) (i j k : ℤ) :
    Goel.pos (3 * i + ((σ k).val : ℤ), 3 * j + ((σ k).val : ℤ), k) =
      layerPoint σ k i j := by
  have hv : (σ k).val = Fin.val (n := 3) (σ k) := rfl
  apply Goel.ext_three <;> simp [layerPoint, hv] <;> ring

/-- The two layer conventions describe the same embedded set. -/
theorem sameLayers (σ : ℤ → ZMod 3) : Goel.Bar σ = barlow σ := by
  ext z
  constructor
  · rintro ⟨⟨p, q, k⟩, ⟨hp, hq⟩, rfl⟩
    obtain ⟨i, hi⟩ := Goel.exists_eq_val_add (σ k) hp
    obtain ⟨j, hj⟩ := Goel.exists_eq_val_add (σ k) hq
    simp only at hi hj
    rw [hi, hj]
    exact ⟨k, i, j, positionLayer σ i j k⟩
  rintro ⟨k, i, j, rfl⟩
  exact ⟨_, ⟨Goel.cast_val_add (σ k) i, Goel.cast_val_add (σ k) j⟩,
    positionLayer σ i j k⟩

/-- Hales classifies contact stars. Goel's separate layer argument gives
a single global frame for the limiting packing. -/
theorem classifiedOfHales (hh : Goel.Hales12) (Y : Set Point) (hy : 0 ∈ Y)
    (hs : Y.Pairwise (fun a b => 1 ≤ dist a b))
    (ht : ∀ y ∈ Y, (star Y y).ncard = 12) :
    ∃ (σ : ℤ → Fin 3) (A : OrthogonalMap), stacking σ ∧ Y = A '' barlow σ := by
  have hz (y : Point) (h : y ∈ Y) : {x ∈ Y | dist y x = 1}.ncard = 12 := by
    simpa only [star, dist_comm y] using ht y h
  obtain ⟨σ, g, hσ, h₀, h⟩ := Goel.barlow_of_stars hs (hh Y ⟨0, hy⟩ hs hz) hy
  refine ⟨σ, g.symm, ⟨h₀, hσ⟩, ?_⟩
  rw [← sameLayers σ, ← h, Set.image_image]
  simp

end Fcc
