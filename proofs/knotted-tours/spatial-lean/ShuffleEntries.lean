/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleWalk

/-! # Evaluating the four whole-role differences from single-site coefficients -/
open Finset
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {A B C D S T : Type*}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- The scalar cube obtained by fixing the two order variables. -/
def slice (f : Six (A → Bool) (B → Bool) (C → Bool) (D → Bool) S T → ℝ) (s : S) (t : T)
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool) :=
  f (a,b,c,d,s,t)

/-- Constant four-coordinate mixed differences, at arbitrary background bits. -/
def Entries (f : (A → Bool) → (B → Bool) → (C → Bool) → (D → Bool) → ℝ)
    (K : A → B → C → D → ℝ) : Prop :=
  ∀ i j k l a b c d,
    delta (edge l d) (delta (edge k c) (delta (edge j b) (delta (edge i a) f))) = K i j k l

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem four_entries (f : Six (A → Bool) (B → Bool) (C → Bool) (D → Bool) S T → ℝ)
    (p : Copies (A → Bool) (B → Bool) (C → Bool) (D → Bool) S T)
    (s : S) (t : T) (K : A → B → C → D → ℝ)
    (h : Entries (slice f s t) K) :
    four f p s t = ∑ i, ∑ j, ∑ k, ∑ l,
      change p.1 i * change p.2.1 j * change p.2.2.1 k * change p.2.2.2.1 l * K i j k l := by
  obtain ⟨a,ha⟩ := split_vector (V := (B → Bool) → (C → Bool) → (D → Bool) → ℝ) p.1
  obtain ⟨b,hb⟩ := split_vector (V := (C → Bool) → (D → Bool) → ℝ) p.2.1
  obtain ⟨c,hc⟩ := split_vector (V := (D → Bool) → ℝ) p.2.2.1
  obtain ⟨d,hd⟩ := split_vector (V := ℝ) p.2.2.2.1
  change delta p.2.2.2.1 (delta p.2.2.1 (delta p.2.1 (delta p.1 (slice f s t)))) = _
  rw [ha]
  simp only [map_sum,map_smul]
  simp_rw [hb]
  simp only [map_sum,map_smul]
  simp_rw [hc]
  simp only [map_sum,map_smul]
  simp_rw [hd]
  unfold Entries at h
  simp only [Finset.smul_sum, h]
  simp only [smul_eq_mul, mul_assoc]

end
end ShuffleCS
