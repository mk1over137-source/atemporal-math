/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePull

/-! # Restricting ordered crossing data to the active prefix -/

open Function CassonGauss
namespace ShuffleCS
noncomputable section

variable {ι κ A B C D : Type*} [LinearOrder ι] [LinearOrder κ]
    (u : ι ↪o κ)

/-- All unused blocks retain their original internal order. -/
def pad (x : ι → Bool) : κ → Bool :=
  Function.extend u x (fun _ => true)

theorem pad_assemble (e : (A ⊕ B ⊕ C ⊕ D) ↪ ι) (x : ι → Bool)
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool) :
    pad u (assemble e x a b c d) =
      assemble (e.trans u.toEmbedding) (pad u x) a b c d := by
  funext i
  by_cases hi : ∃ z, u z = i
  · obtain ⟨z,rfl⟩ := hi
    rw [pad,u.injective.extend_apply]
    by_cases hz : ∃ t, e t = z
    · obtain ⟨t,rfl⟩ := hz
      rw [assemble, e.injective.extend_apply]
      exact ((e.trans u.toEmbedding).injective.extend_apply _ _ _).symm
    have hm : ¬∃ t, (e.trans u.toEmbedding) t = u z := by
      rintro ⟨t,ht⟩
      exact hz ⟨t,u.injective ht⟩
    simp only [assemble,extend_apply' _ _ _ hz,extend_apply' _ _ _ hm,pad,u.injective.extend_apply]
  have hm : ¬∃ t, (e.trans u.toEmbedding) t = i := by
    rintro ⟨t,ht⟩
    exact hi ⟨e t,ht⟩
  simp only [assemble,pad,extend_apply' _ _ _ hm,extend_apply' _ _ _ hi]

variable [Fintype κ] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem of_prefix (e : (A ⊕ B ⊕ C ⊕ D) ↪ ι) (x : ι → Bool)
    {R : Exchange.Cube κ} {X Y : κ → κ → Bool → Bool → ℝ}
    (hR : Short R) (K : A → B → C → D → ℝ)
    (h : ∀ i j k l, ∃ q : Quad ι, (positions e i j k l).toFinset = slots q ∧
      CassonGauss.mixed (X (u (q 0)) (u (q 2))) *
        CassonGauss.mixed (Y (u (q 1)) (u (q 3))) = K i j k l) :
    Entries (fun a b c d => (R + ordered X Y) (pad u (assemble e x a b c d))) K := by
  simp only [pad_assemble]
  apply of_ordered _ _ hR
  intro i j k l
  obtain ⟨q,hq,he⟩ := h i j k l
  refine ⟨q.trans u,?_,he⟩
  have hm := congrArg (Finset.map u.toEmbedding) hq
  simpa [positions,slots] using hm

end
end ShuffleCS
