/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleRoles
import ShuffleAcross

/-! # From two crossing arrays to the entrywise order identity -/

open Function Equiv CassonGauss
namespace ShuffleCS
noncomputable section

variable {n N L k : ℕ} (h : L*3*k ≤ n) (s t : Fin L → Bool) (π : Perm (Fin n))
    {B : ℕ} (u : Fin (n+N) ↪o Fin B) (X Y : PairData B)

theorem local_entries {R : Exchange.Cube (Fin B)} (hR : Short R)
    (x : Fin (n+N) → Bool) :
    let e := ShuffleCS.slots h
    let ρ := arrange e s t π
    Entries (fun a b c d => (R + ordered (fun i j => X (spread u ρ i) (spread u ρ j))
      (fun i j => Y (spread u ρ i) (spread u ρ j)))
        (pad u (assemble (roleSlot e s t) x a b c d)))
      (fun a b c d => opposite (across (active u X)) (finalPair (active u Y)) s t a.1 b.1 c.1
        (π (e (0,a))) (π (e (1,b))) (π (e (2,c))) d) := by
  apply of_prefix u _ _ hR
  intro i j z v
  simp only [spread_apply]
  exact across_slots h s t π (active u X) (active u Y) i j z v
    (positions_nodup (roleSlot (ShuffleCS.slots h) s t) i j z v)

end
end ShuffleCS
