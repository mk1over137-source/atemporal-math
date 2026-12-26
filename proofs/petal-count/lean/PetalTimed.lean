/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import Mathlib.Data.Fintype.Perm

namespace PetalUpper

/-- Every point strictly between endpoints belongs to an earlier deletion. -/
def Ordered {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n)) : Prop :=
  ∀ x y : Fin n × Bool, e x < e y → e y < e (x.1, !x.2) → y.1 < x.1

/-- A single time assignment respects both linear orders. -/
def Timed {n : ℕ} (w : Equiv.Perm (Fin (2*n))) : Prop :=
  ∃ e : Fin n × Bool ≃ Fin (2*n), Ordered e ∧ Ordered (e.trans w)

end PetalUpper
