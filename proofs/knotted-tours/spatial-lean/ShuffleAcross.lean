/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleRelabel

/-! # Evaluation of the interleaved coefficient in the shuffled order -/

open Equiv
namespace ShuffleCS
noncomputable section

variable {n N L k : ℕ} (h : L*3*k ≤ n) (s t : Fin L → Bool) (π : Perm (Fin n))
    (X Y : PairData (n+N))

theorem across_slots (a b c : Fin L × Fin k) (d : Fin N)
    (hne : [firstSlot (slots h) s t 0 a, firstSlot (slots h) s t 1 b,
      firstSlot (slots h) s t 2 c, d.natAdd n].Nodup) :
    let e := slots h
    let ρ := arrange e s t π
    ∃ q : CassonGauss.Quad (Fin (n+N)),
      [firstSlot e s t 0 a, firstSlot e s t 1 b, firstSlot e s t 2 c, d.natAdd n].toFinset =
        CassonGauss.slots q ∧
      CassonGauss.mixed (reindex ρ X (q 0) (q 2)) *
        CassonGauss.mixed (reindex ρ Y (q 1) (q 3)) =
      opposite (across X) (finalPair Y) s t a.1 b.1 c.1
        (π (e (0,a))) (π (e (1,b))) (π (e (2,c))) d := by
  apply sort_three _ _ _ _ _ _ _ _ _ _ _ _ _
    (first_lt s t h (by decide) a b) (first_lt s t h (by decide) a c)
    (first_lt s t h (by decide) b c) hne
    (first_lt_last _ _ _ _ _ _) (first_lt_last _ _ _ _ _ _) (first_lt_last _ _ _ _ _ _)
  all_goals simp only [reindex,relabel_first,relabel_right,across,finalPair]

end
end ShuffleCS
