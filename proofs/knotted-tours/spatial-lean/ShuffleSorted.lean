/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleFull

/-! # Opposite pairs in the six possible traversal orders -/

open Function CassonGauss
namespace ShuffleCS
noncomputable section
variable {I D ι : Type*} [LinearOrder I] [LinearOrder ι] {n : ℕ}

/-- Four distinct positions read in increasing order. -/
def traversal (x y z v : ι) (h : x < y) (h' : y < z) (h'' : z < v) : Quad ι :=
  OrderEmbedding.ofStrictMono ![x,y,z,v] (Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · exact h
    · exact h'
    · exact h''))

theorem sort_three {x y z v : ι} (s t : I → Bool) (i j k : I)
    (a b c : Fin n) (d : D)
    (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)
    (X Y : ι → ι → Bool → Bool → ℝ)
    (hxy : x < y ↔ earlier s t i j 0 1) (hxz : x < z ↔ earlier s t i k 0 2)
    (hyz : y < z ↔ earlier s t j k 1 2)
    (hne : [x,y,z,v].Nodup) (hx : x < v) (hy : y < v) (hz : z < v)
    (h1 : CassonGauss.mixed (X x y) = l a b)
    (h2 : CassonGauss.mixed (X y x) = l b a)
    (h3 : CassonGauss.mixed (X x z) = l a c)
    (h4 : CassonGauss.mixed (X z x) = l c a)
    (h5 : CassonGauss.mixed (X y z) = l b c)
    (h6 : CassonGauss.mixed (X z y) = l c b)
    (h7 : CassonGauss.mixed (Y x v) = m a d)
    (h8 : CassonGauss.mixed (Y y v) = m b d)
    (h9 : CassonGauss.mixed (Y z v) = m c d) :
    ∃ q : Quad ι, [x,y,z,v].toFinset = slots q ∧
      CassonGauss.mixed (X (q 0) (q 2)) * CassonGauss.mixed (Y (q 1) (q 3)) =
        opposite l m s t i j k a b c d := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or] at hne
  unfold opposite
  simp only [← hxy, ← hxz, ← hyz]
  split_ifs
  · refine ⟨traversal x y z v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {x,y,z,v}
      ext; simp
    · exact congrArg₂ (· * ·) h3 h8
  · refine ⟨traversal x z y v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {x,z,y,v}
      ext; simp [or_left_comm]
    · exact congrArg₂ (· * ·) h1 h9
  · refine ⟨traversal z x y v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {z,x,y,v}
      ext; simp [or_left_comm]
    · exact congrArg₂ (· * ·) h6 h7
  · refine ⟨traversal y x z v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {y,x,z,v}
      ext; simp [or_left_comm]
    · exact congrArg₂ (· * ·) h5 h7
  · refine ⟨traversal y z x v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {y,z,x,v}
      ext; simp [or_left_comm]
    · exact congrArg₂ (· * ·) h2 h9
  · refine ⟨traversal z y x v (by grind) (by grind) (by grind), ?_, ?_⟩
    · change _ = {z,y,x,v}
      ext; simp [or_left_comm]
    · exact congrArg₂ (· * ·) h4 h8

end
end ShuffleCS
