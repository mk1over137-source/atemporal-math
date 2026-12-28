-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Covering
import ExcludesB1
import ExcludesB2
import ExcludesB3
import ExcludesB4

-- Credit: @bigdog69-lab

namespace PairCertificate

theorem atomB1 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H1 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H1
  intro step start bound allowed certify roll label score x b hx hm hb hd hhi
  have hq : (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 12 := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 12))) (fun i => 1162 ≤ x i)
  exact RingsCheck.GroupB1.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, Nat.zero_le _, fun _ => hhi⟩

theorem atomB2 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H2 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H2
  intro step start bound allowed certify roll label score x b hx hm hb hd hlo hhi
  have hq : (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 12 := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 12))) (fun i => 1162 ≤ x i)
  exact RingsCheck.GroupB2.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun _ => hhi⟩

theorem atomB3 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H3 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H3
  intro step start bound allowed certify roll label score x b hx hm hb hd hlo hhi
  have hq : (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 12 := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 12))) (fun i => 1162 ≤ x i)
  exact RingsCheck.GroupB3.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun _ => hhi⟩

theorem atomB4 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H4 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.H4
  intro step start bound allowed certify roll label score x b hx hm hb hd hlo
  have hq : (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 12 := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 12))) (fun i => 1162 ≤ x i)
  exact RingsCheck.GroupB4.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun hh => (Nat.lt_irrefl 256 hh).elim⟩

theorem step2 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2.H2 :=
  OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1.main atomB1 atomB2 atomB3 atomB4

#print axioms step2

end PairCertificate
