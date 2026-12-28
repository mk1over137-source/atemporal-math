-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Counting
import Small1
import Small2
import Small3
import Small4

-- Credit: @bigdog69-lab

namespace PairCertificate

theorem atomA1 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H1 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H1
  intro step start bound allowed certify roll label score x b hx hq hm hb hd hhi
  exact RingsCheck.Small.GroupA1.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, Nat.zero_le _, fun _ => hhi⟩

theorem atomA2 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H2 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H2
  intro step start bound allowed certify roll label score x b hx hq hm hb hd hlo hhi
  exact RingsCheck.Small.GroupA2.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun _ => hhi⟩

theorem atomA3 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H3 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H3
  intro step start bound allowed certify roll label score x b hx hq hm hb hd hlo hhi
  exact RingsCheck.Small.GroupA3.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun _ => hhi⟩

theorem atomA4 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H4 := by
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.H4
  intro step start bound allowed certify roll label score x b hx hq hm hb hd hlo
  exact RingsCheck.Small.GroupA4.excludes x b ⟨⟨hx, hq, hm, hb, hd⟩, hlo, fun hh => (Nat.lt_irrefl 256 hh).elim⟩

theorem step1 : OMA.R_touching_close_packed_atoms_share_four_neighbours_R2.H1 :=
  OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1.main atomA1 atomA2 atomA3 atomA4

#print axioms step1

end PairCertificate
