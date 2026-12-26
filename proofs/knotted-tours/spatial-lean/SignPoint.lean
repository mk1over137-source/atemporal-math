/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SignRank
import FiniteAtoms

open Finset Function
open scoped symmDiff
noncomputable section
namespace SignWalsh

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {F : Finset ι → ℝ} {d r : ℕ}

lemma levels (g : Finset ι → ℝ) :
    ∑ k ∈ range (Fintype.card ι),
      (∑ i ∈ univ.filter (fun i : Finset ι => #i ≤ k),
        ∑ j ∈ univ.filter (fun j : Finset ι => k < #j), coeff g (i ∆ j)^2)
    = ∑ S, crossings S * coeff g S ^ 2 := by
  simp only [sum_filter,ite_sum_zero]
  rw [sum_comm]
  simp_rw [sum_comm (s:=range (Fintype.card ι))]
  have h (i j : Finset ι) : ∑ k ∈ range (Fintype.card ι),
      (if #i ≤ k then if k < #j then coeff g (i ∆ j)^2 else 0 else 0) =
      ((#j - #i : ℕ) : ℝ) * coeff g (i ∆ j)^2 := by
    have h' : (range (Fintype.card ι)).filter (fun k => #i ≤ k ∧ k < #j) = Ico #i #j := by
      ext k
      have := card_le_univ j
      simp; omega
    simp_rw [← ite_and]
    rw [← sum_filter,h',sum_const,nsmul_eq_mul,Nat.card_Ico]
  simp_rw [h]
  simp only [crossings,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_shift i (fun j => ((#j - #i : ℕ) : ℝ) * coeff g (i ∆ j)^2)]
  apply sum_congr rfl
  intro S _
  rw [symmDiff_comm S i,symmDiff_symmDiff_cancel_left]

omit [DecidableEq ι] in
lemma slices_bound (d : ℕ) :
    ∑ k ∈ range (Fintype.card ι), ((#{i : Finset ι | #i ≤ k} : ℝ)
      - #{i : Finset ι | #i + d ≤ k}) ≤ Fintype.card (Finset ι) * (d : ℝ) := by
  simp_rw [← sum_boole,← sum_sub_distrib]
  rw [sum_comm]
  have ht (i : Finset ι) (_ : i ∈ univ) :
      ∑ k ∈ range (Fintype.card ι), ((if #i ≤ k then 1 else 0 : ℝ) -
        if #i + d ≤ k then 1 else 0) ≤ d := by
    have e (k : ℕ) : (if #i ≤ k then 1 else 0 : ℝ) - (if #i + d ≤ k then 1 else 0)
        = if #i ≤ k ∧ k < #i+d then 1 else 0 := by split_ifs <;> first | norm_num; done | omega
    simp_rw [e]
    rw [sum_boole]
    have h : (range (Fintype.card ι)).filter (fun k => #i ≤ k ∧ k < #i+d) ⊆ Ico #i (#i+d) :=
      fun k hk => mem_Ico.mpr (mem_filter.mp hk).2
    exact_mod_cast (card_le_card h).trans (by simp)
  simpa using sum_le_sum ht

theorem spectral (hF : Degree F d) (u : ℝ) :
    ∑ S, Real.sqrt ((#S : ℝ) / 2) * coeff (phase F u) S ^ 2 ≤ 2 * d := by
  have h := sum_le_sum (s:=range (Fintype.card ι))
    fun k _ => le_sub_iff_add_le.mpr (boundary hF u k)
  rw [levels] at h
  have hh := h.trans (slices_bound d)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Finset ι) by positivity)
  rw [mul_sum]
  have hb := sum_le_sum (s:=univ) fun S _ =>
    mul_le_mul_of_nonneg_right (crossings_lower S) (sq_nonneg (coeff (phase F u) S))
  simp only [mul_assoc,← mul_sum] at hb
  rw [←mul_sum]
  linarith

omit [Fintype ι] in
lemma char_sum_zero (B S : Finset ι) (h : ¬ Disjoint B S) :
    ∑ T ∈ B.powerset, chi S T = 0 := by
  obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp h
  have e : ∑ T ∈ B.powerset, chi S T = ∑ T ∈ B.powerset, chi S (T ∆ {i}) := by
    symm
    apply sum_equiv (symmDiff_left_involutive {i}).toPerm
    · intro t
      change t ∈ B.powerset ↔ t ∆ {i} ∈ B.powerset
      simp only [mem_powerset]
      have hh (t : Finset ι) (ht : t ⊆ B) : t ∆ {i} ⊆ B :=
        symmDiff_subset_union.trans (union_subset ht (singleton_subset_iff.mpr hi))
      exact ⟨hh t, fun ht => by simpa using hh _ ht⟩
    · intros; rfl
  simp_rw [chi_shift S _ {i},chi_single,ite_eq_left hs,mul_neg_one,sum_neg_distrib] at e
  linarith

omit [Fintype ι] in
private lemma block_char (B S : Finset ι) :
    ∑ T ∈ B.powerset, (2 * (1 - chi S T)) =
      2 * (2:ℝ)^#B * (if Disjoint B S then 0 else 1) := by
  split
  next h =>
    have h' (T) (ht : T ∈ B.powerset) : chi S T = 1 := by
      simp [chi,disjoint_iff_inter_eq_empty.mp (h.symm.mono_right (mem_powerset.mp ht))]
    simp [sum_eq_zero (s:=B.powerset) (f:=fun T=> 2*(1-chi S T)) (fun T h => by simp [h' T h])]
  next h =>
    rw [← mul_sum,sum_sub_distrib,char_sum_zero B S h]
    simp

/-- Sum of squared differences under all toggles in a block. -/
def energySum (f : Finset ι → ℝ) (B : Finset ι) :=
  ∑ T ∈ B.powerset, ∑ x, (f x - f (x ∆ T)) ^ 2

lemma energy_formula (f : Finset ι → ℝ) (B : Finset ι) :
    energySum f B = Fintype.card (Finset ι) * (2 * (2:ℝ)^#B) *
      ∑ S, coeff f S ^ 2 * (if Disjoint B S then 0 else 1) := by
  simp_rw [energySum,energy,← mul_sum _ _ (Fintype.card (Finset ι) : ℝ)]
  rw [sum_comm,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum,block_char]
  ring

/-- Signed sum over a fibre containing one full block of maximal degree. -/
theorem block_coefficient (hF : Degree F d) {B : Finset ι}
    (hb : #B = d) (x : Finset ι) :
    ∑ T ∈ B.powerset, F (x ∆ T) * chi B T =
      (2:ℝ)^#B * (coeff F B * chi B x) := by
  conv_lhs => enter [2,T,1]; rw [← inversion F (x ∆ T)]
  simp only [sum_mul,chi_shift,← mul_assoc]
  rw [sum_comm,sum_eq_single B]
  · simp_rw [mul_assoc,← chi_mul]
    simp [chi]
  · intro S _ hS
    by_cases hs : d < #S
    · simp [hF S hs]
    have h' : ¬ Disjoint B (S ∆ B) := by
      intro hh
      have hsub : B ⊆ S := fun i hi => by
        by_contra hni
        exact disjoint_left.mp hh hi (mem_symmDiff.mpr (.inr ⟨hi,hni⟩))
      exact hS (eq_of_subset_of_card_le hsub (by omega)).symm
    simp_rw [mul_assoc,← chi_mul _ B,← mul_sum,char_sum_zero B _ h',mul_zero]
  · simp

private lemma sign_not_constant (hF : Degree F d) {B : Finset ι}
    (hb : #B = d) (hd : 0 < d) (hn : coeff F B ≠ 0) (u : ℝ) (x : Finset ι) :
    ∃ T ∈ B.powerset, F (x ∆ T) ≠ u := by
  by_contra! h
  have hx : ∑ T ∈ B.powerset, F (x ∆ T) * chi B T = 0 := by
    have h0 : ¬ Disjoint B B := by simp; exact card_pos.mp (hb.symm ▸ hd)
    simp_rw [sum_congr rfl (fun T ht => congrArg (fun a => a * chi B T) (h T ht)),
      ← mul_sum,char_sum_zero B B h0,mul_zero]
  rw [block_coefficient hF hb] at hx
  simp [chi,hn] at hx

private lemma energy_lower (hF : Degree F d) {B : Finset ι}
    (hb : #B = d) (hd : 0 < d) (hn : coeff F B ≠ 0) (u : ℝ) :
    8 * FiniteAtoms.hits F u ≤ energySum (phase F u) B := by
  let v (x : Finset ι) := if F x = u then (1 : ℝ) else 0
  let a (x T : Finset ι) := v x * (1 - v (x ∆ T))
  have hh (T : Finset ι) : (∑ x, (phase F u x - phase F u (x ∆ T)) ^ 2) =
      8 * ∑ x, a x T := by
    have e (x) : (phase F u x - phase F u (x ∆ T)) ^ 2 = 4*a x T + 4*a (x ∆ T) T := by
      simp only [a,v,phase,symmDiff_symmDiff_cancel_right]
      split_ifs <;> norm_num
    simp_rw [e,sum_add_distrib,←mul_sum,sum_shift T (fun x => a x T)]
    ring
  simp_rw [energySum,hh,←mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [FiniteAtoms.hits,← sum_boole]
  apply sum_le_sum
  intro x _
  obtain ⟨T,ht,he⟩ := sign_not_constant hF hb hd hn u x
  apply le_trans _ (single_le_sum (f:=a x) (fun T _ => by
    simp only [a,v]; split_ifs <;> norm_num) ht)
  simp [a,v,he]

omit [Fintype ι] in
lemma block_meets (B : Fin r → Finset ι) (hb : Pairwise (Disjoint on B))
    (S : Finset ι) :
    (∑ i, if Disjoint (B i) S then 0 else (1:ℝ)) ≤
      Real.sqrt (2 * r) * Real.sqrt ((#S : ℝ) / 2) := by
  let I := univ.filter fun i => ¬ Disjoint (B i) S
  have hI : #I ≤ #S := by
    let T := fun i => B i ∩ S
    have hh : (I : Set (Fin r)).PairwiseDisjoint T := fun i _ j _ hij =>
      (hb hij).mono inter_subset_left inter_subset_left
    have h : #I ≤ ∑ i ∈ I, #(T i) := by
      apply le_trans (show #I ≤ ∑ _i ∈ I, (1:ℕ) by simp)
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
      exact card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩
    rw [←card_biUnion hh] at h
    exact h.trans (card_le_card (biUnion_subset.mpr fun i _ => inter_subset_right))
  have hr : #I ≤ r := (card_le_univ I).trans (Fintype.card_fin r).le
  have e : (∑ i, if Disjoint (B i) S then 0 else (1:ℝ)) = #I := by
    simp only [I,← sum_boole,ite_not]
  rw [e, ←Real.sqrt_mul (by positivity),Real.le_sqrt (by positivity) (by positivity)]
  have hh : (#I : ℝ) * #I ≤ r * (#S : ℝ) := by exact_mod_cast Nat.mul_le_mul hr hI
  nlinarith

private lemma total_energy (hF : Degree F d) (u : ℝ)
    (B : Fin r → Finset ι) (hb : Pairwise (Disjoint on B)) (hc : ∀ i, #(B i) = d) :
    ∑ i, energySum (phase F u) (B i) ≤
      Fintype.card (Finset ι) * (2 * (2:ℝ)^d) * (Real.sqrt (2*r) * (2 * d)) := by
  simp_rw [energy_formula,hc,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (spectral hF u) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [←mul_sum,mul_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (block_meets B hb S) (sq_nonneg _)

/-- The point atom estimate for a sign polynomial with disjoint top coefficients. -/
theorem sign_point (hF : Degree F d) (u : ℝ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (B : Fin r → Finset ι) (hb : Pairwise (Disjoint on B)) (hc : ∀ i, #(B i) = d)
    (hn : ∀ i, coeff F (B i) ≠ 0) :
    FiniteAtoms.mass F u ≤ d * (2:ℝ)^(d-1) * Real.sqrt (2/r) := by
  have h := (sum_le_sum (s:=univ) fun i _ =>
    energy_lower hF (hc i) hd (hn i) u).trans (total_energy hF u B hb hc)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have e : Real.sqrt (2*r) = Real.sqrt (2/r) * r := by
    have he : (2:ℝ)*r = 2/r * (r:ℝ)^2 := by field_simp
    rw [he,Real.sqrt_mul (by positivity),Real.sqrt_sq hr'.le]
  rw [e,show (2:ℝ)^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd]] at h
  rw [FiniteAtoms.mass,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr'
  linarith

open FiniteAtoms

/-- Nonzero disjoint Walsh coefficients at degree four. -/
def Quartics (F : Finset ι → ℝ) (L : ℕ) : Prop :=
  Degree F 4 ∧ ∃ B : Fin (L/2) → Finset ι,
    Pairwise (Disjoint on B) ∧ (∀ i, #(B i) = 4) ∧ (∀ i, coeff F (B i) ≠ 0)

theorem quartic_mass {L : ℕ} (hf : Quartics F L) (u : ℝ) :
    mass F u ^ 2 ≤ 4098 * recip L := by
  have h0 : 0 ≤ mass F u := by unfold mass hits; positivity
  have h1 : mass F u ^ 2 ≤ 1 := by
    have h : mass F u ≤ 1 := by
      rw [mass,div_le_iff₀ (by positivity),one_mul,hits]
      exact_mod_cast card_le_univ _
    simpa using (sq_le_sq₀ h0 zero_le_one).mpr h
  have hm : ((L/2 : ℕ) : ℝ) * mass F u ^ 2 ≤ 2048 := by
    rcases (L/2).eq_zero_or_pos with h|h
    · simp [h]
    obtain ⟨hf,B,hb,hc,hn⟩ := hf
    have he := sign_point hf u (by decide) h B hb hc hn
    have hh := (sq_le_sq₀ h0 (by positivity)).mpr he
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    have hp : (0:ℝ) < ((L/2 : ℕ) : ℝ) := by exact_mod_cast h
    field_simp
    norm_num
  have hL : (L : ℝ) + 1 ≤ 2 * (((L/2 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show L + 1 ≤ 2*(L/2+1) by omega)
  rw [recip, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hL (sq_nonneg (mass F u))).trans
  linarith

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ} {p : unitInterval}

/-- Jensen's inequality for the exposed outcomes and the reciprocal moment bound. -/
theorem sign_recip {Z : ℕ → Ω → ℕ} (hZ : Trials Z m p) {A : Ω → Finset ι → ℝ}
    (hf : ∀ ω, Quartics (A ω) (Z m ω)) (u : ℝ) :
    ((m : ℝ)+1) * p.val * mass (Function.uncurry A) u ^2 ≤ 4098 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun ω => mass (A ω) u)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have h' := sum_le_sum (s := univ) fun ω _ => quartic_mass (hf ω) u
  rw [← mul_sum] at h'
  rw [mass_pair, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h' (by positivity)))
    (mul_nonneg (by positivity) p.property.1)).trans ?_
  have he := mul_le_mul_of_nonneg_left (success_recip hZ)
    (show (0 : ℝ) ≤ 4098 * Fintype.card Ω by positivity)
  linarith only [he]

/-- Second estimate of the earlier finite proposition, with the sign-polynomial
estimate proved above. -/
theorem sign_atom_sq {n : ℕ} (hn : 0 < n) {Z : ℕ → Ω → ℕ}
    (hZ : Trials Z (n/8) rate) {A : Ω → Finset ι → ℝ}
    (hf : ∀ ω, Quartics (A ω) (Z (n/8) ω)) (u : ℝ) :
    mass (Function.uncurry A) u ^2 < 1032696 / (5 * n) := by
  have hh := sign_recip hZ hf u
  have hm : (n : ℝ) < 8 * (((n/8 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show n < 8*(n/8+1) by omega)
  rw [lt_div_iff₀ (by positivity)]
  by_cases h : mass (Function.uncurry A) u = 0
  · rw [h]
    norm_num
  rw [show rate.val = 10/63 from rfl] at hh
  linarith [mul_lt_mul_of_pos_right hm (sq_pos_of_ne_zero h)]

end SignWalsh
