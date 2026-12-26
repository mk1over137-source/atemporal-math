/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SignPoint

/-!
# Mixed differences and point probabilities

A subset x gives the coordinates carrying negative signs.
Taking a difference along B sums over all toggles of bits of B with
alternating signs. Changing the base point within that fibre changes
at most the sign of the difference.
-/

open Finset Function SignWalsh FiniteAtoms
open scoped symmDiff
noncomputable section
namespace MixedWalsh

variable {ι : Type*} [DecidableEq ι] {F : Finset ι → ℝ} {d : ℕ}

/-- Unnormalized mixed difference, with 16 terms for a four-coordinate block. -/
def diff (F : Finset ι → ℝ) (B x : Finset ι) : ℝ :=
  ∑ T ∈ B.powerset, (-1:ℝ) ^ #T * F (x ∆ T)

private lemma alt (B T : Finset ι) (hT : T ∈ B.powerset) :
    chi B T = (-1:ℝ) ^ #T := by
  simp [chi, inter_eq_right.mpr (mem_powerset.mp hT)]

private lemma toggle_sum (B S : Finset ι) :
    ∑ T ∈ B.powerset, (-1:ℝ)^#T * chi S T =
      if B ⊆ S then (2:ℝ)^#B else 0 := by
  split
  next h =>
    have e : ∑ T ∈ B.powerset, (-1:ℝ)^#T * chi S T = ∑ _T ∈ B.powerset, (1:ℝ) := by
      apply sum_congr rfl
      intro T hT
      rw [← alt S T (mem_powerset.mpr ((mem_powerset.mp hT).trans h)), ← sq, chi_sq]
    simp [e]
  next h =>
    have hh : ¬ Disjoint B (B ∆ S) := by
      intro hd
      apply h
      intro i hi
      by_contra hn
      exact disjoint_left.mp hd hi (mem_symmDiff.mpr (.inl ⟨hi,hn⟩))
    rw [← char_sum_zero B _ hh]
    apply sum_congr rfl
    intro T hT
    rw [chi_mul, alt B T hT]

variable [Fintype ι]

private lemma coeff_translate (F : Finset ι → ℝ) (T S : Finset ι) :
    coeff (fun x => F (x ∆ T)) S = chi S T * coeff F S := by
  unfold coeff
  rw [← sum_shift T (fun x => F (x ∆ T) * chi S x), mul_div_assoc',mul_sum]
  apply congrArg (fun q => q / (Fintype.card (Finset ι) : ℝ))
  apply sum_congr rfl
  intro x _
  rw [symmDiff_symmDiff_cancel_right,chi_shift]
  ring

/-- The mixed difference removes exactly the frequencies not containing the block. -/
theorem coeff_diff (F : Finset ι → ℝ) (B S : Finset ι) :
    coeff (diff F B) S = if B ⊆ S then (2:ℝ)^#B * coeff F S else 0 := by
  have h : coeff (diff F B) S =
      ∑ T ∈ B.powerset, (-1:ℝ)^#T * coeff (fun x => F (x ∆ T)) S := by
    simp only [coeff,diff,sum_mul,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
    simp only [mul_assoc]
  simp_rw [h, coeff_translate, ← mul_assoc, ← sum_mul, toggle_sum]
  split <;> simp

/-- Testing just the differences of order d+1 determines the degree promise. -/
theorem degree_iff : Degree F d ↔ ∀ B : Finset ι, #B = d+1 → ∀ x, diff F B x = 0 := by
  constructor
  · intro h B hB x
    rw [← inversion (diff F B) x]
    apply sum_eq_zero
    intro S _
    rw [coeff_diff]
    split
    next hs =>
      have he := card_le_card hs
      rw [h S (by omega),mul_zero,zero_mul]
    next => rw [zero_mul]
  · intro h S hS
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hS
    have he := coeff_diff F B S
    rw [ite_eq_left hb] at he
    have hz : coeff (diff F B) S = 0 := by simp [coeff,h B hc]
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (by positivity)

/-- At the top degree the mixed difference has a single possible Walsh frequency. -/
theorem top_diff (h : Degree F d) {B : Finset ι} (hb : #B = d) (x : Finset ι) :
    diff F B x = (2:ℝ)^d * coeff F B * chi B x := by
  rw [←inversion (diff F B) x,sum_eq_single B]
  · simp [coeff_diff,hb]
  · intro S _ hs
    rw [coeff_diff]
    split
    next hbs =>
      have hc : #B < #S := card_lt_card ⟨hbs,fun h' => hs (Subset.antisymm h' hbs)⟩
      rw [h S (by omega),mul_zero,zero_mul]
    next => rw [zero_mul]
  · simp

/-- Toggling some of the coordinates already varied merely changes the sign. -/
theorem rebase (F : Finset ι → ℝ) {T B : Finset ι} (hT : T ⊆ B) (x : Finset ι) :
    diff F B (x ∆ T) = chi B T * diff F B x := by
  rw [← inversion (diff F B) (x ∆ T),← inversion (diff F B) x,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [coeff_diff,chi_shift]
  split
  next hs =>
    rw [alt S T (mem_powerset.mpr (hT.trans hs)), alt B T (mem_powerset.mpr hT)]
    ring
  next => simp

/-- It is enough to start each test with the varied coordinates in their positive state. -/
theorem degree_test (h : ∀ B : Finset ι, #B = d+1 → ∀ x, Disjoint x B → diff F B x = 0) :
    Degree F d := by
  apply degree_iff.mpr
  intro B hB x
  have hd : Disjoint (x \ B) B := by simp [disjoint_left]
  have he : (x \ B) ∆ (x ∩ B) = x := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_inter]
    tauto
  have hm := rebase F (inter_subset_right (s₁:=x) (s₂:=B)) (x \ B)
  rwa [he,h B hB _ hd,mul_zero] at hm

/-- The hypotheses on the four- and five-dimensional faces at a fixed exposed outcome.
A single nonvanishing fourth difference on each chosen block suffices. -/
def Faces (F : Finset ι → ℝ) (L : ℕ) : Prop :=
  (∀ B : Finset ι, #B = 5 → ∀ x, Disjoint x B → diff F B x = 0) ∧
    ∃ B : Fin (L/2) → Finset ι,
      Pairwise (Disjoint on B) ∧ (∀ i, #(B i) = 4) ∧ ∀ i, ∃ x, diff F (B i) x ≠ 0

theorem quartics_of_faces {L : ℕ} (h : Faces F L) : Quartics F L := by
  obtain ⟨hv,B,hp,hb,hn⟩ := h
  have hf : Degree F 4 := degree_test hv
  refine ⟨hf,B,hp,hb,fun i hz => ?_⟩
  obtain ⟨x,hx⟩ := hn i
  apply hx
  rw [top_diff hf (hb i),hz,mul_zero,zero_mul]

omit [Fintype ι] in
private lemma one_miss (u : ℝ) (B : Finset ι) (hb : #B = 4)
    (hd : ∀ x, diff F B x ≠ 0) (x : Finset ι) :
    1 ≤ ∑ T ∈ B.powerset, (1 - if F (x ∆ T) = u then (1 : ℝ) else 0) := by
  have he : ∃ T ∈ B.powerset, F (x ∆ T) ≠ u := by
    by_contra! h
    apply hd x
    have hv : ¬ Disjoint B B := by simp; exact card_pos.mp (by omega)
    calc
      _ = ∑ T ∈ B.powerset, chi B T * u := sum_congr rfl fun T hT => by
        rw [h T hT, alt B T hT]
      _ = 0 := by rw [←sum_mul,char_sum_zero B _ hv,zero_mul]
  obtain ⟨T,hT,ht⟩ := he
  have hn (R : Finset ι) (_ : R ∈ B.powerset) :
      0 ≤ 1 - if F (x ∆ R) = u then (1 : ℝ) else 0 := by split <;> norm_num
  simpa [ht] using single_le_sum hn hT

private lemma loss_four (u : ℝ) (B : Finset ι) (hb : #B = 4)
    (hd : ∀ x, diff F B x ≠ 0) : 1 ≤ 16 * (1 - mass F u) := by
  have h := sum_le_sum (s:=univ) fun x _ => one_miss u B hb hd x
  rw [sum_comm] at h
  have e (T : Finset ι) :
      (∑ x : Finset ι, (1 - if F (x ∆ T) = u then (1:ℝ) else 0)) =
      Fintype.card (Finset ι) - hits F u := by
    rw [sum_shift T (fun x => (1 - if F x = u then (1:ℝ) else 0))]
    simp [sum_sub_distrib,hits]
  simp_rw [e] at h
  simp only [sum_const,nsmul_eq_mul,card_univ,card_powerset,hb,mul_one] at h
  rw [mass,mul_sub,mul_one,←mul_div_assoc,le_sub_comm,div_le_iff₀ (by positivity)]
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at h
  linarith

private lemma conditional_loss {L : ℕ} (h : Faces F L) (u : ℝ) :
    (if 2 ≤ L then (1:ℝ) else 0) ≤ 16 * (1 - mass F u) := by
  split
  next hL =>
    obtain ⟨hf,B,_,hb,hn⟩ := quartics_of_faces h
    let i : Fin (L/2) := ⟨0,by omega⟩
    apply loss_four u (B i) (hb i)
    intro x
    rw [top_diff hf (hb i)]
    have hc : chi (B i) x ≠ 0 := by
      intro he
      have := chi_sq (B i) x
      simp [he] at this
    exact mul_ne_zero (mul_ne_zero (by positivity) (hn i)) hc
  next =>
    have hh : mass F u ≤ 1 := by
      rw [mass,div_le_iff₀ (by positivity),one_mul,hits]
      exact_mod_cast card_le_univ _
    linarith

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The two explicit point bounds using only trial counts and mixed differences. -/
theorem finiteprop {n : ℕ} (hn : 0 < n) {Z : ℕ → Ω → ℕ} (hZ : Trials Z (n/8) rate)
    {A : Ω → Finset ι → ℝ} (hA : ∀ ω, Faces (A ω) (Z (n/8) ω)) (u : ℝ) :
    tail (n/8) / 16 ≤ 1 - mass (Function.uncurry A) u ∧
    mass (Function.uncurry A) u ^ 2 < 1032696 / (5 * n) := by
  refine ⟨?_,sign_atom_sq hn hZ (fun ω => quartics_of_faces (hA ω)) u⟩
  have h := sum_le_sum (s := univ) (fun ω _ => conditional_loss (hA ω) u)
  rw [sum_boole, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [mass_pair, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [success_tail hZ]

/-- The paper takes the supremum over integer values of the invariant. -/
def pStar {X : Type*} [Fintype X] (A : X → ℝ) : ℝ :=
  ⨆ u : ℤ, mass A u

/-- Both estimates of the earlier finite proposition for the supremum. -/
theorem pStar_bounds {n : ℕ} (hn : 0 < n) {Z : ℕ → Ω → ℕ} (hZ : Trials Z (n/8) rate)
    {A : Ω → Finset ι → ℝ} (hA : ∀ ω, Faces (A ω) (Z (n/8) ω)) :
    tail (n/8) / 16 ≤ 1 - pStar (Function.uncurry A) ∧
    pStar (Function.uncurry A) ^ 2 ≤ 1032696 / (5 * n) := by
  constructor
  · rw [le_sub_comm]
    exact ciSup_le (fun u => le_sub_comm.mp (finiteprop hn hZ hA u).1)
  · have hh : 0 ≤ pStar (Function.uncurry A) := by
      apply Real.iSup_nonneg
      intro u
      unfold mass hits
      positivity
    have h : pStar (Function.uncurry A) ≤ Real.sqrt (1032696 / (5 * n)) :=
      ciSup_le (fun u => Real.le_sqrt_of_sq_le (finiteprop hn hZ hA u).2.le)
    exact ((sq_le_sq₀ hh (Real.sqrt_nonneg _)).mpr h).trans_eq (Real.sq_sqrt (by positivity))

private lemma away {X K : Type*} [Fintype X] [Nonempty X] [DecidableEq K] (f : X → K)
    (I : K → ℤ) (k : K) :
    1 - mass (fun x => (I (f x) : ℝ)) (I k) ≤ (#{x | f x ≠ k} : ℝ) / Fintype.card X := by
  have h : ({x | f x = k} : Finset X) ⊆ ({x | (I (f x) : ℝ) = I k} : Finset X) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, by rw [(mem_filter.mp hx).2]⟩
  have hc : (Fintype.card X : ℝ) ≤ (#{x | (I (f x) : ℝ) = I k} : ℝ) + #{x | f x ≠ k} := by
    exact_mod_cast (show Fintype.card X ≤ #{x | (I (f x) : ℝ) = I k} + #{x | f x ≠ k} from
      (card_univ.symm.trans (card_filter_add_card_filter_not (fun x => f x = k)).symm).le.trans
        (Nat.add_le_add_right (card_le_card h) _))
  rw [sub_le_iff_le_add, mass, hits, ← add_div, le_div_iff₀ (by positivity), one_mul]
  exact hc.trans_eq (add_comm _ _)

/-- Take k to be the unknot label. The distinguished fibre has complement
of probability strictly greater than the claimed fraction. -/
theorem away_sixteen {n : ℕ} (hn : 16 ≤ n) {Z : ℕ → Ω → ℕ} (hZ : Trials Z (n/8) rate)
    {K : Type*} [DecidableEq K] (f : Ω × Finset ι → K) (I : K → ℤ)
    (hA : ∀ ω, Faces (fun x => (I (f (ω,x)) : ℝ)) (Z (n/8) ω)) (k : K) :
    1/840 < (#{x | f x ≠ k} : ℝ) / Fintype.card (Ω × Finset ι) := by
  apply lt_of_lt_of_le _ (away f I k)
  have h := (finiteprop (by omega : 0 < n) hZ hA (I k)).1
  apply lt_of_lt_of_le _ h
  linarith [tail_two, tail_mono (show 2 ≤ n/8 by omega)]

end MixedWalsh
