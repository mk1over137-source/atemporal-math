/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SignWalsh

/-!
# Contraction and rank bounds

At phase 1 off the level set and -1 on it, two real subspaces replace
the complex regularization in Grebennikov's projection argument. The lower
degree inputs give (F-u)g and those g already supported on the level set.
-/

open Finset LinearMap Module
open scoped symmDiff
noncomputable section
namespace SignWalsh

lemma contraction_sum {I E H : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis I ℝ E) (A : E →ₗ[ℝ] H) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∑ i, ‖A (b i)‖ ^ 2 ≤ (finrank ℝ (range A) : ℝ) := by
  let R := A.rangeRestrict
  have hr (x : E) : ‖R x‖ ≤ ‖x‖ := hA x
  have ha (y : range A) : ‖adjoint R y‖ ≤ ‖y‖ := by
    have h : ‖adjoint R y‖ ^ 2 ≤ ‖adjoint R y‖ * ‖y‖ := by
      rw [← real_inner_self_eq_norm_sq, adjoint_inner_right]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hr _) (norm_nonneg _))
    nlinarith [norm_nonneg y, norm_nonneg (adjoint R y)]
  let c := stdOrthonormalBasis ℝ (range A)
  have h := trace_comp_comm' R (adjoint R)
  rw [trace_eq_sum_inner _ b, trace_eq_sum_inner _ c] at h
  conv_lhs at h => simp only [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hey (y : range A) : inner ℝ y (R ((adjoint R) y)) = ‖adjoint R y‖^2 := by
    rw [← adjoint_inner_left R,real_inner_self_eq_norm_sq]
  conv_rhs at h => simp only [comp_apply, hey]
  change ∑ i, ‖R (b i)‖^2 ≤ _
  rw [h]
  have ht := sum_le_sum (s := univ) fun j _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (ha (c j))
  simpa using ht

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Fourier degree bound on the Boolean cube. -/
def Degree (F : Finset ι → ℝ) (d : ℕ) : Prop :=
  ∀ S, d < #S → coeff F S = 0

/-- Real phase corresponding to the limiting point probability at u. -/
def phase (F : Finset ι → ℝ) (u : ℝ) (x : Finset ι) : ℝ :=
  if F x = u then -1 else 1

/-- Euclidean space of real coefficients on a family of characters. -/
abbrev Part (s : Finset (Finset ι)) := EuclideanSpace ℝ s

variable {s t : Finset (Finset ι)}

/-- Evaluate the truncated Walsh expansion. -/
def expand (z : Part s) (x : Finset ι) : ℝ := ∑ i : s, z i * chi i x

/-- Project onto selected Walsh coefficients. -/
def project (s : Finset (Finset ι)) (F : Finset ι → ℝ) : Part s :=
  WithLp.toLp 2 fun i => coeff F i

/-- Multiply the selected input expansion by F and project the result. -/
def compress (s t : Finset (Finset ι)) (F : Finset ι → ℝ) :
    Part s →ₗ[ℝ] Part t where
  toFun z := project t fun x => F x * expand z x
  map_add' := by
    intro a b
    ext i
    simp [project, expand, coeff, add_mul, sum_add_distrib, mul_add, add_div]
  map_smul' := by
    intro a b
    ext i
    have h (x : Finset ι) : expand (a • b) x = a * expand b x := by
      simp [expand, mul_assoc, mul_sum]
    simp [project, coeff,h,mul_div_assoc',mul_sum]
    apply sum_congr rfl
    intro x _
    ring

private lemma coeff_expand (z : Part s) (x : Finset ι) :
    coeff (expand z) x = ∑ j : s, if (j : Finset ι) = x then z j else 0 := by
  unfold coeff expand
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, chi_orth]
  split <;> simp

private lemma coeff_in (z : Part s) (i : s) : coeff (expand z) i = z i := by
  rw [coeff_expand]
  simp only [Subtype.val_inj, sum_ite_eq', mem_univ, ite_true]

lemma coeff_out (z : Part s) {x : Finset ι} (hx : x ∉ s) : coeff (expand z) x = 0 := by
  rw [coeff_expand]
  apply sum_eq_zero
  intro j _
  split
  next h => exact (hx (h ▸ j.property)).elim
  rfl

private lemma recover {F : Finset ι → ℝ} (hF : ∀ S ∉ s, coeff F S = 0) :
    expand (project s F) = F := by
  ext x
  have h : ∑ S ∈ s, coeff F S * chi S x = F x := by
    rw [← inversion F x]
    exact sum_subset (subset_univ s) fun i _ hi => by rw [hF i hi,zero_mul]
  rw [← sum_attach] at h
  exact h

lemma expand_sq (z : Part s) :
    ∑ x, (expand z x)^2 = Fintype.card (Finset ι) * ‖z‖^2 := by
  rw [parseval,EuclideanSpace.norm_sq_eq]
  congr 1
  have h : ∑ i ∈ s, coeff (expand z) i ^ 2 = ∑ i, coeff (expand z) i ^ 2 :=
    sum_subset (subset_univ s) fun i _ hi => by simp [coeff_out z hi]
  rw [←h,← sum_attach]
  simp [coeff_in]

private lemma compress_contraction {F : Finset ι → ℝ} (hF : ∀ x, F x ^ 2 = 1)
    (z : Part s) : ‖compress s t F z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  have h := parseval (fun x => F x * expand z x)
  simp only [mul_pow, hF,one_mul,expand_sq] at h
  have hh := mul_left_cancel₀ (by positivity) h
  rw [hh, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun i => coeff
      (fun x => F x * expand z x) i ^ 2) (subset_univ t) (fun i _ _ => sq_nonneg _)
  rw [← sum_attach t] at ht
  exact ht

private lemma coeff_prod_expand (F : Finset ι → ℝ) (z : Part s) (x : Finset ι) :
    coeff (fun y => F y * expand z y) x =
      ∑ j : s, z j * coeff F ((j : Finset ι) ∆ x) := by
  simp only [coeff,expand,chi_mul,mul_sum,sum_mul,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

omit [Fintype ι] in
lemma expand_zero : expand (0 : Part s) = 0 := by ext; simp [expand]

lemma expand_inj : Function.Injective (expand (s:=s)) := by
  intro x y h
  ext i
  change x i = y i
  rw [← coeff_in x, h, coeff_in]

lemma multiplier (F : Finset ι → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∉ t, coeff F (i ∆ j) = 0) (z : Part s) :
    expand (compress s t F z) = fun x => F x * expand z x := by
  apply recover (F := fun x => F x * expand z x)
  intro y hy
  rw [coeff_prod_expand]
  exact sum_eq_zero fun i _ => by rw [hf _ i.property _ hy,mul_zero]

private lemma compress_ker (f : Finset ι → ℝ) (u : ℝ)
    (z : Part s) (c : ℝ) (hz : ∀ x, phase f u x * expand z x = c * expand z x) :
    compress s sᶜ (phase f u) z = 0 := by
  ext i
  change coeff (fun x => phase f u x * expand z x) i = 0
  simp_rw [hz]
  have h := coeff_out z (mem_compl.mp i.property)
  unfold coeff at *
  rw [← mul_zero c, ← h, mul_div_assoc',mul_sum]
  simp [mul_assoc]

private lemma phase_kernel {F : Finset ι → ℝ} {u : ℝ} (M E : Part s →ₗ[ℝ] Part t)
    (hm : ∀ z, expand (M z) = fun x => (F x - u) * expand z x)
    (he : ∀ z, expand (E z) = expand z) :
    #s ≤ finrank ℝ (ker (compress t tᶜ (phase F u))) := by
  have ei : Function.Injective E := fun x y h => expand_inj ((he x).symm.trans
    ((congrArg expand h).trans (he y)))
  have hz (z) (h : z ∈ ker M) (x) (hx : F x ≠ u) : expand z x = 0 := by
    have h' := hm z
    rw [mem_ker.mp h,expand_zero] at h'
    exact (mul_eq_zero.mp (congrFun h'.symm x)).resolve_left (sub_ne_zero.mpr hx)
  have hd : Disjoint (range M) ((ker M).map E) := by
    apply disjoint_iff_inf_le.mpr
    rintro y ⟨⟨z,rfl⟩,w,hw,hw'⟩
    apply expand_inj
    rw [expand_zero]
    ext x
    by_cases hx : F x = u
    · simp [hm,hx]
    · rw [← hw', he, hz w hw x hx]
      rfl
  have hk : range M ⊔ (ker M).map E ≤ ker (compress t tᶜ (phase F u)) := by
    apply sup_le
    · rintro _ ⟨z,rfl⟩
      apply compress_ker F u _ 1
      intro x
      rw [hm]
      unfold phase
      split <;> simp_all only [one_mul,sub_self,zero_mul,mul_zero]
    · rintro _ ⟨z,hz',rfl⟩
      apply compress_ker F u _ (-1)
      intro x
      rw [he]
      unfold phase
      split
      · rfl
      next hx => rw [hz z hz' x hx,mul_zero,mul_zero]
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (range M) ((ker M).map E)
  rw [hd.eq_bot,finrank_bot, add_zero,← (Submodule.equivMapOfInjective E ei _).finrank_eq,
    finrank_range_add_finrank_ker] at hf
  have ha := Submodule.finrank_mono hk
  rw [hf] at ha
  simpa [Part] using ha

private lemma level_kernel {d k : ℕ} {F : Finset ι → ℝ} (hF : Degree F d) (u : ℝ)
    (hs : ∀ i ∈ s, #i + d ≤ k) (ht : ∀ i ∉ t, k < #i) :
    #s ≤ finrank ℝ (ker (compress t tᶜ (phase F u))) := by
  let M := compress s t (fun x => F x - u)
  let E := compress s t (fun _ => (1 : ℝ))
  have hn (i) (hi : i ∈ s) (j) (hj : j ∉ t) : d < #(i ∆ j) := by
    have := hs i hi
    have := ht j hj
    have := card_le_card (inter_subset_left (s₁:=i) (s₂:=j))
    have := card_toggle i j
    omega
  have hm (z) : expand (M z) = fun x => (F x - u) * expand z x := by
    apply multiplier
    intro i hi j hj
    have h := hn i hi j hj
    have hh : i ∆ j ≠ ∅ := by intro h'; simp [h'] at h
    simp only [coeff,sub_mul,sum_sub_distrib,← mul_sum,chi_sum,ite_eq_right hh,mul_zero,sub_zero]
    exact hF _ h
  have he (z) : expand (E z) = expand z := by
    suffices expand (E z) = fun x => 1 * expand z x by simpa
    apply multiplier
    intro i hi j hj
    have h := hn i hi j hj
    have hh : i ∆ j ≠ ∅ := by intro h'; simp [h'] at h
    simp only [coeff,one_mul,chi_sum,ite_eq_right hh,zero_div]
  exact phase_kernel M E hm he

lemma basis_sq {S T : Finset (Finset ι)} (f : Finset ι → ℝ) (i : S) :
    ‖compress S T f (EuclideanSpace.basisFun S ℝ i)‖ ^2 =
      ∑ j ∈ T, coeff f ((i : Finset ι) ∆ j)^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_attach T]
  apply sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs,sq_abs]
  change coeff (fun y => f y * expand (EuclideanSpace.basisFun S ℝ i) y) j ^ 2 = _
  rw [coeff_prod_expand]
  simp [PiLp.single_apply]

private lemma compression_sum (F : Finset ι → ℝ) (hF : ∀ x, F x ^ 2 = 1) :
    ∑ i ∈ s, ∑ j ∈ t, coeff F (i ∆ j)^2 ≤
      (finrank ℝ (range (compress s t F)) : ℝ) := by
  apply le_of_eq_of_le _ (contraction_sum (EuclideanSpace.basisFun s ℝ) (compress s t F)
    (compress_contraction hF))
  rw [← sum_attach s]
  apply sum_congr rfl
  intro i _
  exact (basis_sq F i).symm

/-- Low-to-high leakage across a degree threshold is bounded by the last d levels. -/
theorem boundary {d : ℕ} {F : Finset ι → ℝ} (hF : Degree F d) (u : ℝ) (k : ℕ) :
    (∑ i ∈ univ.filter (fun i : Finset ι => #i ≤ k),
        ∑ j ∈ univ.filter (fun j : Finset ι => k < #j), coeff (phase F u) (i ∆ j)^2)
      + (#{i : Finset ι | #i + d ≤ k} : ℝ) ≤ (#{i : Finset ι | #i ≤ k} : ℝ) := by
  let s := univ.filter (fun i : Finset ι => #i+d ≤ k)
  let t := univ.filter (fun i : Finset ι => #i ≤ k)
  have hk := level_kernel (s:=s) (t:=t) hF u (k:=k) (by simp [s]) (by simp [t])
  have hb : (finrank ℝ (range (compress t tᶜ (phase F u))) : ℝ) + #s ≤ #t := by
    have h := finrank_range_add_finrank_ker (compress t tᶜ (phase F u))
    rw [finrank_euclideanSpace,Fintype.card_coe] at h
    exact_mod_cast (Nat.add_le_add_left hk _).trans h.le
  have htc : univ.filter (fun j : Finset ι => k < #j) = tᶜ := by ext; simp [t]
  rw [htc]
  exact (add_le_add (compression_sum _ (by intro x; unfold phase; split <;> norm_num))
    le_rfl).trans hb

end SignWalsh
