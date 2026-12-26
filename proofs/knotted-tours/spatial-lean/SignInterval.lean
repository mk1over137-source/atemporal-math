/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SignPoint
import SignPhase

/-! # Closed intervals for real sign polynomials

Use the real and imaginary components of the Cayley multiplier together, in the
orthogonal sum of two copies of each Walsh space. The doubled dimension and
the double counting of the Hilbert–Schmidt norm cancel.
-/

open Finset LinearMap Module Function
open scoped symmDiff
noncomputable section
namespace SignWalsh

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S T : Finset (Finset ι)}
  {F : Finset ι → ℝ} {d r : ℕ} {s : ℝ}

private abbrev Duo (S : Finset (Finset ι)) := WithLp 2 (Part S × Part S)

private def paired (A B : Part S →ₗ[ℝ] Part T) : Duo S →ₗ[ℝ] Duo T where
  toFun z := WithLp.toLp 2 (A z.fst - B z.snd, B z.fst + A z.snd)
  map_add' := by
    intro a b
    apply WithLp.ofLp_injective
    simp
    constructor <;> abel
  map_smul' := by
    intro a b
    apply WithLp.ofLp_injective
    simp [smul_sub,smul_add]

omit [DecidableEq ι] [Fintype ι] in
private lemma size_duo (S : Finset (Finset ι)) : finrank ℝ (Duo S) = #S + #S := by
  rw [(WithLp.linearEquiv 2 ℝ (Part S × Part S)).finrank_eq, finrank_prod]
  simp [Part]

private lemma proj_sq (T : Finset (Finset ι)) (f : Finset ι → ℝ) :
    Fintype.card (Finset ι) * ‖project T f‖^2 ≤ ∑ x, (f x)^2 := by
  rw [parseval, EuclideanSpace.norm_sq_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun i => coeff f i ^ 2)
    (subset_univ T) (fun i _ _ => sq_nonneg _)
  rw [← sum_attach T] at ht
  simpa only [project, attach_eq_univ,Real.norm_eq_abs,sq_abs] using ht

private lemma compress_pm (f g : Finset ι → ℝ) (a b : Part S) :
    compress S T f a - compress S T g b =
      project T (fun x => f x * expand a x - g x * expand b x) ∧
    compress S T g a + compress S T f b =
      project T (fun x => g x * expand a x + f x * expand b x) := by
  constructor <;> ext i <;>
    simp [compress, project, coeff, sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
      sub_div,add_div]

private lemma paired_contr (f g : Finset ι → ℝ) (h : ∀ x, f x ^2 + g x ^2 = 1)
    (z : Duo S) :
    ‖paired (compress S T f) (compress S T g) z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖compress S T f z.fst - compress S T g z.snd‖^2 +
    ‖compress S T g z.fst + compress S T f z.snd‖^2 ≤ _
  obtain ⟨a,b⟩ := compress_pm (T := T) f g z.fst z.snd
  rw [a,b]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Finset ι) by positivity)
  rw [mul_add,mul_add,← expand_sq z.fst,← expand_sq z.snd]
  refine (add_le_add (proj_sq T _) (proj_sq T _)).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  nlinarith only [congrArg (fun r => r * ((expand z.fst x)^2 + (expand z.snd x)^2)) (h x)]

private lemma paired_rank (f g : Finset ι → ℝ) (h : ∀ x, f x^2 + g x^2 = 1) :
    2 * ((∑ i ∈ S, ∑ j ∈ T, coeff f (i ∆ j)^2) +
          ∑ i ∈ S, ∑ j ∈ T, coeff g (i ∆ j)^2) ≤
      (finrank ℝ (LinearMap.range (paired (compress S T f) (compress S T g))) : ℝ) := by
  let b := EuclideanSpace.basisFun S ℝ
  have hh := contraction_sum (b.prod b) (paired (compress S T f) (compress S T g))
    (paired_contr (S := S) (T := T) f g h)
  rw [Fintype.sum_sum_type] at hh
  simp [-EuclideanSpace.basisFun_apply,b, paired,WithLp.prod_norm_sq_eq_of_L2,basis_sq,
    sum_add_distrib] at hh
  simp only [← sum_attach S]
  apply le_trans _ hh
  linarith

omit [Fintype ι] in
private lemma expand_ops (v w : Part T) (x : Finset ι) :
    expand (v-w) x = expand v x - expand w x ∧
    expand (v+w) x = expand v x + expand w x := by
  simp [expand, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

private lemma project_zero (z : Part T) :
    project Tᶜ (expand z) = 0 := by
  ext i
  exact coeff_out z (mem_compl.mp i.property)

private lemma kernel_zero (M N : Part S →ₗ[ℝ] Part T) (hs : 0 < s)
    (hm : ∀ z x, expand (M z) x = F x * expand z x)
    (hn : ∀ z x, expand (N z) x = s * expand z x)
    (z : Duo S) (w : Duo T)
    (he : ∀ x, expand w.fst x = F x * expand z.fst x - s * expand z.snd x ∧
      expand w.snd x = s * expand z.fst x + F x * expand z.snd x) :
    paired (compress T Tᶜ (re s ∘ F)) (compress T Tᶜ (im s ∘ F)) w = 0 := by
  obtain ⟨a,b⟩ := compress_pm (T := Tᶜ) (re s ∘ F) (im s ∘ F) w.fst w.snd
  apply WithLp.ofLp_injective
  apply Prod.ext
  · refine a.trans (Eq.trans ?_ (project_zero (M z.fst + N z.snd)))
    apply congrArg; ext x
    rw [(expand_ops _ _ _).2,hm,hn,(he x).1,(he x).2,comp_apply,comp_apply]
    unfold re im
    field_simp
    ring
  · refine b.trans (Eq.trans ?_ (project_zero (M z.snd - N z.fst)))
    apply congrArg; ext x
    rw [(expand_ops _ _ _).1,hm,hn,(he x).1,(he x).2,comp_apply,comp_apply]
    unfold re im
    field_simp
    ring

private lemma kernel_bound (M N : Part S →ₗ[ℝ] Part T) (hs : 0 < s)
    (hm : ∀ z x, expand (M z) x = F x * expand z x)
    (hn : ∀ z x, expand (N z) x = s * expand z x) :
    #S + #S ≤ finrank ℝ (ker (paired (compress T Tᶜ (re s ∘ F))
      (compress T Tᶜ (im s ∘ F)))) := by
  let K := paired M N
  have he (z : Duo S) (x : Finset ι) :
      expand (K z).fst x = F x * expand z.fst x - s * expand z.snd x ∧
      expand (K z).snd x = s * expand z.fst x + F x * expand z.snd x := by
    exact ⟨by rw [← hm,← hn,← (expand_ops _ _ _).1]; rfl,
      by rw [← hn,← hm,← (expand_ops _ _ _).2]; rfl⟩
  have hki : Function.Injective K := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have e (x : Finset ι) : expand z.fst x = 0 ∧ expand z.snd x = 0 := by
      obtain ⟨a,b⟩ := he z x
      rw [hz,WithLp.zero_fst,expand_zero,Pi.zero_apply] at a
      rw [hz,WithLp.zero_snd,expand_zero,Pi.zero_apply] at b
      have hp : 0 < F x ^ 2 + s ^ 2 := by positivity
      constructor <;> apply mul_left_cancel₀ hp.ne' <;>
        nlinarith only [congrArg (· * F x) a, congrArg (· * s) a,
          congrArg (· * F x) b, congrArg (· * s) b]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change z.fst = 0
      exact expand_inj (by rw [expand_zero]; exact funext fun x => (e x).1)
    · change z.snd = 0
      exact expand_inj (by rw [expand_zero]; exact funext fun x => (e x).2)
  rw [← size_duo S, ← finrank_range_of_inj hki]
  apply Submodule.finrank_mono
  rintro _ ⟨z,rfl⟩
  rw [mem_ker]
  exact kernel_zero M N hs hm hn z (K z) (he z)

private lemma phase_boundary (hF : Degree F d) (hs : 0 < s) (k : ℕ) :
    (∑ i ∈ univ.filter (fun i : Finset ι => #i ≤ k),
        ∑ j ∈ univ.filter (fun j : Finset ι => k < #j), coeff (re s ∘ F) (i ∆ j)^2) +
    (∑ i ∈ univ.filter (fun i : Finset ι => #i ≤ k),
        ∑ j ∈ univ.filter (fun j : Finset ι => k < #j), coeff (im s ∘ F) (i ∆ j)^2) ≤
      (#{i : Finset ι | #i ≤ k} : ℝ) - #{i : Finset ι | #i+d ≤ k} := by
  let S := univ.filter (fun i : Finset ι => #i+d ≤ k)
  let T := univ.filter (fun i : Finset ι => #i ≤ k)
  have hn (i) (hi : i ∈ S) (j) (hj : j ∉ T) : d < #(i ∆ j) := by
    simp [S,T] at hi hj
    have := card_le_card (inter_subset_left (s₁:=i) (s₂:=j))
    have := card_toggle i j
    omega
  have hm := multiplier F (s:=S) (t:=T) (fun i hi j hj => hF _ (hn i hi j hj))
  have hh := multiplier (s:=S) (t:=T) (fun _ => s) (by
    intro i hi j hj
    have h := hn i hi j hj
    have h' : i ∆ j ≠ ∅ := by intro e; simp [e] at h
    simp [coeff,← mul_sum,chi_sum,h'])
  have hk := kernel_bound _ _ hs (F:=F) (fun z => congrFun (hm z)) (fun z => congrFun (hh z))
  let A := paired (compress T Tᶜ (re s ∘ F)) (compress T Tᶜ (im s ∘ F))
  have hr : (finrank ℝ (LinearMap.range A) : ℝ) + (#S + #S : ℝ) ≤ (#T + #T : ℝ) := by
    have h := finrank_range_add_finrank_ker A
    rw [size_duo] at h
    exact_mod_cast (Nat.add_le_add_left hk _).trans h.le
  have hp := paired_rank (S:=T) (T:=Tᶜ) (re s ∘ F) (im s ∘ F) (fun x => phase_sq hs (F x))
  have htc : univ.filter (fun j : Finset ι => k < #j) = Tᶜ := by ext; simp [T]
  rw [htc]
  unfold A at hr
  unfold S T at *
  linarith only [hr,hp]

private lemma phase_spectral (hF : Degree F d) (hs : 0 < s) :
    ∑ S, Real.sqrt ((#S : ℝ) / 2) *
      (coeff (re s ∘ F) S ^ 2 + coeff (im s ∘ F) S ^ 2) ≤ 2 * d := by
  have h := sum_le_sum (s:=Finset.range (Fintype.card ι))
    fun k _ => phase_boundary hF hs k
  rw [sum_add_distrib,levels,levels,← sum_add_distrib] at h
  simp_rw [← mul_add] at h
  have hh := h.trans (slices_bound d)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Finset ι) by positivity)
  have hb := sum_le_sum (s:=univ) fun S _ =>
    mul_le_mul_of_nonneg_right (crossings_lower S)
      (add_nonneg (sq_nonneg (coeff (re s ∘ F) S)) (sq_nonneg (coeff (im s ∘ F) S)))
  simp only [mul_assoc,← mul_sum] at hb
  linarith

private lemma phase_total (hF : Degree F d) (hs : 0 < s) (B : Fin r → Finset ι)
    (hb : Pairwise (Disjoint on B)) (hc : ∀ i, #(B i) = d) :
    ∑ i, (energySum (re s ∘ F) (B i) + energySum (im s ∘ F) (B i)) ≤
      Fintype.card (Finset ι) * (2 * (2:ℝ)^d) * (Real.sqrt (2*r) * (2 * d)) := by
  simp_rw [energy_formula,hc,← mul_add,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [← sum_add_distrib,← add_mul]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (phase_spectral hF hs) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [←mul_sum,mul_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (block_meets B hb S) (by positivity)

private lemma separated (hF : Degree F d) {B : Finset ι}
    (hb : #B = d) (hd : 0 < d) (hn : s ≤ |coeff F B|) (x : Finset ι) :
    ∃ T ∈ B.powerset, s ≤ |F x - F (x ∆ T)| := by
  have h0 : ¬ Disjoint B B := by simp; exact card_pos.mp (hb.symm ▸ hd)
  have he : |∑ T ∈ B.powerset, (F x - F (x ∆ T)) * chi B T| =
      (2:ℝ)^#B * |coeff F B| := by
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum,char_sum_zero B B h0,block_coefficient hF hb]
    simp [abs_mul,chi]
  by_contra! h
  have ht := Finset.sum_lt_sum_of_nonempty (f := fun T => |(F x - F (x ∆ T)) * chi B T|)
    (g := fun _ => s) B.powerset_nonempty (fun i hi => by simpa [abs_mul,chi] using h i hi)
  have ht' := (abs_sum_le_sum_abs _ _).trans_lt ht
  rw [he, sum_const,card_powerset,nsmul_eq_mul] at ht'
  push_cast at ht'
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn (by positivity))) ht'

private lemma phase_lower (hF : Degree F d) {B : Finset ι}
    (hb : #B = d) (hd : 0 < d) (hn : s ≤ |coeff F B|) (hs : 0 < s) :
    2/5 * (#{x | |F x| ≤ s} : ℝ) ≤
      energySum (re s ∘ F) B + energySum (im s ∘ F) B := by
  simp only [energySum,← sum_add_distrib,comp_apply]
  rw [sum_comm,← sum_boole,mul_sum]
  apply sum_le_sum
  intro x _
  obtain ⟨T,hT,he⟩ := separated hF hb hd hn x
  split
  next hx =>
    rw [mul_one]
    apply le_trans (phase_gap hs hx he)
    exact single_le_sum (f := fun i => (re s (F x) - re s (F (x ∆ i)))^2 +
      (im s (F x) - im s (F (x ∆ i)))^2) (fun i _ => by positivity) hT
  next =>
    rw [mul_zero]
    exact sum_nonneg fun i _ => by positivity

private lemma centered (F : Finset ι → ℝ) (u : ℝ) {S : Finset ι} (h : 0 < #S) :
    coeff (fun x => F x - u) S = coeff F S := by
  have hh : S ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp h)
  simp only [coeff,sub_mul,sum_sub_distrib,← mul_sum,chi_sum,ite_eq_right hh,mul_zero,sub_zero]

/-- Closed-interval form of the sign-polynomial bound with disjoint top coefficients. -/
theorem sign_interval (hF : Degree F d) (u : ℝ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (B : Fin r → Finset ι) (hb : Pairwise (Disjoint on B)) (hc : ∀ i, #(B i) = d)
    (hs : 0 < s) (hn : ∀ i, s ≤ |coeff F (B i)|) :
    (#{x | |F x - u| ≤ s} : ℝ) / Fintype.card (Finset ι) ≤
      10 * d * (2:ℝ)^d * Real.sqrt (2/r) := by
  let G := fun x => F x - u
  have hG : Degree G d := by
    intro S h
    exact (centered F u (by omega : 0 < #S)).trans (hF S h)
  have hm (i) : s ≤ |coeff G (B i)| := by
    rw [centered F u (by rw [hc]; exact hd : 0 < #(B i))]
    exact hn i
  have h := (sum_le_sum (s:=univ) fun i _ =>
    phase_lower hG (hc i) hd (hm i) hs).trans (phase_total hG hs B hb hc)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have e : Real.sqrt (2*r) = Real.sqrt (2/r) * r := by
    have he : (2:ℝ)*r = 2/r * (r:ℝ)^2 := by field_simp
    rw [he,Real.sqrt_mul (by positivity),Real.sqrt_sq hr'.le]
  rw [e] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr'
  unfold G at h
  linarith only [h]

end SignWalsh
