-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZLp

/-!
# Calderón–Zygmund, step 7a: the CZ field of an `L^p` field

For `f ∈ L^p(ℝⁿ;ℝⁿ)`, `1 < p < ∞` (not necessarily in `L²`), `exists_czField` gives `G ∈ L^p` that
is curl-free, satisfies `div(G − f) = 0` and `‖ |G|₁ ‖_p ≤ czConst n p ‖ |f|₁ ‖_p`, and that is
approximated on every set `Q` of finite measure by gradients of test functions in `L^r(Q)`,
`r = min p 2` (used in `CZPotential` to write `G = Dz`).

`G` is the `L^p` limit of `helm g_j` for the truncations `g_j = truncF f R_j` (fast subsequence,
`cauchy_complete_eLpNorm`); the `L^p` bound for `helm` makes `helm g_j` Cauchy, and the weak
identities pass to the limit.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Rigidity
namespace CZ

open HarmonicSplit

variable {n : ℕ}

/-! ### Helpers -/

lemma czConst_nonneg [NeZero n] {p : ℝ} (hp : 1 < p) : 0 ≤ czConst n p := by
  unfold czConst
  split_ifs with h2 h2'
  · exact (lpConst_pos hp h2).le
  · exact Nat.cast_nonneg n
  · have hp2 : 2 < p := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h2')
    have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
    have hq2 : Real.conjExponent p < 2 := by
      rw [Real.conjExponent, div_lt_iff₀ (by linarith)]; linarith
    exact mul_nonneg (Nat.cast_nonneg n) (lpConst_pos hpq.symm.lt hq2).le

/-- `helm g` is approximated in `L²(ℝⁿ)` by gradients of test functions. -/
lemma helm_approx {g : Fin n → E n → ℝ} (hg : IsL2 g) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ i, eLpNorm (fun x => HarmonicSplit.pdf φ i x - helm g i x) 2 volume ≤ ENNReal.ofReal ε := by
  have hmem : helmV g hg ∈ closure (H0 (univ : Set (E n)) : Set (VR n)) := by
    rw [← Submodule.topologicalClosure_coe]; exact helmV_mem g hg
  obtain ⟨v, ⟨φ, hφ, hv⟩, hd⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨φ, hφ.1, hφ.2.1, fun i => ?_⟩
  have hle : (volume : Measure (E n)) ≤ volume.restrict univ :=
    (Measure.restrict_univ (μ := (volume : Measure (E n)))).ge
  refine (eLpNorm_mono_measure _ hle).trans ?_
  have hae : (fun x => HarmonicSplit.pdf φ i x - helm g i x) =ᵐ[volume.restrict univ]
      ((v - helmV g hg).ofLp i : E n → ℝ) := by
    filter_upwards [hv i, Lp.coeFn_sub (v.ofLp i) ((helmV g hg).ofLp i)] with x h1 h2
    rw [PiLp.sub_apply, h2, Pi.sub_apply, h1, helm_eq hg]
  rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
  refine ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le _ i).trans ?_)
  rw [← dist_eq_norm, dist_comm]
  exact hd.le

/-- Hölder on a set of finite measure: `‖h‖_{L^r(Q)} ≤ ‖h‖_{L^s} |Q|^{1/r − 1/s}`, `r ≤ s`. -/
lemma eLpNorm_restrict_le {h : E n → ℝ} (hm : AEStronglyMeasurable h) {r s : ℝ≥0∞}
    (hrs : r ≤ s) (Q : Set (E n)) :
    eLpNorm h r (volume.restrict Q) ≤
      eLpNorm h s volume * volume Q ^ (1 / r.toReal - 1 / s.toReal) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrs hm.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl

/-- `L^p` convergence implies convergence of integrals against continuous compactly supported
functions. -/
lemma tendsto_integral_mul_of_eLpNorm {p : ℝ} (hp : 1 ≤ p) {F : ℕ → E n → ℝ} {G : E n → ℝ}
    (hF : ∀ j, MemLp (F j) (ENNReal.ofReal p)) (hG : MemLp G (ENNReal.ofReal p))
    (hlim : Tendsto (fun j => eLpNorm (fun x => F j x - G x) (ENNReal.ofReal p) volume) atTop
      (𝓝 0))
    {ψ : E n → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun j => ∫ x, F j x * ψ x) atTop (𝓝 (∫ x, G x * ψ x)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  set K := tsupport ψ
  have hK : volume K ≠ ⊤ := hψs.isCompact.measure_lt_top.ne
  set c : ℝ≥0∞ := volume K ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc
  have hcfin : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    simp only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)]
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp) hK
  have hloc : ∀ j, LocallyIntegrable (F j) := fun j => (hF j).locallyIntegrable hp1
  have hint : ∀ j, Integrable fun x => F j x * ψ x := fun j => by
    simpa [smul_eq_mul] using (hloc j).integrable_smul_right_of_hasCompactSupport hψ hψs
  have hintG : Integrable fun x => G x * ψ x := by
    simpa [smul_eq_mul] using
      (hG.locallyIntegrable hp1).integrable_smul_right_of_hasCompactSupport hψ hψs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKm : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK
  have key : ∀ j, |(∫ x, F j x * ψ x) - ∫ x, G x * ψ x| ≤
      M * (eLpNorm (fun x => F j x - G x) (ENNReal.ofReal p) volume * c).toReal := by
    intro j
    have hd : MemLp (fun x => F j x - G x) (ENNReal.ofReal p) := (hF j).sub hG
    have hdK : Integrable (fun x => F j x - G x) (volume.restrict K) :=
      (hd.restrict K).integrable hp1
    rw [← integral_sub (hint j) hintG]
    have e : ∫ x, (F j x * ψ x - G x * ψ x) = ∫ x in K, (F j x - G x) * ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
      congr 1; ext x; ring
    rw [e]
    calc |∫ x in K, (F j x - G x) * ψ x| ≤ ∫ x in K, |F j x - G x| * M := by
          refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
            ((hdK.mul_of_top_left (memLp_top_of_bound hψ.aestronglyMeasurable.restrict M
              (Eventually.of_forall hM))).abs) (hdK.abs.mul_const M) hKm fun x _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using hM x) (abs_nonneg _)
      _ = M * ∫ x in K, |F j x - G x| := by rw [integral_mul_const, mul_comm]
      _ ≤ M * (eLpNorm (fun x => F j x - G x) (ENNReal.ofReal p) volume * c).toReal := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          have e2 : ∫ x in K, |F j x - G x| =
              (eLpNorm (fun x => F j x - G x) 1 (volume.restrict K)).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm
              hd.aestronglyMeasurable.restrict]
            · rfl
            · exact hd.aestronglyMeasurable.restrict
          rw [e2]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hd.eLpNorm_ne_top hcfin)
            (eLpNorm_restrict_le hd.aestronglyMeasurable (by simpa using hp1) K)
  have hb : Tendsto (fun j => M * (eLpNorm (fun x => F j x - G x) (ENNReal.ofReal p) volume *
      c).toReal) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hlim (Or.inr hcfin)
    rw [zero_mul] at h1
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).const_mul M
    simpa using h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun j => norm_nonneg _)
    (fun j => ?_) hb)
  rw [Real.norm_eq_abs]
  exact key j

lemma integrable_mul_of_memLp {p : ℝ} (hp : 1 ≤ p) {F : E n → ℝ}
    (hF : MemLp F (ENNReal.ofReal p)) {ψ : E n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) : Integrable fun x => F x * ψ x := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  simpa [smul_eq_mul] using
    (hF.locallyIntegrable hp1).integrable_smul_right_of_hasCompactSupport hψ hψs

lemma IsBC.memLp {f : Fin n → E n → ℝ} {R : ℝ} (hf : IsBC f R) (hR : 0 ≤ R) (q : ℝ≥0∞)
    (i : Fin n) : MemLp (f i) q := by
  refine (memLp_indicator_const q (measurableSet_cube (0 : E n) R).nullMeasurableSet R
    (Or.inr (volume_cube_ne_top 0 R))).of_le (hf.1 i).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ cube (0 : E n) R
  · rw [indicator_of_mem hx, Real.norm_eq_abs, Real.norm_of_nonneg hR]
    exact hf.2.1 i x
  · rw [indicator_of_notMem hx, norm_zero, hf.2.2 i x hx, norm_zero]

lemma eLpNorm_component_le {H : Fin n → E n → ℝ} (hH : ∀ i, AEStronglyMeasurable (H i))
    (q : ℝ≥0∞) (i : Fin n) : eLpNorm (H i) q volume ≤ eLpNorm (nrm1 H) q volume :=
  eLpNorm_mono_real (hH i) fun x => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |H j x|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)

lemma eLpNorm_nrm1_le_sum {H : Fin n → E n → ℝ} (hH : ∀ i, AEStronglyMeasurable (H i))
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (nrm1 H) q volume ≤ ∑ i, eLpNorm (H i) q volume := by
  have e : nrm1 H = ∑ i, fun x => |H i x| := by
    funext x; simp [nrm1, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le hq).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact eLpNorm_congr_norm_ae (hH i).norm (hH i) (Eventually.of_forall fun x => by simp)

lemma nrm1_sub_le_add (A B F : Fin n → E n → ℝ) (x : E n) :
    nrm1 (fun i x => A i x - B i x) x ≤
      nrm1 (fun i x => A i x - F i x) x + nrm1 (fun i x => B i x - F i x) x := by
  unfold nrm1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  calc |A i x - B i x| = |(A i x - F i x) - (B i x - F i x)| := by ring_nf
    _ ≤ |A i x - F i x| + |B i x - F i x| := abs_sub _ _

/-- `ofReal a * V ≤ ofReal (ε/2)` for `a = ε / (2 (V.toReal + 1))`. -/
lemma ofReal_mul_le_half {V : ℝ≥0∞} (hV : V ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / (2 * (V.toReal + 1))) * V ≤ ENNReal.ofReal (ε / 2) := by
  have hv := ENNReal.toReal_nonneg (a := V)
  calc ENNReal.ofReal (ε / (2 * (V.toReal + 1))) * V
      = ENNReal.ofReal (ε / (2 * (V.toReal + 1))) * ENNReal.ofReal V.toReal := by
        rw [ENNReal.ofReal_toReal hV]
    _ = ENNReal.ofReal (ε / (2 * (V.toReal + 1)) * V.toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hε.le]

/-- **7a: the CZ field of an `L^p` field.** -/
theorem exists_czField [NeZero n] {p : ℝ} (hp : 1 < p) {f : Fin n → E n → ℝ}
    (hfm : ∀ i, AEStronglyMeasurable (f i)) (hfp : ∀ i, MemLp (f i) (ENNReal.ofReal p)) :
    ∃ G : Fin n → E n → ℝ, (∀ i, MemLp (G i) (ENNReal.ofReal p)) ∧ CurlFree univ G ∧
      DivFree univ (fun i x => G i x - f i x) ∧
      eLpNorm (nrm1 G) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (czConst n p) * eLpNorm (nrm1 f) (ENNReal.ofReal p) volume ∧
      ∀ Q : Set (E n), volume Q ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ i,
          eLpNorm (fun x => HarmonicSplit.pdf φ i x - G i x) (ENNReal.ofReal (min p 2))
            (volume.restrict Q) ≤ ENNReal.ofReal ε := by
  set C := czConst n p with hC
  have hC0 : 0 ≤ C := czConst_nonneg hp
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set A := eLpNorm (nrm1 f) P volume with hA
  -- truncations
  set g : ℕ → Fin n → E n → ℝ := fun k => truncF f ((k : ℝ) + 1) with hg
  have hgBC : ∀ k, IsBC (g k) ((k : ℝ) + 1) := fun k => truncF_isBC hfm (by positivity)
  have hgL2 : ∀ k, IsL2 (g k) := fun k => (hgBC k).1
  have hgP : ∀ k i, MemLp (g k i) P := fun k => (hgBC k).memLp (by positivity) P
  have hd := tendsto_truncF_Lp hfm hp.le hfp
  set δ : ℕ → ℝ := fun j => (1 / 2) ^ j / (4 * (C + 1)) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j => by positivity
  have hex : ∀ j, ∃ k, eLpNorm (nrm1 fun i x => g k i x - f i x) P volume ≤
      ENNReal.ofReal (δ j) := fun j =>
    ((tendsto_order.1 hd).2 _ (by simpa using hδ0 j)).exists.imp fun k hk => hk.le
  choose kk hkk using hex
  set F : ℕ → Fin n → E n → ℝ := fun j => helm (g (kk j)) with hF
  have hFgood : ∀ j, eLpNorm (nrm1 (F j)) P volume ≤
      ENNReal.ofReal C * eLpNorm (nrm1 (g (kk j))) P volume := fun j =>
    lpGood_all isHelmholtz_helm hp (hgL2 (kk j))
  have hFm : ∀ j i, AEStronglyMeasurable (F j i) := fun j i =>
    (isHelmholtz_helm.memLp _ (hgL2 (kk j)) i).aestronglyMeasurable
  have hgnrm : ∀ k, eLpNorm (nrm1 (g k)) P volume ≠ ⊤ := fun k =>
    (memLp_nrm1 (hgP k)).eLpNorm_ne_top
  have hFP : ∀ j i, MemLp (F j i) P := fun j i =>
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP1).ne').mpr <|
    lt_of_le_of_lt ((eLpNorm_component_le (hFm j) P i).trans (hFgood j))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (hgnrm _)))
  -- Cauchy estimate
  have hdiff : ∀ j m i, (fun x => F j i x - F m i x) =ᵐ[volume]
      helm (fun i x => g (kk j) i x - g (kk m) i x) i := by
    intro j m i
    have hsplit : g (kk j) = g (kk m) + fun i x => g (kk j) i x - g (kk m) i x := by
      funext i x; simp
    have hL : IsL2 fun i x => g (kk j) i x - g (kk m) i x := fun i =>
      (hgL2 _ i).sub (hgL2 _ i)
    have h := isHelmholtz_helm.add (g (kk m)) _ (hgL2 _) hL i
    rw [← hsplit] at h
    filter_upwards [h] with x hx
    simp only [hF, hx, Pi.add_apply]
    ring
  have hcau : ∀ i (N j m : ℕ), N ≤ j → N ≤ m →
      eLpNorm (F j i - F m i) P volume < ENNReal.ofReal ((1 / 2) ^ N) := by
    intro i N j m hj hm
    have hL : IsL2 fun i x => g (kk j) i x - g (kk m) i x := fun i =>
      (hgL2 _ i).sub (hgL2 _ i)
    have h1 : eLpNorm (F j i - F m i) P volume ≤
        ENNReal.ofReal C * (ENNReal.ofReal (δ j) + ENNReal.ofReal (δ m)) := by
      calc eLpNorm (F j i - F m i) P volume
          = eLpNorm (helm (fun i x => g (kk j) i x - g (kk m) i x) i) P volume :=
            eLpNorm_congr_ae (hdiff j m i)
        _ ≤ eLpNorm (nrm1 (helm fun i x => g (kk j) i x - g (kk m) i x)) P volume :=
            eLpNorm_component_le (fun i =>
              (isHelmholtz_helm.memLp _ hL i).aestronglyMeasurable) P i
        _ ≤ ENNReal.ofReal C * eLpNorm (nrm1 fun i x => g (kk j) i x - g (kk m) i x) P volume :=
            lpGood_all isHelmholtz_helm hp hL
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (δ j) + ENNReal.ofReal (δ m)) := by
            refine mul_le_mul' le_rfl ?_
            refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 fun i =>
              (hL i).aestronglyMeasurable) (fun x => ?_)).trans
              ((eLpNorm_add_le (f := nrm1 fun i x => g (kk j) i x - f i x)
                (g := nrm1 fun i x => g (kk m) i x - f i x) hP1).trans
                (add_le_add (hkk j) (hkk m)))
            rw [Real.norm_of_nonneg (nrm1_nonneg _ x)]
            exact nrm1_sub_le_add _ _ f x
    refine lt_of_le_of_lt h1 ?_
    rw [← ENNReal.ofReal_add (hδ0 j).le (hδ0 m).le, ← ENNReal.ofReal_mul hC0]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hjN : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hmN : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hpos : (0 : ℝ) < (1 / 2) ^ N := by positivity
    simp only [hδ]
    rw [← add_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hB : ∑' N : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hlimit : ∀ i, ∃ Gi : E n → ℝ, MemLp Gi P ∧
      Tendsto (fun j => eLpNorm (F j i - Gi) P volume) atTop (𝓝 0) := fun i =>
    Lp.cauchy_complete_eLpNorm hP1 (fun j => hFP j i) hB fun N j m hj hm => hcau i N j m hj hm
  choose G hGP hGlim using hlimit
  have hGlim' : ∀ i, Tendsto (fun j => eLpNorm (fun x => F j i x - G i x) P volume) atTop
      (𝓝 0) := hGlim
  -- `g (kk j) → f` in `L^p`, componentwise
  have hglim : ∀ i, Tendsto (fun j => eLpNorm (fun x => g (kk j) i x - f i x) P volume)
      atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun j => bot_le)
      (fun j => (eLpNorm_component_le (H := fun i x => g (kk j) i x - f i x)
        (fun i => (hgP _ i).aestronglyMeasurable.sub (hfm i)) P i).trans (hkk j))
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).div_const (4 * (C + 1))
    simpa [hδ] using this
  have hp1 : (1 : ℝ) ≤ p := hp.le
  -- test-function integrals
  have hpdc : ∀ φ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ j, Continuous (pd φ j) := fun φ hφ j =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpds : ∀ φ : E n → ℝ, HasCompactSupport φ → ∀ j, HasCompactSupport (pd φ j) :=
    fun φ hc j => hc.fderiv_apply (𝕜 := ℝ) _
  refine ⟨G, hGP, ?_, ?_, ?_, ?_⟩
  · -- curl-free
    intro φ hφ hc _ i j
    simp only [setIntegral_univ]
    have h1 := tendsto_integral_mul_of_eLpNorm hp1 (fun m => hFP m i) (hGP i) (hGlim' i)
      (hpdc φ hφ j) (hpds φ hc j)
    have h2 := tendsto_integral_mul_of_eLpNorm hp1 (fun m => hFP m j) (hGP j) (hGlim' j)
      (hpdc φ hφ i) (hpds φ hc i)
    refine tendsto_nhds_unique (h1.congr fun m => ?_) h2
    have := isHelmholtz_helm.curlFree _ (hgL2 (kk m)) φ hφ hc (subset_univ _) i j
    simpa only [setIntegral_univ] using this
  · -- `div (G − f) = 0`
    intro φ hφ hc _
    simp only [setIntegral_univ]
    have hint : ∀ (H : E n → ℝ), MemLp H P → ∀ i, Integrable fun x => H x * pd φ i x :=
      fun H hH i => integrable_mul_of_memLp hp1 hH (hpdc φ hφ i) (hpds φ hc i)
    have hsum : ∀ (H K : Fin n → E n → ℝ), (∀ i, MemLp (H i) P) → (∀ i, MemLp (K i) P) →
        ∫ x, ∑ i, (H i x - K i x) * pd φ i x =
          ∑ i, ((∫ x, H i x * pd φ i x) - ∫ x, K i x * pd φ i x) := by
      intro H K hH hK
      rw [integral_finsetSum _ fun i _ => ((hint _ (hH i) i).sub (hint _ (hK i) i)).congr
        (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_sub (hint _ (hH i) i) (hint _ (hK i) i)]
      congr 1; ext x; ring
    rw [hsum G f hGP hfp]
    have hlim : Tendsto (fun m => ∑ i, ((∫ x, F m i x * pd φ i x) -
        ∫ x, g (kk m) i x * pd φ i x)) atTop
        (𝓝 (∑ i, ((∫ x, G i x * pd φ i x) - ∫ x, f i x * pd φ i x))) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_integral_mul_of_eLpNorm hp1 (fun m => hFP m i) (hGP i) (hGlim' i)
          (hpdc φ hφ i) (hpds φ hc i)).sub
        (tendsto_integral_mul_of_eLpNorm hp1 (fun m => hgP (kk m) i) (hfp i) (hglim i)
          (hpdc φ hφ i) (hpds φ hc i))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun m => ?_)
    have := isHelmholtz_helm.divFree _ (hgL2 (kk m)) φ hφ hc (subset_univ _)
    simp only [setIntegral_univ] at this
    rw [← hsum (F m) (g (kk m)) (hFP m) (hgP (kk m)), ← this]
  · -- the estimate
    have hbound : ∀ m, eLpNorm (nrm1 G) P volume ≤
        ENNReal.ofReal C * (A + ENNReal.ofReal (δ m)) +
          ∑ i, eLpNorm (fun x => F m i x - G i x) P volume := by
      intro m
      have h1 : eLpNorm (nrm1 G) P volume ≤ eLpNorm (nrm1 (F m)) P volume +
          eLpNorm (nrm1 fun i x => F m i x - G i x) P volume := by
        refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 fun i => (hGP i).aestronglyMeasurable)
          (fun x => ?_)).trans (eLpNorm_add_le (f := nrm1 (F m))
            (g := nrm1 fun i x => F m i x - G i x) hP1)
        rw [Real.norm_of_nonneg (nrm1_nonneg _ x)]
        simp only [Pi.add_apply]
        unfold nrm1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        calc |G i x| = |F m i x - (F m i x - G i x)| := by ring_nf
          _ ≤ |F m i x| + |F m i x - G i x| := abs_sub _ _
      have h2 : eLpNorm (nrm1 (g (kk m))) P volume ≤ A + ENNReal.ofReal (δ m) := by
        refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 fun i =>
          (hgP _ i).aestronglyMeasurable) (fun x => ?_)).trans
          ((eLpNorm_add_le (f := nrm1 f) (g := nrm1 fun i x => g (kk m) i x - f i x)
            hP1).trans (add_le_add le_rfl (hkk m)))
        rw [Real.norm_of_nonneg (nrm1_nonneg _ x)]
        have := nrm1_add_le f (fun i x => g (kk m) i x - f i x) x
        simp only [add_sub_cancel] at this
        exact this
      exact h1.trans (add_le_add ((hFgood m).trans (mul_le_mul' le_rfl h2))
        (eLpNorm_nrm1_le_sum (fun i => (hFm m i).sub (hGP i).aestronglyMeasurable) hP1))
    have htend : Tendsto (fun m => ENNReal.ofReal C * (A + ENNReal.ofReal (δ m)) +
        ∑ i, eLpNorm (fun x => F m i x - G i x) P volume) atTop
        (𝓝 (ENNReal.ofReal C * A)) := by
      have t1 : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).div_const (4 * (C + 1))
        simpa [hδ] using this
      have t2 := ENNReal.Tendsto.const_mul (tendsto_const_nhds (x := A) |>.add t1)
        (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
      have t3 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hGlim' i
      have := t2.add t3
      simpa using this
    exact ge_of_tendsto' htend hbound
  · -- approximation by test gradients
    intro Q hQ ε hε
    set r := ENNReal.ofReal (min p 2) with hr
    have hr1 : 1 ≤ min p 2 := le_min hp.le (by norm_num)
    have hrP : r ≤ P := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hr2 : r ≤ 2 := by
      rw [hr, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hexpnn : ∀ s : ℝ≥0∞, r ≤ s → 0 ≤ 1 / r.toReal - 1 / s.toReal := by
      intro s hs
      rcases eq_or_ne s ⊤ with rfl | hst
      · simp only [ENNReal.toReal_top, div_zero, sub_zero]; positivity
      have hr0 : 0 < r.toReal := by rw [hr, ENNReal.toReal_ofReal (by linarith)]; linarith
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hr0 ((ENNReal.toReal_le_toReal (by simp [hr]) hst).2 hs)
    set V1 := volume Q ^ (1 / r.toReal - 1 / P.toReal) with hV1
    set V2 := volume Q ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) with hV2
    have hV1t : V1 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (hexpnn P hrP) hQ
    have hV2t : V2 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (hexpnn 2 hr2) hQ
    set η1 := ε / (2 * (V1.toReal + 1))
    set η2 := ε / (2 * (V2.toReal + 1))
    have hev : ∀ᶠ m in atTop, ∀ i, eLpNorm (fun x => F m i x - G i x) P volume ≤
        ENNReal.ofReal η1 :=
      eventually_all.2 fun i => (tendsto_order.1 (hGlim' i)).2 _
        (by simp only [ENNReal.ofReal_pos]; positivity) |>.mono fun m hm => hm.le
    obtain ⟨m, hm⟩ := hev.exists
    obtain ⟨φ, hφ, hφc, hφa⟩ := helm_approx (hgL2 (kk m)) (by positivity : 0 < η2)
    refine ⟨φ, hφ, hφc, fun i => ?_⟩
    have hpd : AEStronglyMeasurable (HarmonicSplit.pdf φ i) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    have hr1' : (1 : ℝ≥0∞) ≤ r := by simpa [hr] using ENNReal.ofReal_le_ofReal hr1
    calc eLpNorm (fun x => HarmonicSplit.pdf φ i x - G i x) r (volume.restrict Q)
        ≤ eLpNorm (fun x => HarmonicSplit.pdf φ i x - F m i x) r (volume.restrict Q) +
          eLpNorm (fun x => F m i x - G i x) r (volume.restrict Q) := by
          refine le_trans (le_of_eq ?_) (eLpNorm_add_le
            (f := fun x => HarmonicSplit.pdf φ i x - F m i x) (g := fun x => F m i x - G i x) hr1')
          congr 1; ext x; simp
      _ ≤ eLpNorm (fun x => HarmonicSplit.pdf φ i x - F m i x) 2 volume * V2 +
          eLpNorm (fun x => F m i x - G i x) P volume * V1 :=
          add_le_add (eLpNorm_restrict_le (hpd.sub (hFm m i)) hr2 Q)
            (eLpNorm_restrict_le ((hFm m i).sub (hGP i).aestronglyMeasurable) hrP Q)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add ((mul_le_mul' (hφa i) le_rfl).trans (ofReal_mul_le_half hV2t hε))
            ((mul_le_mul' (hm i) le_rfl).trans (ofReal_mul_le_half hV1t hε))
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end CZ
end Rigidity
