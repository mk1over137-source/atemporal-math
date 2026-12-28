/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZOperator
import Rigidity.Whitney

/-!
# Calderón–Zygmund, step 3: the Calderón–Zygmund decomposition of a dyadic step function

A *dyadic step function* of level `k₀` is a finite sum `f = ∑_{m ∈ M} 1_{Q_{k₀,m}} c_m` over
half-open dyadic cubes `Q_{k,m} = Whitney.dyd k m` of side `2^k` (`stepFn`).  For such `f` and a
height `t > 0` the maximal dyadic cubes `Q` of level `≥ k₀` with `⨍_Q |f|₁ > t`
(`|v|₁ = ∑ᵢ |vᵢ|`) are finitely many, pairwise disjoint, have `⨍_Q |f|₁ ≤ 2ⁿ t`, and
`|f|₁ ≤ t` outside their union; no Lebesgue differentiation is needed because `f` is constant on
the cubes of level `k₀`.  This gives `f = g + ∑_Q b_Q` (`cz_decomposition`).

Restricting to step functions keeps everything finite; the extension to general `f` is by density
(`Rigidity/CZDensity.lean`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open Rigidity.Whitney

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

local notation "𝔼" => E n

/-- The `ℓ¹` norm `|f(x)|₁ = ∑ᵢ |fᵢ(x)|` of a vector field at a point. -/
def nrm1 (f : Fin n → 𝔼 → ℝ) (x : 𝔼) : ℝ := ∑ i, |f i x|

lemma nrm1_nonneg (f : Fin n → 𝔼 → ℝ) (x : 𝔼) : 0 ≤ nrm1 f x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ### Dyadic cubes: measure -/

lemma dyd_eq_preimage (k : ℤ) (m : Fin n → ℤ) :
    (dyd k m : Set 𝔼) = (WithLp.ofLp) ⁻¹'
      (Set.pi univ fun i => Ico ((m i : ℝ) * 2 ^ k) (((m i : ℝ) + 1) * 2 ^ k)) := by
  ext y
  simp [dyd]

lemma measurableSet_dyd (k : ℤ) (m : Fin n → ℤ) : MeasurableSet (dyd k m : Set 𝔼) := by
  rw [dyd_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin n)).measurable

lemma volume_dyd (k : ℤ) (m : Fin n → ℤ) :
    volume (dyd k m : Set 𝔼) = ENNReal.ofReal (2 ^ k) ^ n := by
  have hm : MeasurableSet (Set.pi univ fun i : Fin n =>
      Ico ((m i : ℝ) * 2 ^ k) (((m i : ℝ) + 1) * 2 ^ k)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  rw [dyd_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin n, ((m i : ℝ) + 1) * 2 ^ k - (m i : ℝ) * 2 ^ k = 2 ^ k := fun i => by ring
  simp [this]

lemma volume_dyd_ne_top (k : ℤ) (m : Fin n → ℤ) : volume (dyd k m : Set 𝔼) ≠ ⊤ := by
  rw [volume_dyd]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma volume_real_dyd (k : ℤ) (m : Fin n → ℤ) :
    volume.real (dyd k m : Set 𝔼) = ((2 : ℝ) ^ k) ^ n := by
  rw [measureReal_def, volume_dyd, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (two_zpow_pos k).le]

/-- The half-open dyadic cube differs from the open cube with the same centre by a null set. -/
lemma volume_dyd_diff_cube (k : ℤ) (m : Fin n → ℤ) :
    volume ((dyd k m : Set 𝔼) \ cube (dctr k m) (2 ^ k / 2)) = 0 := by
  rw [measure_sdiff (cube_dctr_subset_dyd k m) (measurableSet_cube _ _).nullMeasurableSet
    (volume_cube_ne_top _ _), volume_dyd, volume_cube]
  have : (2 : ℝ) * (2 ^ k / 2) = 2 ^ k := by ring
  rw [this, tsub_self]

lemma ae_notMem_dyd_of_notMem_cube (k : ℤ) (m : Fin n → ℤ) :
    ∀ᵐ x : 𝔼, x ∉ cube (dctr k m) (2 ^ k / 2) → x ∉ dyd k m := by
  have := measure_eq_zero_iff_ae_notMem.1 (volume_dyd_diff_cube (n := n) k m)
  filter_upwards [this] with x hx h1 h2
  exact hx ⟨h2, h1⟩

lemma setIntegral_dyd_const (k : ℤ) (m : Fin n → ℤ) (a : ℝ) :
    ∫ _ in (dyd k m : Set 𝔼), a = a * ((2 : ℝ) ^ k) ^ n := by
  rw [setIntegral_const, smul_eq_mul, volume_real_dyd, mul_comm]

/-! ### Dyadic step functions -/

/-- The dyadic step function `∑_{m ∈ M} 1_{Q_{k₀,m}} c_m`. -/
def stepFn (k₀ : ℤ) (M : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → Fin n → ℝ) :
    Fin n → 𝔼 → ℝ :=
  fun i x => ∑ m ∈ M, (dyd k₀ m).indicator (fun _ => c m i) x

variable {k₀ : ℤ} {M : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → Fin n → ℝ}

lemma stepFn_apply_of_mem {m : Fin n → ℤ} {x : 𝔼} (hx : x ∈ dyd k₀ m) (i : Fin n) :
    stepFn k₀ M c i x = if m ∈ M then c m i else 0 := by
  classical
  unfold stepFn
  have hz : ∀ m' ∈ M, m' ≠ m → (dyd k₀ m').indicator (fun _ => c m' i) x = 0 :=
    fun m' _ hm' => indicator_of_notMem (fun h => hm' (dyd_unique h hx)) _
  split_ifs with hm
  · rw [Finset.sum_eq_single_of_mem m hm hz, indicator_of_mem hx]
  · exact Finset.sum_eq_zero fun m' hm' => hz m' hm' fun h => hm (h ▸ hm')

lemma stepFn_eq_zero_of_notMem {x : 𝔼} (hx : ∀ m ∈ M, x ∉ dyd k₀ m) (i : Fin n) :
    stepFn k₀ M c i x = 0 :=
  Finset.sum_eq_zero fun m hm => indicator_of_notMem (hx m hm) _

lemma stepFn_memLp (p : ENNReal) (i : Fin n) : MemLp (stepFn k₀ M c i) p := by
  unfold stepFn
  exact memLp_finsetSum (f := fun m => (dyd k₀ m).indicator (fun _ => c m i)) M fun m _ =>
    memLp_indicator_const p (measurableSet_dyd k₀ m).nullMeasurableSet _
      (Or.inr (volume_dyd_ne_top k₀ m))

lemma stepFn_integrable (i : Fin n) : Integrable (stepFn k₀ M c i) :=
  memLp_one_iff_integrable.1 (stepFn_memLp 1 i)

lemma integrable_nrm1_stepFn : Integrable (nrm1 (stepFn k₀ M c)) :=
  integrable_finsetSum _ fun i _ => (stepFn_integrable i).abs

/-- Truncation of a step function at height `t` is again a step function. -/
lemma stepFn_trunc (t : ℝ) :
    ∃ c' : (Fin n → ℤ) → Fin n → ℝ, ∀ i x, stepFn k₀ M c' i x =
      if t < nrm1 (stepFn k₀ M c) x then stepFn k₀ M c i x else 0 := by
  classical
  refine ⟨fun m i => if t < ∑ j, |c m j| then c m i else 0, fun i x => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_dyd x k₀
  have h1 : ∀ j, stepFn k₀ M c j x = if m ∈ M then c m j else 0 :=
    fun j => stepFn_apply_of_mem hm j
  rw [stepFn_apply_of_mem hm, nrm1]
  simp only [h1]
  by_cases hmM : m ∈ M <;> simp [hmM]

/-! ### Bad and selected cubes -/

section Selection

/-- `Q_{k,m}` is bad: `⨍_Q |f|₁ > t`. -/
def Bad (f : Fin n → 𝔼 → ℝ) (t : ℝ) (k : ℤ) (m : Fin n → ℤ) : Prop :=
  t * ((2 : ℝ) ^ k) ^ n < ∫ x in dyd k m, nrm1 f x

/-- `Q_{p}` is selected: bad, of level `≥ k₀`, and no strictly larger dyadic cube containing it
is bad. -/
def Sel (f : Fin n → 𝔼 → ℝ) (t : ℝ) (k₀ : ℤ) (p : ℤ × (Fin n → ℤ)) : Prop :=
  k₀ ≤ p.1 ∧ Bad f t p.1 p.2 ∧
    ∀ k' m', p.1 < k' → (dyd p.1 p.2 : Set 𝔼) ⊆ dyd k' m' → ¬ Bad f t k' m'

variable {f : Fin n → E n → ℝ} {t : ℝ}

/-- Selected cubes are disjoint. -/
lemma sel_eq_of_mem {p q : ℤ × (Fin n → ℤ)} (hp : Sel f t k₀ p) (hq : Sel f t k₀ q) {x : 𝔼}
    (hxp : x ∈ dyd p.1 p.2) (hxq : x ∈ dyd q.1 q.2) : p = q := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact absurd hq.2.1 (hp.2.2 q.1 q.2 h (dyd_subset_of_le h.le hxp hxq))
  · obtain ⟨k, m⟩ := p
    obtain ⟨k', m'⟩ := q
    simp only at h hxp hxq
    subst h
    rw [dyd_unique hxp hxq]
  · exact absurd hp.2.1 (hq.2.2 p.1 p.2 h (dyd_subset_of_le h.le hxq hxp))

lemma sel_disjoint {p q : ℤ × (Fin n → ℤ)} (hp : Sel f t k₀ p) (hq : Sel f t k₀ q)
    (hpq : p ≠ q) : Disjoint (dyd p.1 p.2 : Set 𝔼) (dyd q.1 q.2) :=
  Set.disjoint_left.2 fun _ hx hx' => hpq (sel_eq_of_mem hp hq hx hx')

/-- Bad cubes are small: `t |Q| < ‖f‖₁`. -/
lemma bad_lt (hf : Integrable (nrm1 f)) {k : ℤ} {m : Fin n → ℤ} (h : Bad f t k m) :
    t * ((2 : ℝ) ^ k) ^ n < ∫ x, nrm1 f x :=
  h.trans_le (setIntegral_le_integral hf (Eventually.of_forall (nrm1_nonneg f)))

/-- Bad levels are bounded above. -/
lemma exists_level_bound [NeZero n] (hf : Integrable (nrm1 f)) (ht : 0 < t) :
    ∃ K : ℤ, ∀ k m, Bad f t k m → k ≤ K := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∫ x, nrm1 f x) / t) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun k m h => ?_⟩
  by_contra hk
  push Not at hk
  have h1 := bad_lt hf h
  have h2 : (2 : ℝ) ^ N ≤ 2 ^ k := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk.le
  have h3 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ n := by
    have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by
      have : (0 : ℤ) ≤ N := by positivity
      omega)
    calc (2 : ℝ) ^ k = (2 ^ k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ k) ^ n := pow_le_pow_right₀ h1k NeZero.one_le
  rw [div_lt_iff₀ ht] at hN
  nlinarith

/-- Every point of a bad cube of level `≥ k₀` lies in a selected cube. -/
lemma exists_sel_of_bad [NeZero n] (hf : Integrable (nrm1 f)) (ht : 0 < t) {k : ℤ}
    {m : Fin n → ℤ} (hk : k₀ ≤ k) (hb : Bad f t k m) {x : 𝔼} (hx : x ∈ dyd k m) :
    ∃ p : ℤ × (Fin n → ℤ), Sel f t k₀ p ∧ x ∈ dyd p.1 p.2 := by
  obtain ⟨K, hK⟩ := exists_level_bound hf ht
  obtain ⟨k₁, ⟨hk₁, m₁, hx₁, hb₁⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k => k₀ ≤ k ∧ ∃ m, x ∈ dyd k m ∧ Bad f t k m)
    ⟨K, fun k ⟨_, m, _, hb⟩ => hK k m hb⟩ ⟨k, hk, m, hx, hb⟩
  refine ⟨(k₁, m₁), ⟨hk₁, hb₁, fun k' m' hk' hsub hb' => ?_⟩, hx₁⟩
  have := hmax k' ⟨hk₁.trans hk'.le, m', hsub hx₁, hb'⟩
  omega

end Selection

/-! ### Finiteness of the selected cubes -/

section Finite

variable {t : ℝ}

/-- A bad cube of level `≥ k₀` contains one of the level-`k₀` cubes of `M`. -/
lemma exists_mem_of_bad (ht : 0 ≤ t) {k : ℤ} {m : Fin n → ℤ} (hk : k₀ ≤ k)
    (hb : Bad (stepFn k₀ M c) t k m) :
    ∃ m' ∈ M, ∃ y, y ∈ dyd k₀ m' ∧ (dyd k₀ m' : Set (E n)) ⊆ dyd k m := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ x ∈ (dyd k m : Set (E n)), nrm1 (stepFn k₀ M c) x = 0 := by
    intro x hx
    have : ∀ m' ∈ M, x ∉ dyd k₀ m' := fun m' hm' hx' =>
      hcon m' hm' x hx' (dyd_subset_of_le hk hx' hx)
    simp [nrm1, stepFn_eq_zero_of_notMem this]
  unfold Bad at hb
  rw [setIntegral_eq_zero_of_forall_eq_zero hz] at hb
  have : 0 ≤ t * ((2 : ℝ) ^ k) ^ n := mul_nonneg ht (pow_nonneg (two_zpow_pos k).le n)
  linarith

/-- There are only finitely many selected cubes. -/
lemma sel_finite (ht : 0 ≤ t) :
    {p : ℤ × (Fin n → ℤ) | Sel (stepFn k₀ M c) t k₀ p}.Finite := by
  classical
  have hex : ∀ p : ℤ × (Fin n → ℤ), ∃ m' : Fin n → ℤ, Sel (stepFn k₀ M c) t k₀ p →
      m' ∈ M ∧ ∃ y, y ∈ dyd k₀ m' ∧ (dyd k₀ m' : Set (E n)) ⊆ dyd p.1 p.2 := by
    intro p
    by_cases hp : Sel (stepFn k₀ M c) t k₀ p
    · obtain ⟨m', hm', y, hy, hsub⟩ := exists_mem_of_bad ht hp.1 hp.2.1
      exact ⟨m', fun _ => ⟨hm', y, hy, hsub⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose φ hφ using hex
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine M.finite_toSet.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hφ p hp).1
  · intro p hp q hq hpq
    obtain ⟨-, y, hy, hsub⟩ := hφ p hp
    obtain ⟨-, -, -, hsub'⟩ := hφ q hq
    exact sel_eq_of_mem hp hq (hsub hy) (hsub' (hpq ▸ hy))

end Finite

/-! ### The pieces `b_Q` -/

section Pieces

/-- The average `⨍_Q fᵢ` over the dyadic cube `Q_p`. -/
def cubeAvg (f : Fin n → E n → ℝ) (p : ℤ × (Fin n → ℤ)) (i : Fin n) : ℝ :=
  (∫ x in dyd p.1 p.2, f i x) / ((2 : ℝ) ^ p.1) ^ n

/-- The bad piece `b_Q = (f − ⨍_Q f) 1_Q`. -/
def bpart (f : Fin n → E n → ℝ) (p : ℤ × (Fin n → ℤ)) : Fin n → E n → ℝ :=
  fun i => (dyd p.1 p.2).indicator fun x => f i x - cubeAvg f p i

variable {f : Fin n → E n → ℝ}

lemma bpart_memLp (q : ENNReal) (hf : ∀ i, MemLp (f i) q) (p : ℤ × (Fin n → ℤ)) (i : Fin n) :
    MemLp (bpart f p i) q := by
  have : IsFiniteMeasure (volume.restrict (dyd p.1 p.2 : Set (E n))) :=
    isFiniteMeasure_restrict.2 (volume_dyd_ne_top _ _)
  exact (memLp_indicator_iff_restrict (measurableSet_dyd _ _).nullMeasurableSet).2
    (((hf i).restrict _).sub (memLp_const _))

lemma integral_bpart (hf : ∀ i, Integrable (f i)) (p : ℤ × (Fin n → ℤ)) (i : Fin n) :
    ∫ x, bpart f p i x = 0 := by
  have hV : ((2 : ℝ) ^ p.1) ^ n ≠ 0 := pow_ne_zero _ (two_zpow_pos _).ne'
  unfold bpart
  rw [integral_indicator (measurableSet_dyd _ _), integral_sub (hf i).integrableOn
    (integrableOn_const (volume_dyd_ne_top _ _)), setIntegral_dyd_const, cubeAvg,
    div_mul_cancel₀ _ hV, sub_self]

lemma bpart_ae_eq_zero (p : ℤ × (Fin n → ℤ)) (i : Fin n) :
    ∀ᵐ x, x ∉ cube (dctr p.1 p.2) (2 ^ p.1 / 2) → bpart f p i x = 0 := by
  filter_upwards [ae_notMem_dyd_of_notMem_cube (n := n) p.1 p.2] with x hx h
  exact indicator_of_notMem (hx h) _

lemma abs_cubeAvg_mul_le (p : ℤ × (Fin n → ℤ)) (i : Fin n) :
    |cubeAvg f p i| * ((2 : ℝ) ^ p.1) ^ n ≤ ∫ x in dyd p.1 p.2, |f i x| := by
  have hV : 0 < ((2 : ℝ) ^ p.1) ^ n := pow_pos (two_zpow_pos _) n
  rw [cubeAvg, abs_div, abs_of_pos hV, div_mul_cancel₀ _ hV.ne']
  exact abs_integral_le_integral_abs

lemma integral_nrm1_bpart_le (hf : ∀ i, Integrable (f i)) (p : ℤ × (Fin n → ℤ)) :
    ∫ x, nrm1 (bpart f p) x ≤ 2 * ∫ x in dyd p.1 p.2, nrm1 f x := by
  have hQ := measurableSet_dyd (n := n) p.1 p.2
  have hfin := volume_dyd_ne_top (n := n) p.1 p.2
  unfold nrm1
  rw [integral_finsetSum _ fun i _ => (memLp_one_iff_integrable.1
      (bpart_memLp 1 (fun j => memLp_one_iff_integrable.2 (hf j)) p i)).abs,
    integral_finsetSum _ fun i _ => (hf i).abs.integrableOn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ∫ x, |bpart f p i x| = ∫ x in dyd p.1 p.2, |f i x - cubeAvg f p i| := by
    rw [← integral_indicator hQ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ (dyd p.1 p.2 : Set (E n)) <;> simp [bpart, hx]
  rw [e]
  calc ∫ x in dyd p.1 p.2, |f i x - cubeAvg f p i|
      ≤ ∫ x in dyd p.1 p.2, (|f i x| + |cubeAvg f p i|) :=
        setIntegral_mono ((hf i).integrableOn.sub (integrableOn_const hfin)).abs
          ((hf i).abs.integrableOn.add (integrableOn_const hfin)) fun x => abs_sub _ _
    _ = (∫ x in dyd p.1 p.2, |f i x|) + |cubeAvg f p i| * ((2 : ℝ) ^ p.1) ^ n := by
        rw [integral_add (hf i).abs.integrableOn (integrableOn_const hfin),
          setIntegral_dyd_const]
    _ ≤ 2 * ∫ x in dyd p.1 p.2, |f i x| := by
        linarith [abs_cubeAvg_mul_le (f := f) p i]

end Pieces

/-! ### The decomposition -/

section Decomposition

variable {f : Fin n → E n → ℝ} {t : ℝ} {S : Finset (ℤ × (Fin n → ℤ))}

lemma sum_indicator_of_mem (hS : ∀ p, p ∈ S ↔ Sel f t k₀ p)
    (h : ℤ × (Fin n → ℤ) → E n → ℝ) {q : ℤ × (Fin n → ℤ)} (hq : q ∈ S) {x : E n}
    (hx : x ∈ dyd q.1 q.2) :
    ∑ p ∈ S, (dyd p.1 p.2).indicator (h p) x = h q x := by
  rw [Finset.sum_eq_single_of_mem q hq fun p hp hpq => indicator_of_notMem
    (fun hxp => hpq (sel_eq_of_mem ((hS p).1 hp) ((hS q).1 hq) hxp hx)) _,
    indicator_of_mem hx]

lemma sum_indicator_of_notMem (h : ℤ × (Fin n → ℤ) → E n → ℝ) {x : E n}
    (hx : ∀ p ∈ S, x ∉ dyd p.1 p.2) :
    ∑ p ∈ S, (dyd p.1 p.2).indicator (h p) x = 0 :=
  Finset.sum_eq_zero fun p hp => indicator_of_notMem (hx p hp) _

lemma sum_indicator_le (hS : ∀ p, p ∈ S ↔ Sel f t k₀ p) (h : E n → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (x : E n) : ∑ p ∈ S, (dyd p.1 p.2).indicator h x ≤ h x := by
  by_cases hx : ∃ p ∈ S, x ∈ dyd p.1 p.2
  · obtain ⟨q, hq, hxq⟩ := hx
    rw [sum_indicator_of_mem hS (fun _ => h) hq hxq]
  · push Not at hx
    rw [sum_indicator_of_notMem (fun _ => h) hx]
    exact h0 x

lemma sum_setIntegral_le (hS : ∀ p, p ∈ S ↔ Sel f t k₀ p) (hf : Integrable (nrm1 f)) :
    ∑ p ∈ S, ∫ x in dyd p.1 p.2, nrm1 f x ≤ ∫ x, nrm1 f x := by
  have e : ∑ p ∈ S, ∫ x in dyd p.1 p.2, nrm1 f x =
      ∫ x, ∑ p ∈ S, (dyd p.1 p.2).indicator (nrm1 f) x := by
    rw [integral_finsetSum _ fun p _ => hf.indicator (measurableSet_dyd _ _)]
    exact Finset.sum_congr rfl fun p _ => (integral_indicator (measurableSet_dyd _ _)).symm
  rw [e]
  exact integral_mono (integrable_finsetSum _ fun p _ => hf.indicator (measurableSet_dyd _ _)) hf
    (sum_indicator_le hS _ (nrm1_nonneg f))

lemma sum_vol_le (hS : ∀ p, p ∈ S ↔ Sel f t k₀ p) (hf : Integrable (nrm1 f)) :
    t * ∑ p ∈ S, ((2 : ℝ) ^ p.1) ^ n ≤ ∫ x, nrm1 f x := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun p hp => ((hS p).1 hp).2.1.le).trans (sum_setIntegral_le hS hf)

/-- On a selected cube, `|⨍_Q f|₁ ≤ 2ⁿ t` (the parent cube is not bad). -/
lemma sum_abs_cubeAvg_le (hS : ∀ p, p ∈ S ↔ Sel f t k₀ p) (hfi : ∀ i, Integrable (f i))
    {q : ℤ × (Fin n → ℤ)} (hq : q ∈ S) :
    ∑ i, |cubeAvg f q i| ≤ 2 ^ n * t := by
  have hf : Integrable (nrm1 f) := integrable_finsetSum _ fun i _ => (hfi i).abs
  have hV : 0 < ((2 : ℝ) ^ q.1) ^ n := pow_pos (two_zpow_pos _) n
  have hpar := ((hS q).1 hq).2.2 (q.1 + 1) (fun i => q.2 i / 2) (by omega)
    (dyd_subset_parent _ _)
  unfold Bad at hpar
  push Not at hpar
  have h1 : (∑ i, |cubeAvg f q i|) * ((2 : ℝ) ^ q.1) ^ n ≤ ∫ x in dyd q.1 q.2, nrm1 f x := by
    rw [Finset.sum_mul]
    unfold nrm1
    rw [integral_finsetSum _ fun i _ => (hfi i).abs.integrableOn]
    exact Finset.sum_le_sum fun i _ => abs_cubeAvg_mul_le q i
  have h2 : ∫ x in dyd q.1 q.2, nrm1 f x ≤ ∫ x in dyd (q.1 + 1) (fun i => q.2 i / 2), nrm1 f x :=
    setIntegral_mono_set hf.integrableOn (Eventually.of_forall (nrm1_nonneg f))
      (dyd_subset_parent q.1 q.2).eventuallySubset
  have h3 : ((2 : ℝ) ^ (q.1 + 1)) ^ n = 2 ^ n * ((2 : ℝ) ^ q.1) ^ n := by
    rw [zpow_add_one₀ two_ne_zero, mul_pow]; ring
  rw [h3] at hpar
  have : (∑ i, |cubeAvg f q i|) * ((2 : ℝ) ^ q.1) ^ n ≤ (2 ^ n * t) * ((2 : ℝ) ^ q.1) ^ n := by
    nlinarith
  exact le_of_mul_le_mul_right this hV

/-- Off the selected cubes, `|f|₁ ≤ t` (here `f` is a step function). -/
lemma nrm1_le_of_notMem [NeZero n] (ht : 0 < t)
    (hS : ∀ p, p ∈ S ↔ Sel (stepFn k₀ M c) t k₀ p) {x : E n}
    (hx : ∀ p ∈ S, x ∉ dyd p.1 p.2) : nrm1 (stepFn k₀ M c) x ≤ t := by
  obtain ⟨m, hm⟩ := exists_mem_dyd x k₀
  have hnb : ¬ Bad (stepFn k₀ M c) t k₀ m := by
    intro hb
    obtain ⟨p, hp, hxp⟩ := exists_sel_of_bad integrable_nrm1_stepFn ht le_rfl hb hm
    exact hx p ((hS p).2 hp) hxp
  have hconst : EqOn (nrm1 (stepFn k₀ M c)) (fun _ => nrm1 (stepFn k₀ M c) x) (dyd k₀ m) := by
    intro y hy
    simp only [nrm1, stepFn_apply_of_mem hy, stepFn_apply_of_mem hm]
  unfold Bad at hnb
  push Not at hnb
  rw [setIntegral_congr_fun (measurableSet_dyd _ _) hconst, setIntegral_dyd_const] at hnb
  exact le_of_mul_le_mul_right hnb (pow_pos (two_zpow_pos k₀) n)

/-- **Calderón–Zygmund decomposition of a dyadic step function** at height `t > 0`:
`f = g + ∑_{Q ∈ S} b_Q` with `S` the (finite) set of selected cubes,
`‖g‖₂² ≤ (1 + 4ⁿ) t ‖f‖₁`, `t ∑_{Q∈S} |Q| ≤ ‖f‖₁`, `∑_Q ‖b_Q‖₁ ≤ 2 ‖f‖₁`
(norms `|·|₁` on the components).  The pieces `b_Q = bpart f Q` have mean zero
(`integral_bpart`) and vanish a.e. outside the open cube with the same centre
(`bpart_ae_eq_zero`). -/
theorem cz_decomposition [NeZero n] (ht : 0 < t) :
    ∃ (S : Finset (ℤ × (Fin n → ℤ))) (g : Fin n → E n → ℝ),
      (∀ i x, stepFn k₀ M c i x = g i x + ∑ p ∈ S, bpart (stepFn k₀ M c) p i x) ∧
      IsL2 g ∧
      ∫ x, ∑ i, g i x ^ 2 ≤ (1 + 4 ^ n) * t * ∫ x, nrm1 (stepFn k₀ M c) x ∧
      t * ∑ p ∈ S, ((2 : ℝ) ^ p.1) ^ n ≤ ∫ x, nrm1 (stepFn k₀ M c) x ∧
      ∑ p ∈ S, ∫ x, nrm1 (bpart (stepFn k₀ M c) p) x ≤ 2 * ∫ x, nrm1 (stepFn k₀ M c) x := by
  set f := stepFn k₀ M c with hf_def
  have hfi : ∀ i, Integrable (f i) := stepFn_integrable
  have hf1 : Integrable (nrm1 f) := integrable_nrm1_stepFn
  set S := (sel_finite (k₀ := k₀) (M := M) (c := c) ht.le).toFinset with hS_def
  have hS : ∀ p, p ∈ S ↔ Sel f t k₀ p := fun p => Set.Finite.mem_toFinset _
  set g : Fin n → E n → ℝ := fun i x => f i x - ∑ p ∈ S, bpart f p i x with hg_def
  have hvol := sum_vol_le hS hf1
  refine ⟨S, g, fun i x => by simp [g], fun i => ?_, ?_, hvol, ?_⟩
  · exact (stepFn_memLp 2 i).sub (memLp_finsetSum (f := fun p => bpart f p i) S
      fun p _ => bpart_memLp 2 (stepFn_memLp 2) p i)
  · -- pointwise bound
    have hpt : ∀ x, ∑ i, g i x ^ 2 ≤ t * nrm1 f x +
        4 ^ n * t ^ 2 * ∑ p ∈ S, (dyd p.1 p.2).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      have hsq : ∑ i, g i x ^ 2 ≤ (∑ i, |g i x|) ^ 2 := by
        simp_rw [← sq_abs (g _ x)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
      by_cases hx : ∃ q ∈ S, x ∈ dyd q.1 q.2
      · obtain ⟨q, hq, hxq⟩ := hx
        have hgq : ∀ i, g i x = cubeAvg f q i := fun i => by
          simp only [hg_def, bpart]
          rw [sum_indicator_of_mem hS (fun p x => f i x - cubeAvg f p i) hq hxq]
          ring
        rw [sum_indicator_of_mem hS (fun _ _ => (1 : ℝ)) hq hxq]
        simp only [hgq] at hsq ⊢
        have h1 := sum_abs_cubeAvg_le hS hfi hq
        have h0 : 0 ≤ ∑ i, |cubeAvg f q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2 : (∑ i, |cubeAvg f q i|) ^ 2 ≤ (2 ^ n * t) ^ 2 := pow_le_pow_left₀ h0 h1 2
        have h3 : (2 ^ n * t) ^ 2 = 4 ^ n * t ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
        have := mul_nonneg ht.le (nrm1_nonneg f x)
        linarith
      · push Not at hx
        have hgx : ∀ i, g i x = f i x := fun i => by
          simp only [hg_def, bpart]
          rw [sum_indicator_of_notMem (fun p x => f i x - cubeAvg f p i) hx, sub_zero]
        rw [sum_indicator_of_notMem (fun _ _ => (1 : ℝ)) hx, mul_zero, add_zero]
        simp only [hgx] at hsq ⊢
        have h1 : nrm1 f x ≤ t := nrm1_le_of_notMem ht hS hx
        have h0 := nrm1_nonneg f x
        unfold nrm1 at h1 h0 ⊢
        nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    have hgL2 : ∀ i, MemLp (g i) 2 := fun i => (stepFn_memLp 2 i).sub
      (memLp_finsetSum (f := fun p => bpart f p i) S fun p _ => bpart_memLp 2 (stepFn_memLp 2) p i)
    have hind : ∀ p ∈ S, Integrable ((dyd p.1 p.2 : Set (E n)).indicator (fun _ => (1 : ℝ))) :=
      fun p _ => (integrable_indicator_iff (measurableSet_dyd _ _)).2
        (integrableOn_const (volume_dyd_ne_top _ _))
    have hsumI : Integrable fun x => ∑ p ∈ S, (dyd p.1 p.2).indicator (fun _ => (1 : ℝ)) x :=
      integrable_finsetSum _ hind
    have hgI : Integrable fun x => ∑ i, g i x ^ 2 :=
      integrable_finsetSum _ fun i _ => (hgL2 i).integrable_sq
    have hrhsI : Integrable fun x => t * nrm1 f x +
        4 ^ n * t ^ 2 * ∑ p ∈ S, (dyd p.1 p.2).indicator (fun _ => (1 : ℝ)) x :=
      (hf1.const_mul t).add (hsumI.const_mul _)
    calc ∫ x, ∑ i, g i x ^ 2
        ≤ ∫ x, (t * nrm1 f x +
            4 ^ n * t ^ 2 * ∑ p ∈ S, (dyd p.1 p.2).indicator (fun _ => (1 : ℝ)) x) :=
          integral_mono hgI hrhsI hpt
      _ = t * (∫ x, nrm1 f x) + 4 ^ n * t ^ 2 * ∑ p ∈ S, ((2 : ℝ) ^ p.1) ^ n := by
          rw [integral_add (hf1.const_mul t) (hsumI.const_mul _),
            integral_const_mul, integral_const_mul, integral_finsetSum _ hind]
          rw [Finset.sum_congr rfl fun p _ => by
            rw [integral_indicator_const _ (measurableSet_dyd _ _), volume_real_dyd, smul_eq_mul,
              mul_one]]
      _ ≤ (1 + 4 ^ n) * t * ∫ x, nrm1 f x := by
          have h4 : (0 : ℝ) ≤ 4 ^ n * t := by positivity
          have := mul_le_mul_of_nonneg_left hvol h4
          linear_combination this
  · calc ∑ p ∈ S, ∫ x, nrm1 (bpart f p) x
        ≤ ∑ p ∈ S, 2 * ∫ x in dyd p.1 p.2, nrm1 f x :=
          Finset.sum_le_sum fun p _ => integral_nrm1_bpart_le hfi p
      _ ≤ 2 * ∫ x, nrm1 f x := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_setIntegral_le hS hf1) (by norm_num)

end Decomposition

end CZ
end Rigidity
