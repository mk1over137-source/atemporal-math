/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed these proofs for the Hamiltonian knots manuscript.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Interval and crossing-number consequences of bounds for integer atoms

These implications use only the indicated side of the atom estimates. The estimates
and the deterministic comparison with crossing number are inputs.
-/

open MeasureTheory Filter

noncomputable section

namespace AtomCorollaries

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A : Ω → ℤ} {c C c₀ ε : ℝ} {n : ℕ}

/-- The lower side of the shape envelope at a given size. -/
def Lower (μ : Measure Ω) (A : Ω → ℤ) (n : ℕ) (c C c₀ : ℝ) : Prop :=
  ∀ k : ℤ, |(k : ℝ)| ≤ c₀ * (n : ℝ)^2 * (Real.log n)^2 →
    c * Real.exp (-C * Real.sqrt |(k : ℝ)| / n) ≤ (n : ℝ)^2 * μ.real {ω | A ω = k}

private theorem width (x y : ℝ) :
    y - x - 1 ≤ ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) := by
  rw [Int.card_Icc]
  have hi : (⌊y⌋ : ℝ) + 1 - ⌈x⌉ ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat (⌊y⌋ + 1 - ⌈x⌉)
  linarith [Int.ceil_lt_add_one x, Int.lt_floor_add_one y]

private theorem band_bound (hA : Measurable A) (x y m : ℝ) (hm : 0 ≤ m)
    (h : ∀ k : ℤ, x ≤ (k : ℝ) → (k : ℝ) ≤ y → m ≤ μ.real {ω | A ω = k}) :
    (y - x - 1) * m ≤ μ.real {ω | x ≤ (A ω : ℝ) ∧ (A ω : ℝ) ≤ y} := by
  let S := Finset.Icc ⌈x⌉ ⌊y⌋
  have hi : A ⁻¹' (↑S : Set ℤ) = {ω | x ≤ (A ω : ℝ) ∧ (A ω : ℝ) ≤ y} := by
    ext ω
    simp only [Set.mem_preimage, Finset.mem_coe, S, Finset.mem_Icc, Int.ceil_le,
      Int.le_floor, Set.mem_ofPred_eq]
  rw [← hi, ← sum_measureReal_preimage_singleton S (fun k _ => hA (MeasurableSet.singleton k))]
  refine (mul_le_mul_of_nonneg_right (width x y) hm).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro k hk
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hk
  exact h k hk.1 hk.2

omit [IsFiniteMeasure μ] in
private theorem atom_lower (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) (hn : 0 < n)
    (hlog : 2 * ε ≤ c₀ * Real.log n ^ 2) (h : Lower μ A n c C c₀)
    (k : ℤ) (hk : |(k : ℝ)| ≤ 2 * ε * (n : ℝ)^2) :
    c * Real.exp (-C * Real.sqrt (2 * ε)) / (n : ℝ)^2 ≤ μ.real {ω | A ω = k} := by
  have hnr : (0 : ℝ) < n := by positivity
  have hs : Real.sqrt |(k : ℝ)| ≤ Real.sqrt (2 * ε) * n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hk
  have hg := h k (hk.trans (by
    rw [mul_right_comm c₀]
    exact mul_le_mul_of_nonneg_right hlog (sq_nonneg _)))
  rw [div_le_iff₀ (by positivity), mul_comm (μ.real _)]
  apply le_trans _ hg
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp, le_div_iff₀ hnr, mul_assoc]
  exact mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hC)

private theorem two_bands (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) (hn : 0 < n)
    (hlog : 2 * ε ≤ c₀ * Real.log n ^ 2) (hw : 2 ≤ ε * (n : ℝ)^2)
    (hA : Measurable A) (h : Lower μ A n c C c₀) :
    let d := ε / 2 * (c * Real.exp (-C * Real.sqrt (2 * ε)))
    let w := ε * (n : ℝ)^2
    d ≤ μ.real {ω | w ≤ (A ω : ℝ) ∧ (A ω : ℝ) ≤ 2 * w} ∧
    d ≤ μ.real {ω | -(2 * w) ≤ (A ω : ℝ) ∧ (A ω : ℝ) ≤ -w} := by
  intro d w
  let m := c * Real.exp (-C * Real.sqrt (2 * ε)) / (n : ℝ)^2
  have hm : 0 ≤ m := by unfold m; positivity
  have hd : d ≤ (w - 1) * m := by
    calc
      d = (w / 2) * m := by unfold d w m; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold w; linarith) hm
  have hl := atom_lower hc hC hε hn hlog h
  constructor
  · refine hd.trans ?_
    rw [show w - 1 = 2 * w - w - 1 by ring]
    apply band_bound hA _ _ _ hm
    intro k hk hk'
    exact hl k (abs_le.mpr (by unfold w at *; constructor <;> linarith))
  · refine hd.trans ?_
    rw [show w - 1 = -w - -(2 * w) - 1 by ring]
    apply band_bound hA _ _ _ hm
    intro k hk hk'
    exact hl k (abs_le.mpr (by unfold w at *; constructor <;> linarith))

private theorem threshold (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 * ε ≤ c₀ * Real.log n ^ 2 ∧ 2 ≤ ε * (n : ℝ)^2 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)
  have hw := ((hs.comp ht).const_mul_atTop hε).eventually (eventually_ge_atTop 2)
  have hl := ((hs.comp (Real.tendsto_log_atTop.comp ht)).const_mul_atTop hc₀).eventually
    (eventually_ge_atTop (2 * ε))
  filter_upwards [eventually_gt_atTop 0, hl, hw] with n hn hg hh
  exact ⟨hn,hg,hh⟩

/-- The threshold and the positive mass bound work simultaneously for every law
satisfying the envelope. The two intervals scale as [ε, 2ε] and its reflection. -/
theorem bothsign (hc : 0 < c) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℤ),
        Measurable f → Lower ν f n c C c₀ →
        let w := ε * (n : ℝ)^2
        d ≤ ν.real {ω | w ≤ (f ω : ℝ) ∧ (f ω : ℝ) ≤ 2 * w} ∧
        d ≤ ν.real {ω | -(2 * w) ≤ (f ω : ℝ) ∧ (f ω : ℝ) ≤ -w} := by
  refine ⟨ε / 2 * (c * Real.exp (-C * Real.sqrt (2 * ε))),by positivity,?_⟩
  filter_upwards [threshold hc₀ hε] with n hsize
  obtain ⟨hn,hg,hh⟩ := hsize
  intro X _ ν _ f hf h
  exact two_bands hc hC hε hn hg hh hf h

private theorem integer_window {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℝ) = 2 * ⌊r⌋ + 1 := by
  have hf := Int.floor_nonneg.mpr hr
  have hi := Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by omega)
  have hj : ((Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℤ) = 2 * ⌊r⌋ + 1 := by omega
  exact_mod_cast hj

/-- The sharp integer-window factor for the deterministic coefficient comparison.
The comparison may fail on a null set. -/
theorem crossing_window {M : ℝ} (atom : ∀ k, μ.real {ω | A ω = k} ≤ M)
    (cr : Ω → ℕ) (conway : ∀ᵐ ω ∂μ, |(A ω : ℝ)| ≤ (cr ω : ℝ)^2) (s : ℝ) :
    μ.real {ω | (cr ω : ℝ) ≤ s} ≤ (2 * ⌊s^2⌋ + 1 : ℝ) * M := by
  let S := Finset.Icc (-⌊s^2⌋) ⌊s^2⌋
  let f (k : ℤ) := {ω | A ω = k}
  have h : {ω | (cr ω : ℝ) ≤ s} ≤ᵐ[μ] ⋃ k ∈ S, f k := by
    filter_upwards [conway] with ω hω
    intro hcr
    change (cr ω : ℝ) ≤ s at hcr
    have hv := abs_le.mp (hω.trans (pow_le_pow_left₀ (by positivity) hcr 2))
    apply Set.mem_iUnion₂.mpr
    refine ⟨A ω,?_,rfl⟩
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.cast_neg, Int.le_floor]
    exact ⟨neg_le.mp hv.1,hv.2⟩
  calc
    _ ≤ μ.real (⋃ k ∈ S, f k) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)
    _ ≤ ∑ k ∈ S, μ.real (f k) := measureReal_biUnion_finset_le _ _
    _ ≤ S.card • M := Finset.sum_le_card_nsmul _ _ _ (fun k _ => atom k)
    _ = _ := by rw [nsmul_eq_mul, integer_window (sq_nonneg s)]

/-- The crossing-number estimate with C doubled from the headline point bound. -/
theorem crossing (atom : ∀ k, μ.real {ω | A ω = k} ≤ C / (n : ℝ)^2)
    (cr : Ω → ℕ) (conway : ∀ᵐ ω ∂μ, |(A ω : ℝ)| ≤ (cr ω : ℝ)^2) (s : ℝ) :
    μ.real {ω | (cr ω : ℝ) ≤ s} ≤ 2 * C * (1 + s^2) / (n : ℝ)^2 := by
  have hm := measureReal_nonneg.trans (atom 0)
  calc
    _ ≤ _ := crossing_window atom cr conway s
    _ ≤ 2 * (1 + s^2) * (C / (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith [Int.floor_le (s^2)]) hm
    _ = _ := by ring

/-- Integrate the pointwise uniform frequency bound for an invariant law.
The transformations need not be independent. -/
theorem average_event {ι : Type*} [Fintype ι] [Nonempty ι] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (T : ι → Ω → Ω) (pres : ∀ i, MeasurePreserving (T i) ν ν)
    {E : Set Ω} (hE : MeasurableSet E) {M : ℝ}
    (h : ∀ᵐ ω ∂ν, (∑ i, E.indicator (1 : Ω → ℝ) (T i ω)) ≤
      Fintype.card ι * M) :
    ν.real E ≤ M := by
  classical
  let f (i : ι) := (T i ⁻¹' E).indicator (1 : Ω → ℝ)
  have hs (i : ι) : MeasurableSet (T i ⁻¹' E) := (pres i).measurable hE
  have hi (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : Integrable (f i) ν :=
    (integrable_const (1 : ℝ)).indicator (hs i)
  have he (i : ι) : (∫ ω, f i ω ∂ν) = ν.real E :=
    (integral_indicator_one (hs i)).trans ((pres i).measureReal_preimage hE.nullMeasurableSet)
  have hb : (fun ω => ∑ i, f i ω) ≤ᵐ[ν] fun _ => (Fintype.card ι : ℝ) * M := by
    filter_upwards [h] with ω hω
    simpa [f, Set.indicator_apply] using hω
  have hr := integral_mono_ae (integrable_finsetSum Finset.univ hi)
    (integrable_const _) hb
  rw [integral_finsetSum _ hi, integral_const, probReal_univ, one_smul] at hr
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mp hr

/-- Apply exchangeability of the tuple of vertices to every coefficient atom.
The input bound only needs to hold for almost every vertex tuple. -/
theorem exchangeable_crossing {ν : Measure Ω} [IsProbabilityMeasure ν]
    (T : Equiv.Perm (Fin n) → Ω → Ω) (pres : ∀ i, MeasurePreserving (T i) ν ν)
    (hA : Measurable A)
    (atom : ∀ᵐ ω ∂ν, ∀ k : ℤ,
      ((Finset.univ.filter fun i => A (T i ω) = k).card : ℝ) ≤
        n.factorial * (C / (n : ℝ)^2))
    (cr : Ω → ℕ) (conway : ∀ᵐ ω ∂ν, |(A ω : ℝ)| ≤ (cr ω : ℝ)^2) (s : ℝ) :
    ν.real {ω | (cr ω : ℝ) ≤ s} ≤ 2 * C * (1 + s^2) / (n : ℝ)^2 := by
  classical
  apply crossing (A := A) _ cr conway
  intro k
  apply average_event T pres (hA (MeasurableSet.singleton k))
  filter_upwards [atom] with ω h
  simpa [Set.indicator_apply, Finset.sum_boole, Fintype.card_perm] using h k

/-- Both one-sided tails have uniform positive lower bounds. -/
theorem tails (hc : 0 < c) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℤ),
        Measurable f → Lower ν f n c C c₀ →
        d ≤ ν.real {ω | ε * (n : ℝ)^2 ≤ (f ω : ℝ)} ∧
        d ≤ ν.real {ω | (f ω : ℝ) ≤ -(ε * (n : ℝ)^2)} := by
  obtain ⟨d,hd,ht⟩ := bothsign.{u} hc hC hc₀ hε
  refine ⟨d,hd,?_⟩
  filter_upwards [ht] with n hn
  intro X _ ν _ f hf h
  obtain ⟨hp,hm⟩ := hn ν f hf h
  exact ⟨hp.trans (measureReal_mono fun _ hw => hw.1),
    hm.trans (measureReal_mono fun _ hw => hw.2)⟩

/-- The specific intervals in the corollary. -/
theorem halves (hc : 0 < c) (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℤ),
        Measurable f → Lower ν f n c C c₀ →
        d ≤ ν.real {ω | (n : ℝ)^2 / 2 ≤ (f ω : ℝ) ∧ (f ω : ℝ) ≤ (n : ℝ)^2} ∧
        d ≤ ν.real {ω | -((n : ℝ)^2) ≤ (f ω : ℝ) ∧ (f ω : ℝ) ≤ -((n : ℝ)^2 / 2)} := by
  obtain ⟨d,hd,ht⟩ := bothsign.{u} hc hC hc₀ (show (0 : ℝ) < 1/2 by norm_num)
  refine ⟨d,hd,?_⟩
  filter_upwards [ht] with n hn
  intro X _ ν _ f hf h
  simpa only [show (1:ℝ) / 2 * n^2 = (n:ℝ)^2 / 2 by ring,
    show 2 * ((n:ℝ)^2 / 2) = (n:ℝ)^2 by ring] using hn ν f hf h

/-- Lower envelope for the uniform law on a finite set of tours. -/
def UniformLower {X : Type*} [Fintype X] (A : X → ℤ) (n : ℕ) (c C c₀ : ℝ) : Prop :=
  ∀ k : ℤ, |(k : ℝ)| ≤ c₀ * (n : ℝ)^2 * (Real.log n)^2 →
    c * Real.exp (-C * Real.sqrt |(k : ℝ)| / n) ≤
      (n : ℝ)^2 * (((Finset.univ.filter fun x => A x = k).card : ℝ) / Fintype.card X)

/-- Positive tour count for true and negative tour count for false. -/
def tours {X : Type*} [Fintype X] (sign : Bool) (A : X → ℤ) : ℕ :=
  (Finset.univ.filter fun x => if sign then 0 < A x else A x < 0).card

private theorem count_event {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : X → Prop) [DecidablePred P] :
    Measure.count.real {x | P x} = ((Finset.univ.filter P).card : ℝ) := by
  rw [show {x | P x} = (↑(Finset.univ.filter P) : Set X) by ext; simp,
    Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]

private theorem tour_lower {X : Type*} [Fintype X] [Nonempty X] {f : X → ℤ}
    (hc : 0 < c) (hC : 0 ≤ C) (hn : 0 < n)
    (hlog : 2 * (1/2) ≤ c₀ * Real.log n ^ 2) (hw : 2 ≤ (1/2) * (n : ℝ)^2)
    (h : UniformLower f n c C c₀) (sign : Bool) :
    c * Real.exp (-C) / 4 * Fintype.card X ≤ tours sign f := by
  let : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hs : Lower Measure.count f n (c * Fintype.card X) C c₀ := by
    intro k hk
    rw [count_event, mul_right_comm c]
    have hh := h k hk
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hh
    exact hh
  obtain ⟨hp,hm⟩ := two_bands (by positivity) hC (show (0 : ℝ) < 1/2 by norm_num)
    hn hlog hw (measurable_of_finite f) hs
  norm_num at hp hm
  unfold tours
  rw [← count_event]
  have eq : c * Real.exp (-C) / 4 * Fintype.card X =
      (1:ℝ) / 4 * (c * Fintype.card X * Real.exp (-C)) := by ring
  rw [eq]
  cases sign
  · refine hm.trans (measureReal_mono ?_)
    intro x hx
    have hneg := hx.2
    change f x < 0
    exact_mod_cast (show (f x : ℝ) < 0 by linarith)
  · refine hp.trans (measureReal_mono ?_)
    intro x hx
    have hpos := hx.1
    change 0 < f x
    exact_mod_cast (show (0:ℝ) < f x by linarith)

/-- Any nonempty family of coefficient assignments obeying the envelope has
a minimum count of each sign comparable with (n−1)!. The size inequalities
allow oriented or unoriented tours. -/
theorem minimum_tours (hc : 0 < c) (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {X : Type u} [Fintype X], Fintype.card X ≤ (n-1).factorial →
        (n-1).factorial ≤ 2 * Fintype.card X →
        ∀ (S : Set (X → ℤ)), S.Nonempty → (∀ f ∈ S, UniformLower f n c C c₀) →
        ∀ sign : Bool, let m := sInf (tours sign '' S)
        d * (n-1).factorial ≤ (m : ℝ) ∧ m ≤ (n-1).factorial := by
  refine ⟨c * Real.exp (-C) / 8, by positivity, ?_⟩
  filter_upwards [threshold hc₀ (show (0 : ℝ) < 1/2 by norm_num)] with n hn
  intro X _ hupper hlower S hS h sign m
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    have := Nat.factorial_pos (n-1)
    omega)
  obtain ⟨f,hf,he⟩ := Nat.sInf_mem (hS.image (tours sign))
  change tours sign f = m at he
  rw [← he]
  refine ⟨?_,(Finset.card_le_univ _).trans hupper⟩
  have hle : ((n-1).factorial : ℝ) ≤ 2 * Fintype.card X := by exact_mod_cast hlower
  calc
    _ ≤ c * Real.exp (-C) / 8 * (2 * Fintype.card X) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c * Real.exp (-C) / 4 * Fintype.card X := by ring
    _ ≤ _ := tour_lower hc hC hn.1 hn.2.1 hn.2.2 (h f hf) sign

end AtomCorollaries
