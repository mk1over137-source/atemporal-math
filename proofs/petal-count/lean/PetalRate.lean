/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# From finite counts to the exponential rate for petal cancellation

A single binomial mass bound handles the factorials with the unrounded probabilities.
The counts themselves are separate combinatorial obligations.
-/

open Filter Real
open scoped Topology

namespace PetalRate

noncomputable section

/-- Real parameter before rounding the residual sizes. -/
def b : ℕ → ℝ
  | 0 => 1
  | i + 1 => 1 - (4 / 27) / b i ^ 2

theorem b_gt (i : ℕ) : 2 / 3 < b i := by
  induction i with
  | zero => norm_num [b]
  | succ i hi =>
    have h : 0 < b i := by linarith
    rw [b, lt_sub_comm, div_lt_iff₀ (by positivity)]
    nlinarith

theorem b_pos (i : ℕ) : 0 < b i := by linarith [b_gt i]

theorem b_diff (i : ℕ) :
    b i - b (i+1) = (b i - 2/3)^2 * (b i + 1/3) / b i^2 := by
  have h := b_pos i
  rw [b]
  field_simp
  ring

theorem b_drop (i : ℕ) : b (i+1) < b i := by
  have h := sub_pos.mpr (b_gt i)
  have h' := b_pos i
  apply sub_pos.mp
  rw [b_diff]
  positivity

theorem b_limit : Tendsto b atTop (𝓝 (2/3)) := by
  have hb : BddBelow (Set.range b) := ⟨2/3, by
    rintro _ ⟨i, rfl⟩
    exact (b_gt i).le⟩
  have ht := tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun i => (b_drop i).le)) hb
  set x := ⨅ i, b i
  have hx : 2/3 ≤ x := le_ciInf fun i => (b_gt i).le
  have hx' : 0 < x := by linarith
  have hs : Tendsto (fun i => b i - b (i+1)) atTop (𝓝 0) := by
    simpa using ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  have hr : Tendsto (fun i => b i - b (i+1)) atTop
      (𝓝 ((x - 2/3)^2 * (x + 1/3) / x^2)) := by
    simp_rw [b_diff]
    exact (((ht.sub_const _).pow 2).mul (ht.add_const _)).div (ht.pow 2) (by positivity)
  have he := tendsto_nhds_unique hr hs
  have ex : x = 2/3 := by
    by_contra h
    have hx2 : 0 < x - 2/3 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm h))
    exact (ne_of_gt (by positivity)) he
  rwa [← ex]

/-- Unrounded size relative to the original number of pairs. -/
def mass (i : ℕ) : ℝ := 2 * b i - 1

/-- Weight for each exposed pair. -/
def u (i : ℕ) : ℝ := 27 / 4 * b i ^ 2 * (b i - b (i+1))

/-- Paper's B evaluated at the current weight. -/
def scale (i : ℕ) : ℝ := 27 * b i ^ 4 / mass i

/-- Failure probability for the geometric gap law. -/
def p (i : ℕ) : ℝ := (b i - b (i+1)) / b i

/-- Success probability for the geometric gap law. -/
def q (i : ℕ) : ℝ := b (i+1) / b i

theorem mass_pos (i : ℕ) : 0 < mass i := by unfold mass; linarith [b_gt i]

theorem mass_drop (i : ℕ) : mass (i+1) < mass i := by unfold mass; linarith [b_drop i]

theorem u_pos (i : ℕ) : 0 < u i := by
  have := b_pos i
  have := sub_pos.mpr (b_drop i)
  unfold u
  positivity

theorem scale_pos (i : ℕ) : 0 < scale i := by
  have := b_pos i
  have := mass_pos i
  unfold scale
  positivity

theorem p_pos (i : ℕ) : 0 < p i := div_pos (sub_pos.mpr (b_drop i)) (b_pos i)

theorem q_pos (i : ℕ) : 0 < q i := div_pos (b_pos _) (b_pos i)

theorem p_add_q (i : ℕ) : p i + q i = 1 := by
  unfold p q
  rw [← add_div, sub_add_cancel, div_self (b_pos i).ne']

theorem u_eq (i : ℕ) : u i = 1 - b i ^ 2 * (1 - b i) / (4 / 27) := by
  have := b_pos i
  unfold u
  rw [b]
  field_simp
  ring

theorem u_next (i : ℕ) : u (i+1) = 1 - q i ^ 2 := by
  have := b_pos i
  rw [u_eq, show 1 - b (i+1) = 4/27 / b i^2 by rw [b, sub_sub_cancel]]
  unfold q
  field_simp

theorem ratio_d (i : ℕ) :
    scale i * p i ^ 2 / (2 * u i) = (mass i - mass (i+1)) / mass i := by
  have := b_pos i
  have := mass_pos i
  have := sub_pos.mpr (b_drop i)
  unfold scale p u
  field_simp
  unfold mass
  ring

theorem ratio_r (i : ℕ) :
    scale i * q i ^ 4 / scale (i+1) = mass (i+1) / mass i := by
  have := b_pos i
  have := b_pos (i+1)
  have := mass_pos i
  have := mass_pos (i+1)
  unfold scale q
  field_simp

theorem balance (i : ℕ) :
    mass i - mass (i+1) =
      2 * mass (i+1) * p i / q i +
        (mass (i+1) - mass (i+2)) * q i / (1 + q i) := by
  have hq := q_pos i
  have hb := b_pos i
  have ha := b_pos (i+1)
  have e : mass (i+1) - mass (i+2) = 2 * (1 - q i ^ 2) * (4/27) / b (i+1)^2 := by
    rw [← u_next, u, mass, mass]
    field_simp
    ring
  rw [e, show 1 - q i ^ 2 = (1 - q i) * (1 + q i) by ring]
  field_simp
  unfold mass p q
  field_simp
  have h : (1 - b (i+1)) * b i ^ 2 = 4/27 := by
    rw [b, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]
  grind

/-- Pair count after taking the first i layers off an n-pair word. -/
def size (i n : ℕ) : ℕ := ⌊mass i * n⌋₊

/-- Number of pairs to insert in the layer at step i. -/
def layer (i n : ℕ) : ℕ := size i n - size (i+1) n

@[simp] theorem size_zero (n : ℕ) : size 0 n = n := by norm_num [size, mass, b]

@[simp] theorem u_zero : u 0 = 1 := by norm_num [u_eq, b]

@[simp] theorem scale_zero : scale 0 = 27 := by norm_num [scale, mass, b]

theorem size_le (i n : ℕ) : size (i+1) n ≤ size i n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (mass_drop i).le (Nat.cast_nonneg n))

theorem size_le_start (i n : ℕ) : size i n ≤ n := by
  induction i with
  | zero => simp
  | succ i ih => exact (size_le i n).trans ih

theorem size_layer (i n : ℕ) : size (i+1) n + layer i n = size i n :=
  Nat.add_sub_of_le (size_le i n)

theorem size_limit (i : ℕ) :
    Tendsto (fun n : ℕ => (size i n : ℝ) / n) atTop (𝓝 (mass i)) :=
  (tendsto_nat_floor_mul_div_atTop (mass_pos i).le).comp tendsto_natCast_atTop_atTop

theorem layer_limit (i : ℕ) :
    Tendsto (fun n : ℕ => (layer i n : ℝ) / n) atTop (𝓝 (mass i - mass (i+1))) := by
  simp_rw [layer, Nat.cast_sub (size_le i _), sub_div]
  exact (size_limit i).sub (size_limit (i+1))

theorem layer_grows (i : ℕ) : Tendsto (layer i) atTop atTop := by
  have hi : Tendsto (fun n : ℕ => (layer i n : ℝ)) atTop atTop := by
    refine ((layer_limit i).pos_mul_atTop (sub_pos.mpr (mass_drop i))
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [tendsto_atTop.1 hi m] with n hn
  exact_mod_cast hn

theorem size_grows (i : ℕ) : Tendsto (size i) atTop atTop :=
  tendsto_nat_floor_mul_atTop _ (mass_pos i)

/-- Residual logarithmic contribution to the normalized nth root. -/
def endpoint (i : ℕ) : ℝ :=
  mass i * log (16 / scale i) + (mass i - mass (i+1)) * log (u i)

theorem endpoint_limit : Tendsto endpoint atTop (𝓝 0) := by
  have hm : Tendsto mass atTop (𝓝 (1/3)) := by
    rw [show (1:ℝ)/3 = 2 * (2/3) - 1 by norm_num]
    exact (b_limit.const_mul 2).sub_const 1
  have hs : Tendsto scale atTop (𝓝 16) := by
    rw [show (16:ℝ) = 27 * (2/3)^4 / (1/3) by norm_num]
    exact ((b_limit.pow 4).const_mul 27).div hm (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) := by
    have he := b_limit.comp (tendsto_add_atTop_nat 1)
    rw [show (0:ℝ) = 27/4 * (2/3)^2 * (2/3-2/3) by norm_num]
    exact ((b_limit.pow 2).const_mul (27/4)).mul (b_limit.sub he)
  have ht : Tendsto (fun i => u i * log (u i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_mul_log.tendsto _).comp hu
  have h₁ := hm.mul (((tendsto_const_nhds (x := (16 : ℝ))).div hs
    (by norm_num)).log (by norm_num))
  have h₂ := ((ht.const_mul (8/27)).div (b_limit.pow 2) (by norm_num))
  have he : endpoint = fun i =>
      mass i * log (16 / scale i) + 8/27 * (u i * log (u i)) / b i ^ 2 := by
    ext i
    have := b_pos i
    unfold endpoint mass u
    field_simp
    ring
  rw [he]
  simpa using h₁.add h₂

/-- One term of the binomial expansion already bounds the factorial ratio. -/
theorem factorial_mass {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {n d r : ℕ} (h : r + d = n) :
    n.factorial * x^d * y^r ≤ r.factorial * (d.factorial : ℝ) * (x+y)^n := by
  subst n
  have hs : x^d * y^r * ((r+d).choose d : ℝ) ≤ (x+y)^(r+d) := by
    rw [add_pow]
    have hm : d ∈ Finset.range (r+d+1) := by simp
    have ht := Finset.single_le_sum
      (f := fun i => x^i * y^(r+d-i) * ((r+d).choose i : ℝ)) (by intros; positivity) hm
    simpa using ht
  rw [← Nat.add_choose_mul_factorial_mul_factorial r d]
  push_cast
  convert mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ r.factorial * (d.factorial : ℝ) by positivity) using 1
  ring

theorem sum_weights (i : ℕ) :
    p i ^ 2 / (2 * u i) + q i ^ 4 / scale (i+1) = 1 / scale i := by
  have := scale_pos i
  have := mass_pos i
  apply mul_left_cancel₀ (scale_pos i).ne'
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ratio_d, ratio_r, ← add_div,
      sub_add_cancel, div_self (mass_pos i).ne']
  field_simp

/-- Normalization of counts with d marked pairs at level i. -/
def weight (i n d : ℕ) : ℝ :=
  u i ^ d / (n.factorial * scale i ^ n)

/-- Exponential part of the block and gap extension count before small losses. -/
def extensions (i d r k : ℕ) : ℝ :=
  d.factorial * (2 / p i ^ 2) ^ d * (1 / q i ^ 4) ^ r * u (i+1) ^ k

theorem weight_pos (i n d : ℕ) : 0 < weight i n d := by
  have := scale_pos i
  have := u_pos i
  have := Nat.factorial_pos n
  unfold weight
  positivity

theorem extensions_weight (i n d r k : ℕ) (h : r + d = n) :
    weight (i+1) r k ≤ extensions i d r k * weight i n d := by
  have hp := p_pos i
  have hq := q_pos i
  have hu := u_pos i
  have hv := u_pos (i+1)
  have hb := scale_pos i
  have ha := scale_pos (i+1)
  have hrf := Nat.factorial_pos r
  have hnf := Nat.factorial_pos n
  have he := factorial_mass
    (show 0 ≤ p i ^ 2 / (2 * u i) by positivity)
    (show 0 ≤ q i ^ 4 / scale (i+1) by positivity) h
  rw [sum_weights] at he
  unfold weight extensions
  simp only [div_pow, mul_pow, one_pow] at he ⊢
  field_simp at he ⊢
  exact he

/-- Fixed number of exposed pairs, chosen after specifying the allowed loss. -/
def Seed (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D, ∀ᶠ m : ℕ in atTop,
    (m.factorial : ℝ) * 16^m * exp (-ε * m) ≤ H m D

/-- Inserting a layer into words with a exposed pairs. Additional paired gaps may
be forced to be nonempty up to the prescribed number k of restrictions. -/
def Insertion (H : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ r d k a, 12 ≤ d → a ≤ k → k ≤ r →
    H r a * 2^d * d.factorial * G r d k ≤ H (r+d) d * d^25

/-- The geometric occupancy estimate along the balanced sequence of layer sizes. -/
def GapBound (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ i (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
    exp (-ε*n) * (1 / p i ^ 2) ^ layer i n * (1 / q i ^ 4) ^ size (i+1) n *
      u (i+1) ^ layer (i+1) n ≤ G (size (i+1) n) (layer i n) (layer (i+1) n)

/-- Sufficient lower inputs. H counts distinct requirement words by their number
of exposed pairs and G counts admissible gap lists. Neither is fixed by the type. -/
def Construction (F : ℕ → ℕ) : Prop :=
  ∃ H G, (∀ n d, H n d ≤ F (2*n+1)) ∧ Seed H ∧ Insertion H G ∧ GapBound G

theorem poly_loss (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ exp (ε * n) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt c (one_lt_exp_iff.mpr hε)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  rw [mul_comm, exp_natCast_mul]
  exact (div_le_one (by positivity)).mp hn.le

theorem layer_le (i n : ℕ) : layer i n ≤ size i n := Nat.sub_le _ _

/-- The polynomial price of repairing conflicts can be absorbed into the
exponential loss exactly once per layer. -/
theorem step_count {H G} (hi : Insertion H G) (hg : GapBound G)
    (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a ≤ layer (i+1) n,
      (H (size (i+1) n) a : ℝ) * exp (-ε*n) *
        extensions i (layer i n) (size (i+1) n) (layer (i+1) n) ≤
        H (size i n) (layer i n) := by
  filter_upwards [hg i (ε/2) (by positivity), poly_loss (ε/2) (by positivity) 25,
    tendsto_atTop.1 (layer_grows i) 12] with n hgap hpoly hd
  intro a ha
  have hnat := hi _ _ _ _ hd ha (layer_le (i+1) n)
  rw [size_layer] at hnat
  have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hcast
  have hcast' := hcast.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      ((layer_le i n).trans (size_le_start i n))) 25).trans hpoly) (Nat.cast_nonneg _))
  have hh := (mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ (H (size (i+1) n) a : ℝ) * 2^layer i n * (layer i n).factorial by
      positivity)).trans hcast'
  apply le_of_mul_le_mul_right _ (exp_pos (ε/2*n))
  refine le_trans (le_of_eq ?_) hh
  unfold extensions
  rw [show 2 / p i ^ 2 = 2 * (1 / p i ^ 2) by ring, mul_pow]
  rw [show -(ε/2)*n = -ε*n + ε/2*n by ring, exp_add]
  ring

theorem step_weight {H G} (hi : Insertion H G) (hg : GapBound G)
    (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a ≤ layer (i+1) n,
      (H (size (i+1) n) a : ℝ) * weight (i+1) (size (i+1) n) (layer (i+1) n) *
        exp (-ε*n) ≤ (H (size i n) (layer i n) : ℝ) * weight i (size i n) (layer i n) := by
  filter_upwards [step_count hi hg i ε hε] with n hs
  intro a ha
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (extensions_weight i _ _ _ _ (size_layer i n)) (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs a ha) (weight_pos _ _ _).le

/-- Telescope any fixed positive number of layers. The terminal word is allowed
to have fewer exposed pairs than the number of paired gaps in the last factor. -/
theorem telescope {H G} (hi : Insertion H G) (hg : GapBound G)
    (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a ≤ layer (J+1) n,
      (H (size (J+1) n) a : ℝ) * weight (J+1) (size (J+1) n) (layer (J+1) n) *
        exp (-((J:ℝ)+1)*ε*n) ≤ (H n (layer 0 n) : ℝ) * weight 0 n (layer 0 n) := by
  induction J with
  | zero => simpa using step_weight hi hg 0 ε hε
  | succ J ih =>
    filter_upwards [ih, step_weight hi hg (J+1) ε hε] with n h hs
    intro a ha
    rw [Nat.cast_succ, show -((J:ℝ)+1+1)*ε*n = -ε*n + -((J:ℝ)+1)*ε*n by ring,
      exp_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hs a ha) (exp_pos _).le).trans (h _ le_rfl)

theorem seed_weight {H} (hs : Seed H) (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D, ∀ᶠ n : ℕ in atTop, D ≤ layer i n ∧
      (16 / scale i) ^ size i n * u i ^ layer i n * exp (-ε*n) ≤
        (H (size i n) D : ℝ) * weight i (size i n) (layer i n) := by
  obtain ⟨D, hd⟩ := hs ε hε
  refine ⟨D, ?_⟩
  filter_upwards [(size_grows i).eventually hd, tendsto_atTop.1 (layer_grows i) D]
    with n hn hD
  refine ⟨hD, ?_⟩
  have hex := exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le (α := ℝ) |>.mpr
    (size_le_start i n)) (neg_nonpos.mpr hε.le))
  have hf := Nat.factorial_pos (size i n)
  have hb := scale_pos i
  have h := (mul_le_mul_of_nonneg_left hex
    (show (0:ℝ) ≤ (size i n).factorial * (16:ℝ)^size i n by positivity)).trans hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (weight_pos _ _ _).le)
  unfold weight
  rw [div_pow]
  field_simp

/-- Lower bound with the residual normalized weight at a fixed depth. -/
theorem residual {F} (h : Construction F) (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (27:ℝ)^n * (16 / scale (J+1)) ^ size (J+1) n * u (J+1) ^ layer (J+1) n *
        exp (-ε*n) ≤ (F (2*n+1) : ℝ) / n.factorial := by
  obtain ⟨H, G, hf, hs, hi, hg⟩ := h
  let δ := ε / ((J:ℝ)+2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D, hd⟩ := seed_weight hs (J+1) δ hδ
  filter_upwards [hd, telescope hi hg J δ hδ] with n hseed ht
  have h := (mul_le_mul_of_nonneg_right hseed.2 (exp_pos _).le).trans (ht D hseed.1)
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf n (layer 0 n)))
    (weight_pos _ _ _).le)
  have he : -δ*n + -((J:ℝ)+1)*δ*n = -ε*n := by
    unfold δ
    field_simp
    ring
  rw [mul_assoc _ (exp _) (exp _), ← exp_add, he, weight, u_zero,
    one_pow, scale_zero] at h'
  convert mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 27^n by positivity) using 1
  · ring
  · have := Nat.factorial_pos n
    field_simp

/-- First take the nth root at fixed depth, retaining the exact residual
contribution at the rounded sizes. -/
theorem residual_limit (i : ℕ) (ε : ℝ) :
    Tendsto (fun n : ℕ =>
      ((27:ℝ)^n * (16 / scale i) ^ size i n * u i ^ layer i n * exp (-ε*n)) ^
        ((n:ℝ)⁻¹)) atTop (𝓝 (exp (log 27 + endpoint i - ε))) := by
  have h₁ := (size_limit i).mul_const (log (16 / scale i))
  have h₂ := (layer_limit i).mul_const (log (u i))
  have h := ((h₁.add h₂).const_add (log 27)).sub_const ε
  refine ((continuous_exp.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := scale_pos i
  have := u_pos i
  simp only [Function.comp_apply, rpow_def_of_pos (by positivity :
      0 < (27:ℝ)^n * (16 / scale i) ^ size i n * u i ^ layer i n * exp (-ε*n)),
    log_mul (by positivity : 0 < (27:ℝ)^n * (16 / scale i) ^ size i n * u i ^ layer i n).ne'
      (exp_pos _).ne', log_exp]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow]
  congr 1
  field_simp
  ring

theorem lower_rate {F} (h : Construction F) {a : ℝ} (ha : a < 27) :
    ∀ᶠ n : ℕ in atTop, a < ((F (2*n+1) : ℝ) / n.factorial) ^ ((n:ℝ)⁻¹) := by
  have ht : 0 < max a 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := (log 27 - log (max a 1)) / 2
  have hε : 0 < ε :=
    half_pos (sub_pos.mpr (log_lt_log ht (max_lt ha (by norm_num))))
  obtain ⟨J, hJ⟩ := ((endpoint_limit.comp (tendsto_add_atTop_nat 1)).eventually
    (lt_mem_nhds (neg_lt_zero.mpr hε))).exists
  change -ε < endpoint (J+1) at hJ
  have he : a < exp (log 27 + endpoint (J+1) - ε) := by
    refine lt_of_le_of_lt (le_max_left a 1) ?_
    rw [← log_lt_log_iff ht (exp_pos _), log_exp]
    unfold ε at *
    linarith
  filter_upwards [(residual_limit (J+1) ε).eventually (lt_mem_nhds he),
    residual h J ε hε] with n hn hl
  have := scale_pos (J+1)
  have := u_pos (J+1)
  exact hn.trans_le (rpow_le_rpow (by positivity) hl (by positivity))

theorem upper_limit :
    Tendsto (fun n : ℕ => ((2 * (n:ℝ)+1) * 27^n) ^ ((n:ℝ)⁻¹)) atTop (𝓝 27) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hs := (tendsto_pow_log_div_mul_add_atTop (1/2) (-1/2) 1 (by norm_num)).comp ht
  have he := (continuous_exp.tendsto _).comp (hs.add_const (log 27))
  rw [zero_add, exp_log (by norm_num)] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, pow_one]
  rw [rpow_def_of_pos (by positivity), log_mul (by positivity) (by positivity),
    log_pow, show (1:ℝ)/2 * (2*n+1) + -1/2 = n by ring]
  congr 1
  field_simp

/-- Combining the finite upper bound and the layer construction proves the
nth-root limit, without asserting a full asymptotic equivalent. -/
theorem growth {F : ℕ → ℕ}
    (upper : ∀ n, F (2*n+1) ≤ (2*n+1) * 27^n * n.factorial) (lower : Construction F) :
    Tendsto (fun n : ℕ => ((F (2*n+1) : ℝ) / n.factorial) ^ ((n:ℝ)⁻¹)) atTop (𝓝 27) := by
  refine tendsto_order.mpr ⟨fun _ ha => lower_rate lower ha, ?_⟩
  intro a ha
  filter_upwards [upper_limit.eventually (gt_mem_nhds ha)] with n hn
  refine lt_of_le_of_lt (rpow_le_rpow (by positivity) ?_ (by positivity)) hn
  have := Nat.factorial_pos n
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast upper n

/-! ## Fixed-width seed layers -/

/-- The finite small-layer requirements. The two initial insertions in each
residue class give positive counts. The later restricted gap choices split
the D marked pairs evenly and place the free blocks into exterior gaps. -/
def SmallLayers (H : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ w D : ℕ, D = 2*w → 12 ≤ D →
    (∀ m, 2*D ≤ m → 0 < H m D) ∧
    (∀ r, D ≤ r → w.centralBinom * ((2*r-w).choose w)^2 ≤ G r D D)

private theorem seed_choose (z w : ℕ) :
    z^w ≤ (z+w).choose w * w.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos z)
  calc
    _ ≤ z.factorial * (z+1).ascFactorial w :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ z) w).trans
        (Nat.pow_succ_le_ascFactorial (z+1) w))
    _ = _ := by
      rw [Nat.factorial_mul_ascFactorial, ← Nat.add_choose_mul_factorial_mul_factorial]
      ring

/-- An exact, integer version of the fixed-width layer gain. -/
theorem seed_step {H G} (hi : Insertion H G) (hs : SmallLayers H G)
    {w D r : ℕ} (hw : D = 2*w) (hD : 12 ≤ D) (hr : D ≤ r) :
    H r D * 16^D * (r-w)^D ≤ H (r+D) D * D^27 := by
  have hc : 4^D ≤ D^2 * w.centralBinom^2 := by
    rw [hw, mul_comm 2 w, pow_mul]
    have he := Nat.pow_le_pow_left
      (Nat.four_pow_le_two_mul_self_mul_centralBinom w (by omega)) 2
    rw [mul_pow (2*w), mul_comm 2 w] at he
    exact he
  have hp : (2*(r-w))^D ≤ ((2*r-w).choose w * w.factorial)^2 := by
    have he := Nat.pow_le_pow_left (seed_choose (2*(r-w)) w) 2
    rw [show 2*(r-w)+w = 2*r-w by omega, ← pow_mul, show w*2 = D by omega] at he
    exact he
  have hf : w.centralBinom * w.factorial * w.factorial = D.factorial := by
    rw [hw, Nat.centralBinom, two_mul, Nat.add_choose_mul_factorial_mul_factorial]
  calc
    _ = H r D * 2^D * 4^D * (2*(r-w))^D := by
      rw [show (16:ℕ) = 2*4*2 by rfl]
      simp only [mul_pow]
      ring
    _ ≤ H r D * 2^D * (D^2 * w.centralBinom^2) *
        ((2*r-w).choose w * w.factorial)^2 := by gcongr
    _ = H r D * 2^D * D.factorial * (w.centralBinom * ((2*r-w).choose w)^2) * D^2 := by
      rw [← hf]
      ring
    _ ≤ H r D * 2^D * D.factorial * G r D D * D^2 := by
      gcongr
      exact (hs w D hw hD).2 r hr
    _ ≤ H (r+D) D * D^25 * D^2 := Nat.mul_le_mul_right _ (hi r D D D hD le_rfl hr)
    _ = _ := by ring

private theorem shifted_lower {f : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (hf : ∀ᶠ n in atTop, 0 < f n ∧ f n ≤ f (n+D)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ f n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  have hne : (Finset.Ico N (N+D)).Nonempty := ⟨N, Finset.mem_Ico.mpr (by omega)⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ f hne
  refine ⟨f i, (hN i (Finset.mem_Ico.mp hi).1).1, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < N+D
    · exact hmin m (Finset.mem_Ico.mpr ⟨hm, h⟩)
    · have he := (hN (m-D) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at he
      exact (ih (m-D) (by omega) (by omega)).trans he

private theorem seed_factorial (w D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ((r+D).factorial : ℝ) ≤
      r.factorial * ((r-w : ℕ):ℝ)^D * exp (δ*D) := by
  have ht : Tendsto (fun r : ℕ => (exp δ - 1) * (r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr (one_lt_exp_iff.mpr hδ))
  filter_upwards [tendsto_atTop.1 ht ((D:ℝ)+w*exp δ), eventually_ge_atTop w] with r h hr
  have hr' : ((r+D:ℕ):ℝ) ≤ ((r-w:ℕ):ℝ) * exp δ := by
    rw [Nat.cast_add, Nat.cast_sub hr]
    linarith
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul, mul_assoc, mul_comm δ,
    exp_natCast_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.ascFactorial_le_pow_add r D)).trans
    (by rw [Nat.cast_pow]; gcongr)) (Nat.cast_nonneg _)

private theorem seed_cost {H G} (hi : Insertion H G) (hs : SmallLayers H G)
    {w D : ℕ} (hw : D = 2*w) (hD : 12 ≤ D) {δ : ℝ} (hδ : 0 < δ)
    (hp : (D : ℝ)^27 ≤ exp (δ * D)) :
    ∀ᶠ r : ℕ in atTop,
      (H r D : ℝ) * 16^D * (r+D).factorial ≤
        H (r+D) D * (r.factorial:ℝ) * exp (2*δ*D) := by
  filter_upwards [seed_factorial w D hδ, eventually_ge_atTop D] with r h hr
  have he := Nat.cast_le (α := ℝ) |>.mpr (seed_step hi hs hw hD hr)
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  calc
    _ ≤ (H r D : ℝ) * 16^D * (r.factorial * ((r-w:ℕ):ℝ)^D * exp (δ*D)) := by gcongr
    _ = ((H r D : ℝ) * 16^D * ((r-w:ℕ):ℝ)^D) * r.factorial * exp (δ*D) := by ring
    _ ≤ ((H (r+D) D : ℝ) * exp (δ*D)) * r.factorial * exp (δ*D) := by
      gcongr ?_ * _ * _
      exact he.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
    _ = _ := by rw [show 2*δ*(D:ℝ) = δ*D + δ*D by ring, exp_add]; ring

private theorem seed_shift {H G} (hi : Insertion H G) (hs : SmallLayers H G)
    {w D : ℕ} (hw : D = 2*w) (hD : 12 ≤ D) {δ : ℝ} (hδ : 0 < δ)
    (hp : (D : ℝ)^27 ≤ exp (δ * D)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop,
      c ≤ (H r D : ℝ) * exp (2*δ*r) / (r.factorial * (16:ℝ)^r) := by
  apply shifted_lower (D := D) (by omega)
  filter_upwards [seed_cost hi hs hw hD hδ hp, eventually_ge_atTop (2*D)] with r h hr
  have := (hs w D hw hD).1 r hr
  have := Nat.factorial_pos r
  have := Nat.factorial_pos (r+D)
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add, mul_add, exp_add, pow_add]
  convert mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 16^r * exp (2*δ*r) by positivity)
    using 1 <;> ring

/-- The finite small-layer requirements suffice for all fixed-rate seed estimates. -/
theorem seed {H G} (hi : Insertion H G) (hs : SmallLayers H G) : Seed H := by
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨w, hw⟩ := (eventually_atTop.1 (poly_loss δ hδ 27))
  let D := 2*(w+6)
  have hD : 12 ≤ D := by unfold D; omega
  have hp := hw D (by unfold D; omega)
  obtain ⟨c, hc, h⟩ := seed_shift hi hs rfl hD hδ hp
  have ht := tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (show -(2*δ) < 0 by simp [hδ]))
  refine ⟨D, ?_⟩
  filter_upwards [h, ht.eventually (gt_mem_nhds hc)] with m hm hd
  have he : exp (-(2*δ)*m) ≤ (H m D : ℝ) * exp (2*δ*m) / (m.factorial * (16:ℝ)^m) :=
    hd.le.trans hm
  have := Nat.factorial_pos m
  rw [le_div_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_right _ (exp_pos (2*δ*m))
  refine le_trans (le_of_eq ?_) he
  rw [mul_assoc, ← exp_add, show -ε*(m:ℝ)+2*δ*m = -(2*δ)*m by unfold δ; ring]
  ring

/-! ## The geometric occupancy bound from one finite slice -/

/-- Use a pairs positive only on the first side, a positive only on the second,
and t positive on both. After mandatory entries, each side has h+1 freely
fillable gaps and s blocks left. -/
def GapSlice (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ r d k a t h s : ℕ, k ≤ r → a + a + t = k → h + a = 2*r → a + t + s = d →
    (t+a+a).choose a * (t+a).choose a * ((h+s).choose s)^2 ≤ G r d k

private def Proportion (f : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (f n:ℝ) / n) atTop (𝓝 x)

private theorem Proportion.add {f g x y} (hf : Proportion f x) (hg : Proportion g y) :
    Proportion (fun n => f n + g n) (x+y) := by
  unfold Proportion at *
  simpa only [Nat.cast_add, add_div] using hf.add hg

private theorem Proportion.lt {f g x y} (hf : Proportion f x) (hg : Proportion g y)
    (h : x < y) : ∀ᶠ n : ℕ in atTop, f n < g n := by
  filter_upwards [Tendsto.eventually_lt hf hg h, eventually_gt_atTop 0]
    with n he hn
  exact_mod_cast (div_lt_div_iff_of_pos_right
    (show 0 < (n:ℝ) by positivity)).mp he

private theorem Proportion.sub {f g x y} (hf : Proportion f x) (hg : Proportion g y)
    (h : y < x) : Proportion (fun n => f n - g n) (x-y) := by
  have he := hg.lt hf h
  unfold Proportion at *
  refine (hf.sub hg).congr' ?_
  filter_upwards [he] with n hn
  rw [Nat.cast_sub hn.le, sub_div]

private theorem log_factorial_rate {f x} (hf : Proportion f x) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (log ((f n).factorial : ℝ) - f n * (log n - 1)) / n)
      atTop (𝓝 (x * log x)) := by
  unfold Proportion at hf
  have hft : Tendsto (fun n => (f n:ℝ)) atTop atTop := by
    refine (hf.pos_mul_atTop hx tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hfn : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [tendsto_atTop.1 hft m] with n hn
    exact_mod_cast hn
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.mpr pi_pos).ne').comp hfn
  have hl := (tendsto_pow_log_div_mul_add_atTop (1/2) 0 1 (by norm_num)).comp
    (hft.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have he := ((h.div_atTop tendsto_natCast_atTop_atTop).add
    ((hl.mul hf).const_mul (1/2))).add (hf.mul (hf.log hx.ne'))
  rw [zero_mul, mul_zero, add_zero, zero_add] at he
  refine he.congr' ?_
  filter_upwards [hfn.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with n hpos hn
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, pow_one, add_zero]
  rw [log_div (by positivity) (exp_pos _).ne', log_exp, log_div (by positivity) (by positivity)]
  field_simp
  ring

private theorem log_choose_rate {f g x y} (hf : Proportion f x) (hg : Proportion g y)
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ => log (((f n+g n).choose (g n)):ℝ) / n)
      atTop (𝓝 ((x+y)*log (x+y) - x*log x - y*log y)) := by
  refine (((log_factorial_rate (hf.add hg) (by positivity)).sub
    (log_factorial_rate hf hx)).sub (log_factorial_rate hg hy)).congr fun n => ?_
  have ha := Nat.factorial_pos (f n)
  have hb := Nat.factorial_pos (g n)
  have hp : 0 < (f n+g n).choose (g n) := Nat.choose_pos (by omega)
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    Nat.cast_add]
  ring

private theorem entropy_identity (i : ℕ) {A T L S K R D : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hL : 0 < L) (hS : 0 < S) (hK : T+A+A = K)
    (hR : L+A = R+R) (hD : A+T+S = D)
    (ha : A = K*q i/(1+q i)) (hs : S = L*p i/q i) :
    ((T+A+A)*log (T+A+A) - (T+A)*log (T+A) - A*log A) +
      ((T+A)*log (T+A) - T*log T - A*log A) +
      2*((L+S)*log (L+S) - L*log L - S*log S) =
    D*log (1/p i^2) + R*log (1/q i^4) + K*log (u (i+1)) := by
  have hp := p_pos i
  have hq := q_pos i
  have hu := u_pos (i+1)
  have hv : u (i+1) = p i*(1+q i) := by
    rw [u_next, show p i = 1-q i by linarith [p_add_q i]]
    ring
  have hkp : 0 < K := by rw [← hK]; positivity
  have h₁ : log A = log K + log (p i) + log (q i) - log (u (i+1)) := by
    rw [← log_mul (by positivity) hp.ne', ← log_mul (by positivity) hq.ne',
      ← log_div (by positivity) hu.ne', hv, ha]
    field_simp
  have h₂ : log T = log K + 2*log (p i) - log (u (i+1)) := by
    rw [show (2:ℝ)*log (p i) = log (p i^2) by simp [log_pow],
      ← log_mul hkp.ne' (by positivity),
      ← log_div (by positivity) hu.ne', hv]
    congr 1
    rw [show T = K-A-A by linarith, ha, show p i = 1-q i by linarith [p_add_q i]]
    have : 0 < 1-q i := by linarith [p_add_q i]
    field_simp
    ring
  have h₃ : log L = log (L+S) + log (q i) := by
    rw [← log_mul (by positivity) hq.ne', hs]
    congr 1
    field_simp
    nlinarith [p_add_q i]
  have h₄ : log S = log (L+S) + log (p i) := by
    rw [← log_mul (by positivity) hp.ne', hs]
    congr 1
    field_simp
    nlinarith [p_add_q i]
  rw [h₁, h₂, h₃, h₄, ← hK, ← hD, show R = (L+A)/2 by linarith, one_div, one_div,
    log_inv, log_inv, log_pow, log_pow]
  push_cast
  ring

private theorem gap_log_rate {i : ℕ} {a t l s : ℕ → ℕ} {A T L S : ℝ}
    (ha : Proportion a A) (ht : Proportion t T) (hl : Proportion l L) (hs : Proportion s S)
    (hA : 0 < A) (hT : 0 < T) (hL : 0 < L) (hS : 0 < S)
    (hK : T+A+A = mass (i+1) - mass (i+2)) (hR : L+A = mass (i+1)+mass (i+1))
    (hD : A+T+S = mass i - mass (i+1))
    (hα : A = (mass (i+1) - mass (i+2))*q i/(1+q i)) (hσ : S = L*p i/q i) :
    Tendsto (fun n : ℕ =>
      (log ((((t n+a n+a n).choose (a n) * (t n+a n).choose (a n) *
        ((l n+s n).choose (s n))^2 : ℕ) : ℝ)) -
        log ((1/p i^2)^layer i n * (1/q i^4)^size (i+1) n * u (i+1)^layer (i+1) n)) / n)
      atTop (𝓝 0) := by
  have h₁ := log_choose_rate (ht.add ha) ha (by positivity) hA
  have h₂ := log_choose_rate ht ha hT hA
  have h₃ := log_choose_rate hl hs hL hS
  have h₄ := (layer_limit i).mul_const (log (1/p i^2))
  have h₅ := (size_limit (i+1)).mul_const (log (1/q i^4))
  have h₆ := (layer_limit (i+1)).mul_const (log (u (i+1)))
  have h := ((h₁.add h₂).add (h₃.const_mul 2)).sub ((h₄.add h₅).add h₆)
  rw [entropy_identity i hA hT hL hS hK hR hD hα hσ, sub_self] at h
  refine h.congr fun n => ?_
  have := p_pos i
  have := q_pos i
  have := u_pos (i+1)
  have : 0 < (t n+a n+a n).choose (a n) := Nat.choose_pos (by omega)
  have : 0 < (t n+a n).choose (a n) := Nat.choose_pos (by omega)
  have : 0 < (l n+s n).choose (s n) := Nat.choose_pos (by omega)
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  push_cast
  ring

private theorem gap_of_log {f g : ℕ → ℝ}
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n)
    (h : Tendsto (fun n : ℕ => (log (f n) - log (g n)) / n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-ε*n)*g n ≤ f n := by
  filter_upwards [h.eventually (lt_mem_nhds (neg_lt_zero.mpr hε)),
    eventually_gt_atTop 0] with n he hn
  rw [← log_le_log_iff (mul_pos (exp_pos _) (hg _)) (hf _),
    log_mul (exp_pos _).ne' (hg _).ne', log_exp]
  exact le_sub_iff_add_le.mp ((lt_div_iff₀ (by positivity)).mp he).le

private theorem gap_of_parameters {G} (hg : GapSlice G) (i : ℕ) {ε : ℝ} (hε : 0 < ε)
    (A T L S : ℝ) (hA : 0 < A) (hT : 0 < T) (hL : 0 < L) (hS : 0 < S)
    (hK : T+A+A = mass (i+1) - mass (i+2)) (hR : L+A = mass (i+1)+mass (i+1))
    (hD : A+T+S = mass i - mass (i+1))
    (hα : A = (mass (i+1) - mass (i+2))*q i/(1+q i)) (hσ : S = L*p i/q i) :
    ∀ᶠ n : ℕ in atTop,
      exp (-ε*n) * (1 / p i ^ 2) ^ layer i n * (1 / q i ^ 4) ^ size (i+1) n *
        u (i+1) ^ layer (i+1) n ≤ G (size (i+1) n) (layer i n) (layer (i+1) n) := by
  let a := fun n : ℕ => ⌊A * n⌋₊
  have ha : Proportion a A :=
    (tendsto_nat_floor_mul_div_atTop hA.le).comp tendsto_natCast_atTop_atTop
  have hk : Proportion (layer (i+1)) (T+A+A) := by rw [hK]; exact layer_limit _
  have hd : Proportion (layer i) (A+T+S) := by rw [hD]; exact layer_limit _
  have hr : Proportion (size (i+1)) (mass (i+1)) := size_limit _
  have hr' := hr.add hr
  rw [← hR] at hr'
  have ht := hk.sub (ha.add ha) (by linarith)
  have hl := hr'.sub ha (by linarith)
  rw [show T+A+A-(A+A) = T by ring] at ht
  rw [add_sub_cancel_right] at hl
  have hs := hd.sub (ha.add ht) (by linarith)
  rw [add_sub_cancel_left] at hs
  have he := gap_log_rate ha ht hl hs hA hT hL hS hK hR hD hα hσ
  have hb := gap_of_log (fun n => by
    apply Nat.cast_pos.mpr
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (Nat.pow_pos (Nat.choose_pos (by omega))))
    (fun n => by
      have := p_pos i
      have := q_pos i
      have := u_pos (i+1)
      positivity) he hε
  filter_upwards [hb, (ha.add ha).lt hk (by linarith), ha.lt hr' (by linarith),
    (ha.add ht).lt hd (by linarith)] with n hn ht' hl' hs'
  rw [mul_assoc (exp _), mul_assoc (exp _)]
  refine hn.trans (Nat.cast_le.mpr (hg _ _ _ _ _ _ _ (layer_le _ _) ?_ ?_ ?_))
  all_goals omega

/-- The balanced slice has subexponential probability under the conditioned
geometric law. Only its finite count is needed as input. -/
theorem gap_bound {G} (hg : GapSlice G) : GapBound G := by
  intro i ε hε
  let R := mass (i+1)
  let K := mass (i+1) - mass (i+2)
  let A := K*q i/(1+q i)
  let T := K-(A+A)
  let L := R+R-A
  let S := L*p i/q i
  have hp := p_pos i
  have hq := q_pos i
  have hk : 0 < K := sub_pos.mpr (mass_drop _)
  have hr : 0 < R := mass_pos _
  have hkr : K < R := sub_lt_self _ (mass_pos _)
  have ha : 0 < A := by unfold A; positivity
  have ht : 0 < T := by
    unfold T A
    rw [sub_pos, ← add_div, div_lt_iff₀ (by positivity)]
    nlinarith [p_add_q i, mul_pos hk hp]
  have hl : 0 < L := by unfold T at ht; unfold L; linarith
  have hs : 0 < S := by unfold S; positivity
  refine gap_of_parameters hg i hε A T L S ha ht hl hs ?_ ?_ ?_ rfl rfl
  · change T+A+A = K
    unfold T
    ring
  · exact sub_add_cancel _ _
  · rw [balance]
    change A+T+S = 2*R*p i/q i + A
    unfold T S L A
    field_simp
    rw [show p i = 1-q i by linarith [p_add_q i]]
    ring


private theorem extend_pos {H G} (hi : Insertion H G) (hg : GapSlice G)
    {r d k : ℕ} (hd : 12 ≤ d) (hk : k ≤ r) (hk' : k ≤ 2*d) (hr : 0 < H r k) :
    0 < H (r+d) d := by
  let a := k/2
  let t := k-(a+a)
  have he : a+t ≤ d := by unfold t a; omega
  have h := hg r d k a t (2*r-a) (d-(a+t)) hk
    (by unfold t a; omega) (by unfold a; omega) (by omega)
  have hp : 0 < G r d k := lt_of_lt_of_le (Nat.mul_pos
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.pow_pos (Nat.choose_pos (by omega)))) h
  have h' := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr
    (Nat.pow_pos (by decide))) (Nat.factorial_pos _)) hp) (hi r d k k hd le_rfl hk)
  exact Nat.pos_of_mul_pos_right h'

theorem small_layers {H G} (h0 : 0 < H 0 0) (hi : Insertion H G) (hg : GapSlice G) :
    SmallLayers H G := by
  intro w D hw hD
  constructor
  · intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hr : 12 ≤ m-D := by omega
      rw [← Nat.sub_add_cancel (show D ≤ m by omega)]
      by_cases h : 2*D ≤ m-D
      · exact extend_pos hi hg hD (by omega) (by omega) (ih (m-D) (by omega) h)
      · have hp := extend_pos hi hg hr (by omega) (by omega) h0
        rw [zero_add] at hp
        exact extend_pos hi hg hD le_rfl (by omega) hp
  · intro r hr
    have h := hg r D D w 0 (2*r-w) w hr (by omega) (by omega) (by omega)
    rw [zero_add, Nat.choose_self, mul_one, ← two_mul] at h
    apply le_trans _ h
    rw [Nat.centralBinom]
    gcongr
    omega

/-- The lower construction reduces to inequalities of natural numbers only. -/
theorem construction {F H G} (hf : ∀ n d, H n d ≤ F (2*n+1)) (h0 : 0 < H 0 0)
    (hi : Insertion H G) (hg : GapSlice G) : Construction F :=
  ⟨H, G, hf, seed hi (small_layers h0 hi hg), hi, gap_bound hg⟩

/-- The growth-rate conclusion from the finite upper bound, an inclusion of
the generated words, an empty initial object, and two finite counting bounds. -/
theorem growth_of_counts {F : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {G : ℕ → ℕ → ℕ → ℕ}
    (upper : ∀ n, F (2*n+1) ≤ (2*n+1) * 27^n * n.factorial)
    (hf : ∀ n d, H n d ≤ F (2*n+1)) (h0 : 0 < H 0 0)
    (hi : Insertion H G) (hg : GapSlice G) :
    Tendsto (fun n : ℕ => ((F (2*n+1) : ℝ) / n.factorial) ^ ((n:ℝ)⁻¹)) atTop (𝓝 27) :=
  growth upper (construction hf h0 hi hg)

end

end PetalRate

