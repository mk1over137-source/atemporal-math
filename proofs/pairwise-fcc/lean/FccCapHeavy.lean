module

public import FccCapBounds

public section

namespace Kissing3D

private theorem capChord {a c x t s : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hs : 1 ≤ s) (ha : s ≤ 134/100)
    (hl : a + c * capMix x 1 t ≤ 2889/1000)
    (hr : a + c * capMix x (134/100) t ≤ 2889/1000) :
    a + c * capMix x s t ≤ 2889/1000 := by
  unfold capMix at *
  have hL := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha)
  have hR := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs)
  have hD := mul_nonneg (mul_nonneg hc ht)
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs))
  linarith only [hL, hR, hD]

private theorem capResidual {x y z w t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hq : x^2+y^2+z^2+w^2 ≤ 1 - 27/100*(x+y+z+w-1)) :
    y^2+z^2+w^2 ≤ capMix x (x+y+z+w) t := by
  have h₁ : y^2+z^2+w^2 ≤ (x+y+z+w-x)^2 := by
    linarith only [mul_nonneg hy hz, mul_nonneg hy hw, mul_nonneg hz hw]
  have h₂ : y^2+z^2+w^2 ≤ 1 - 27/100*(x+y+z+w-1) - x^2 := by linarith only [hq]
  unfold capMix
  linarith only [mul_le_mul_of_nonneg_left h₁ ht,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)]

private theorem capRow {x y z w c t b : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : 1 ≤ x+y+z+w) (ha : x+y+z+w ≤ 134/100)
    (hq : x^2+y^2+z^2+w^2 ≤ 1 - 27/100*(x+y+z+w-1))
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 134/100 - x ≤ b)
    (hp : ∀ {v : ℝ}, 0 ≤ v → v ≤ b → capP v ≤ c*v^2 + 7/1000)
    (hl : capP x + 21/1000 + c * capMix x 1 t ≤ 2889/1000)
    (hr : capP x + 21/1000 + c * capMix x (134/100) t ≤ 2889/1000) :
    capP x + capP y + capP z + capP w ≤ 2889/1000 := by
  have hrest := mul_le_mul_of_nonneg_left (capResidual ht hu hy hz hw hq) hc
  have hpeak := capChord hc ht hs ha hl hr
  linarith only [hrest, hpeak, hp hy (by linarith only [hb, ha, hz, hw]),
    hp hz (by linarith only [hb, ha, hy, hw]), hp hw (by linarith only [hb, ha, hy, hz])]

theorem capHeavy {x y z w : ℝ} (hx : 68/100 ≤ x) (hu : x ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : 1 ≤ x+y+z+w) (ha : x+y+z+w ≤ 134/100)
    (hq : x^2+y^2+z^2+w^2 ≤ 1 - 27/100*(x+y+z+w-1)) :
    capP x + capP y + capP z + capP w ≤ 2889/1000 := by
  rcases le_total x (75/100) with e0 | e0
  · exact capRow (b := 66/100) (t := 100/100) (c := 304/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [hx])
      capRest0 (capPeak0Left hx e0) (capPeak0Right hx e0)
  rcases le_total x (80/100) with e1 | e1
  · exact capRow (b := 59/100) (t := 27/100) (c := 289/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [e0])
      capRest1 (capPeak1Left e0 e1) (capPeak1Right e0 e1)
  rcases le_total x (84/100) with e2 | e2
  · exact capRow (b := 54/100) (t := 30/100) (c := 277/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [e1])
      capRest2 (capPeak2Left e1 e2) (capPeak2Right e1 e2)
  rcases le_total x (88/100) with e3 | e3
  · exact capRow (b := 50/100) (t := 33/100) (c := 267/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [e2])
      capRest3 (capPeak3Left e2 e3) (capPeak3Right e2 e3)
  rcases le_total x (92/100) with e4 | e4
  · exact capRow (b := 46/100) (t := 35/100) (c := 257/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [e3])
      capRest4 (capPeak4Left e3 e4) (capPeak4Right e3 e4)
  rcases le_total x (96/100) with e5 | e5
  · exact capRow (b := 42/100) (t := 37/100) (c := 248/100) hy hz hw hs ha hq
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [e4])
      capRest5 (capPeak5Left e4 e5) (capPeak5Right e4 e5)
  have e6 : x ≤ 100/100 := by linarith only [hu]
  exact capRow (b := 38/100) (t := 39/100) (c := 239/100) hy hz hw hs ha hq
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [e5])
    capRest6 (capPeak6Left e5 e6) (capPeak6Right e5 e6)

end Kissing3D
