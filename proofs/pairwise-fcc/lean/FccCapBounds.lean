module

public import FccCapData

public section

namespace Kissing3D

/- Each interval certificate is a polynomial identity in x with a
nonnegative right hand side on the closed interval. The identity checks
all the supplied rational coefficients. See checks/bounds.py. -/

private theorem capLowPart0 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    capP x ≤ 282/100*x + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/2 - x := sub_nonneg.mpr hy
  have hid : (282/100*x + 7/1000) - (capP x) =
      8262067362297/312500000000000 * (1/2 - x)^5 +
      5700411078885737/125000000000000 * (x - 0) * (1/2 - x)^4 +
      20129389483767177/125000000000000 * (x - 0)^2 * (1/2 - x)^3 +
      56784875352706617/250000000000000 * (x - 0)^3 * (1/2 - x)^2 +
      126518339896404057/1000000000000000 * (x - 0)^4 * (1/2 - x) +
      238049107465559497/10000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capLowPart1 {x : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ 3/4) :
    capP x ≤ 282/100*x + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/2 := sub_nonneg.mpr hx
  have hv : 0 ≤ 3/4 - x := sub_nonneg.mpr hy
  have hid : (282/100*x + 7/1000) - (capP x) =
      238049107465559497/312500000000000 * (3/4 - x)^5 +
      461110642603870377/125000000000000 * (x - 1/2) * (3/4 - x)^4 +
      851361389844013257/125000000000000 * (x - 1/2)^2 * (3/4 - x)^3 +
      1478555943991588137/250000000000000 * (x - 1/2)^3 * (3/4 - x)^2 +
      2378334550092195017/1000000000000000 * (x - 1/2)^4 * (3/4 - x) +
      3568417023431433897/10000000000000000 * (x - 1/2)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capLowPart2 {x : ℝ} (hx : 3/4 ≤ x) (hy : x ≤ 7/8) :
    capP x ≤ 282/100*x + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 3/4 := sub_nonneg.mpr hx
  have hv : 0 ≤ 7/8 - x := sub_nonneg.mpr hy
  have hid : (282/100*x + 7/1000) - (capP x) =
      3568417023431433897/312500000000000 * (7/8 - x)^5 +
      5948581970109911657/125000000000000 * (x - 3/4) * (7/8 - x)^4 +
      9489962385742917417/125000000000000 * (x - 3/4)^2 * (7/8 - x)^3 +
      14334316792615251177/250000000000000 * (x - 3/4)^3 * (7/8 - x)^2 +
      20336676836851712937/1000000000000000 * (x - 3/4)^4 * (7/8 - x) +
      27583552728417102697/10000000000000000 * (x - 3/4)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capLowPart3 {x : ℝ} (hx : 7/8 ≤ x) (hy : x ≤ 1) :
    capP x ≤ 282/100*x + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 7/8 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1 - x := sub_nonneg.mpr hy
  have hid : (282/100*x + 7/1000) - (capP x) =
      27583552728417102697/10000000000000000 * (1 - x)^5 +
      22646487161141843/3125000000000 * (x - 7/8) * (1 - x)^4 +
      38891120229029/7812500000 * (x - 7/8)^2 * (1 - x)^3 +
      13517220307/19531250 * (x - 7/8)^3 * (1 - x)^2 +
      723370512/390625 * (x - 7/8)^4 * (1 - x) +
      25910272/15625 * (x - 7/8)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capLow {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : capP x ≤ 282/100*x + 7/1000 := by
  rcases le_total x (1/2) with h0 | h0
  · exact capLowPart0 hx h0
  rcases le_total x (3/4) with h1 | h1
  · exact capLowPart1 h0 h1
  rcases le_total x (7/8) with h2 | h2
  · exact capLowPart2 h1 h2
  exact capLowPart3 h2 hy

theorem capShort {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 68/100) : capP x ≤ 212/100*x + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 68/100 - x := sub_nonneg.mpr hy
  have hid : (212/100*x + 7/1000) - (capP x) =
      8262067362297/1453933568000000 * (68/100 - x)^5 +
      9129078716849607/908708480000000 * (x - 0) * (68/100 - x)^4 +
      180233562382876543/5679428000000000 * (x - 0)^2 * (68/100 - x)^3 +
      3150995049555693507/70992850000000000 * (x - 0)^3 * (68/100 - x)^2 +
      6174756377263768217/443705312500000000 * (x - 0)^4 * (68/100 - x) +
      670399518203202651/3466447753906250000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart0 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/8) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/8 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      108262067362297/305175781250 * (1/8 - x)^5 +
      509983483059519/488281250000 * (x - 0) * (1/8 - x)^4 +
      1991756855438713/1953125000000 * (x - 0)^2 * (1/8 - x)^3 +
      9662889130431551/15625000000000 * (x - 0)^3 * (1/8 - x)^2 +
      118446288313886777/250000000000000 * (x - 0)^4 * (1/8 - x) +
      1944145343257962879/10000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart1 {x : ℝ} (hx : 1/8 ≤ x) (hy : x ≤ 1/4) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/8 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/4 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      1944145343257962879/10000000000000000 * (1/4 - x)^5 +
      1470360190002415771/1000000000000000 * (x - 1/8) * (1/4 - x)^4 +
      1151181262833773479/250000000000000 * (x - 1/8)^2 * (1/4 - x)^3 +
      859136123003958371/125000000000000 * (x - 1/8)^3 * (1/4 - x)^2 +
      597308103428129679/125000000000000 * (x - 1/8)^4 * (1/4 - x) +
      388475951705691371/312500000000000 * (x - 1/8)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart2 {x : ℝ} (hx : 1/4 ≤ x) (hy : x ≤ 1/2) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/4 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/2 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      388475951705691371/10000000000000000 * (1/2 - x)^5 +
      284059875844472217/1000000000000000 * (x - 1/4) * (1/2 - x)^4 +
      192892766946600659/250000000000000 * (x - 1/4)^2 * (1/2 - x)^3 +
      117821968462002193/125000000000000 * (x - 1/4)^3 * (1/2 - x)^2 +
      62925787258367611/125000000000000 * (x - 1/4)^4 * (1/2 - x) +
      30049107465559497/312500000000000 * (x - 1/4)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart3 {x : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ 3/4) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/2 := sub_nonneg.mpr hx
  have hv : 0 ≤ 3/4 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      30049107465559497/312500000000000 * (3/4 - x)^5 +
      57270642603870377/125000000000000 * (x - 1/2) * (3/4 - x)^4 +
      95201389844013257/125000000000000 * (x - 1/2)^2 * (3/4 - x)^3 +
      123675943991588137/250000000000000 * (x - 1/2)^3 * (3/4 - x)^2 +
      92254550092195017/1000000000000000 * (x - 1/2)^4 * (3/4 - x) +
      61217023431433897/10000000000000000 * (x - 1/2)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart4 {x : ℝ} (hx : 3/4 ≤ x) (hy : x ≤ 13/16) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 3/4 := sub_nonneg.mpr hx
  have hv : 0 ≤ 13/16 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      61217023431433897/9765625000000 * (13/16 - x)^5 +
      121576016972779451/7812500000000 * (x - 3/4) * (13/16 - x)^4 +
      180038359908299633/15625000000000 * (x - 3/4)^2 * (13/16 - x)^3 +
      472890935843166739/62500000000000 * (x - 3/4)^3 * (13/16 - x)^2 +
      5895763854023855737/500000000000000 * (x - 3/4)^4 * (13/16 - x) +
      64635886019576489771/10000000000000000 * (x - 3/4)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart5 {x : ℝ} (hx : 13/16 ≤ x) (hy : x ≤ 7/8) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 13/16 := sub_nonneg.mpr hx
  have hv : 0 ≤ 7/8 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      64635886019576489771/10000000000000000 * (7/8 - x)^5 +
      52844358311528778297/1000000000000000 * (x - 13/16) * (7/8 - x)^4 +
      42944394346853733779/250000000000000 * (x - 13/16)^2 * (7/8 - x)^3 +
      33495687246284959153/125000000000000 * (x - 13/16)^3 * (7/8 - x)^2 +
      25003146402120528571/125000000000000 * (x - 13/16)^4 * (7/8 - x) +
      17957952728417102697/312500000000000 * (x - 13/16)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capMidPart6 {x : ℝ} (hx : 7/8 ≤ x) (hy : x ≤ 1) :
    capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 7/8 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1 - x := sub_nonneg.mpr hy
  have hid : (34/10*x^2 - 2/10*x + 17/1000) - (capP x) =
      17957952728417102697/10000000000000000 * (1 - x)^5 +
      45110487161141843/3125000000000 * (x - 7/8) * (1 - x)^4 +
      352331120229029/7812500000 * (x - 7/8)^2 * (1 - x)^3 +
      1333917220307/19531250 * (x - 7/8)^3 * (1 - x)^2 +
      19635370512/390625 * (x - 7/8)^4 * (1 - x) +
      225590272/15625 * (x - 7/8)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capMid {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : capP x ≤ 34/10*x^2 - 2/10*x + 17/1000 := by
  rcases le_total x (1/8) with h0 | h0
  · exact capMidPart0 hx h0
  rcases le_total x (1/4) with h1 | h1
  · exact capMidPart1 h0 h1
  rcases le_total x (1/2) with h2 | h2
  · exact capMidPart2 h1 h2
  rcases le_total x (3/4) with h3 | h3
  · exact capMidPart3 h2 h3
  rcases le_total x (13/16) with h4 | h4
  · exact capMidPart4 h3 h4
  rcases le_total x (7/8) with h5 | h5
  · exact capMidPart5 h4 h5
  exact capMidPart6 h5 hy

private theorem capTopPart0 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/8) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/8 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      748262067362297/305175781250 * (1/8 - x)^5 +
      4549983483059519/488281250000 * (x - 0) * (1/8 - x)^4 +
      26271756855438713/1953125000000 * (x - 0)^2 * (1/8 - x)^3 +
      144382889130431551/15625000000000 * (x - 0)^3 * (1/8 - x)^2 +
      758446288313886777/250000000000000 * (x - 0)^4 * (1/8 - x) +
      3869265343257962879/10000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart1 {x : ℝ} (hx : 1/8 ≤ x) (hy : x ≤ 1/4) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/8 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/4 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      3869265343257962879/10000000000000000 * (1/4 - x)^5 +
      835480190002415771/1000000000000000 * (x - 1/8) * (1/4 - x)^4 +
      111821262833773479/250000000000000 * (x - 1/8)^2 * (1/4 - x)^3 +
      16896123003958371/125000000000000 * (x - 1/8)^3 * (1/4 - x)^2 +
      34108103428129679/125000000000000 * (x - 1/8)^4 * (1/4 - x) +
      45435951705691371/312500000000000 * (x - 1/8)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart2 {x : ℝ} (hx : 1/4 ≤ x) (hy : x ≤ 1/2) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/4 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1/2 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      45435951705691371/10000000000000000 * (1/2 - x)^5 +
      51099875844472217/1000000000000000 * (x - 1/4) * (1/2 - x)^4 +
      55292766946600659/250000000000000 * (x - 1/4)^2 * (1/2 - x)^3 +
      43261968462002193/125000000000000 * (x - 1/4)^3 * (1/2 - x)^2 +
      25165787258367611/125000000000000 * (x - 1/4)^4 * (1/2 - x) +
      12129107465559497/312500000000000 * (x - 1/4)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart3 {x : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ 5/8) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 1/2 := sub_nonneg.mpr hx
  have hv : 0 ≤ 5/8 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      12129107465559497/9765625000000 * (5/8 - x)^5 +
      47608857534989371/7812500000000 * (x - 1/2) * (5/8 - x)^4 +
      177920390121732753/15625000000000 * (x - 1/2)^2 * (5/8 - x)^3 +
      625404854026588179/62500000000000 * (x - 1/2)^3 * (5/8 - x)^2 +
      2044741741054022297/500000000000000 * (x - 1/2)^4 * (5/8 - x) +
      6269654318745504171/10000000000000000 * (x - 1/2)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart4 {x : ℝ} (hx : 5/8 ≤ x) (hy : x ≤ 11/16) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 5/8 := sub_nonneg.mpr hx
  have hv : 0 ≤ 11/16 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      6269654318745504171/312500000000000 * (11/16 - x)^5 +
      425199839680816933/5000000000000 * (x - 5/8) * (11/16 - x)^4 +
      694382589913536531/5000000000000 * (x - 5/8)^2 * (11/16 - x)^3 +
      216959620674656049/2000000000000 * (x - 5/8)^3 * (11/16 - x)^2 +
      64653391163979067/1600000000000 * (x - 5/8)^4 * (11/16 - x) +
      18678306601903337/3200000000000 * (x - 5/8)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart5 {x : ℝ} (hx : 11/16 ≤ x) (hy : x ≤ 3/4) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 11/16 := sub_nonneg.mpr hx
  have hv : 0 ≤ 3/4 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      18678306601903337/3200000000000 * (3/4 - x)^5 +
      14369070922768809/800000000000 * (x - 11/16) * (3/4 - x)^4 +
      9345843520612201/500000000000 * (x - 11/16)^2 * (3/4 - x)^3 +
      5724463518223913/625000000000 * (x - 11/16)^3 * (3/4 - x)^2 +
      1619206819147669/312500000000 * (x - 11/16)^4 * (3/4 - x) +
      25377023431433897/9765625000000 * (x - 11/16)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

private theorem capTopPart6 {x : ℝ} (hx : 3/4 ≤ x) (hy : x ≤ 1) :
    capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 3/4 := sub_nonneg.mpr hx
  have hv : 0 ≤ 1 - x := sub_nonneg.mpr hy
  have hid : (4*x^2 - 74/100*x + 81/1000) - (capP x) =
      25377023431433897/10000000000000000 * (1 - x)^5 +
      270015458370243/6250000000000 * (x - 3/4) * (1 - x)^4 +
      11647983404829/31250000000 * (x - 3/4)^2 * (1 - x)^3 +
      174149769107/156250000 * (x - 3/4)^3 * (1 - x)^2 +
      527998657/390625 * (x - 3/4)^4 * (1 - x) +
      9033696/15625 * (x - 3/4)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capTop {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : capP x ≤ 4*x^2 - 74/100*x + 81/1000 := by
  rcases le_total x (1/8) with h0 | h0
  · exact capTopPart0 hx h0
  rcases le_total x (1/4) with h1 | h1
  · exact capTopPart1 h0 h1
  rcases le_total x (1/2) with h2 | h2
  · exact capTopPart2 h1 h2
  rcases le_total x (5/8) with h3 | h3
  · exact capTopPart3 h2 h3
  rcases le_total x (11/16) with h4 | h4
  · exact capTopPart4 h3 h4
  rcases le_total x (3/4) with h5 | h5
  · exact capTopPart5 h4 h5
  exact capTopPart6 h5 hy

theorem capRest0 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 66/100) : capP x ≤ 304/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 66/100 - x := sub_nonneg.mpr hy
  have hid : (304/100*x^2 + 7/1000) - (capP x) =
      2754022454099/417444192000000 * (66/100 - x)^5 +
      620457508477523/4174441920000000 * (x - 0) * (66/100 - x)^4 +
      66882904195985057/34787016000000000 * (x - 0)^2 * (66/100 - x)^3 +
      77865331803367989667/5218052400000000000 * (x - 0)^3 * (66/100 - x)^2 +
      2208253028042700510259/521805240000000000000 * (x - 0)^4 * (66/100 - x) +
      2524760358478048145681/43483770000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak0Left {x : ℝ} (hx : 68/100 ≤ x) (hy : x ≤ 75/100) :
    capP x + 21/1000 + 304/100 * capMix x (1) (100/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 68/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 75/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 304/100 * capMix x (1) (100/100)) =
      247676869813750709952/366363525390625 * (75/100 - x)^5 +
      9547803336778633191/2930908203125 * (x - 68/100) * (75/100 - x)^4 +
      11728623633038898821/1875781250000 * (x - 68/100)^2 * (75/100 - x)^3 +
      3586200476484711019/600250000000 * (x - 68/100)^3 * (75/100 - x)^2 +
      155946039619296263/54880000000 * (x - 68/100)^4 * (75/100 - x) +
      1323122431918776271/2458624000000 * (x - 68/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak0Right {x : ℝ} (hx : 68/100 ≤ x) (hy : x ≤ 75/100) :
    capP x + 21/1000 + 304/100 * capMix x (134/100) (100/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 68/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 75/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 304/100 * capMix x (134/100) (100/100)) =
      26876088563750709952/366363525390625 * (75/100 - x)^5 +
      968115836778633191/2930908203125 * (x - 68/100) * (75/100 - x)^4 +
      1069623633038898821/1875781250000 * (x - 68/100)^2 * (75/100 - x)^3 +
      278680476484711019/600250000000 * (x - 68/100)^3 * (75/100 - x)^2 +
      66291077335073841/384160000000 * (x - 68/100)^4 * (75/100 - x) +
      7576393131253753/351232000000 * (x - 68/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest1 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 59/100) : capP x ≤ 289/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 59/100 - x := sub_nonneg.mpr hy
  have hid : (289/100*x^2 + 7/1000) - (capP x) =
      8262067362297/714924299000000 * (59/100 - x)^5 +
      3415536441737137/14298485980000000 * (x - 0) * (59/100 - x)^4 +
      1473498571265621977/714924299000000000 * (x - 0)^2 * (59/100 - x)^3 +
      1240705046416963292817/71492429900000000000 * (x - 0)^3 * (59/100 - x)^2 +
      94311453807972565905657/14298485980000000000000 * (x - 0)^4 * (59/100 - x) +
      308087514100446332296497/7149242990000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak1Left {x : ℝ} (hx : 75/100 ≤ x) (hy : x ≤ 80/100) :
    capP x + 21/1000 + 289/100 * capMix x (1) (27/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 75/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 80/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 289/100 * capMix x (1) (27/100)) =
      1256609023431433897/3200000000000 * (80/100 - x)^5 +
      1367739860101053337/800000000000 * (x - 75/100) * (80/100 - x)^4 +
      1459297063580330777/500000000000 * (x - 75/100)^2 * (80/100 - x)^3 +
      1518994610779966217/625000000000 * (x - 75/100)^3 * (80/100 - x)^2 +
      1532267651750659657/1562500000000 * (x - 75/100)^4 * (80/100 - x) +
      1483188569683111097/9765625000000 * (x - 75/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak1Right {x : ℝ} (hx : 75/100 ≤ x) (hy : x ≤ 80/100) :
    capP x + 21/1000 + 289/100 * capMix x (134/100) (27/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 75/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 80/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 289/100 * capMix x (134/100) (27/100)) =
      957772850631433897/3200000000000 * (80/100 - x)^5 +
      1062111956101053337/800000000000 * (x - 75/100) * (80/100 - x)^4 +
      1162158823580330777/500000000000 * (x - 75/100)^2 * (80/100 - x)^3 +
      1253692610779966217/625000000000 * (x - 75/100)^3 * (80/100 - x)^2 +
      1333291151750659657/1562500000000 * (x - 75/100)^4 * (80/100 - x) +
      1400281694683111097/9765625000000 * (x - 75/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest2 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 54/100) : capP x ≤ 277/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 54/100 - x := sub_nonneg.mpr hy
  have hid : (277/100*x^2 + 7/1000) - (capP x) =
      2754022454099/153055008000000 * (54/100 - x)^5 +
      532683620155237/1530550080000000 * (x - 0) * (54/100 - x)^4 +
      78166111234916531/38263752000000000 * (x - 0)^2 * (54/100 - x)^3 +
      36597168783084602053/1913187600000000000 * (x - 0)^3 * (54/100 - x)^2 +
      1624390638383875875539/191318760000000000000 * (x - 0)^4 * (54/100 - x) +
      2017748346125449686757/47829690000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak2Left {x : ℝ} (hx : 80/100 ≤ x) (hy : x ≤ 84/100) :
    capP x + 21/1000 + 277/100 * capMix x (1) (30/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 80/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 84/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 277/100 * capMix x (1) (30/100)) =
      3340188569683111097/3200000000000 * (84/100 - x)^5 +
      3664077217098675397/800000000000 * (x - 80/100) * (84/100 - x)^4 +
      991341808691746643/125000000000 * (x - 80/100)^2 * (84/100 - x)^3 +
      8451707023464761119/1250000000000 * (x - 80/100)^3 * (84/100 - x)^2 +
      2212835430848698211/781250000000 * (x - 80/100)^4 * (84/100 - x) +
      4546089616284495097/9765625000000 * (x - 80/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak2Right {x : ℝ} (hx : 80/100 ≤ x) (hy : x ≤ 84/100) :
    capP x + 21/1000 + 277/100 * capMix x (134/100) (30/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 80/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 84/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 277/100 * capMix x (134/100) (30/100)) =
      2368957319683111097/3200000000000 * (84/100 - x)^5 +
      2626625654598675397/800000000000 * (x - 80/100) * (84/100 - x)^4 +
      722321789160496643/125000000000 * (x - 80/100)^2 * (84/100 - x)^3 +
      6313342765652261119/1250000000000 * (x - 80/100)^3 * (84/100 - x)^2 +
      1717045330751041961/781250000000 * (x - 80/100)^4 * (84/100 - x) +
      116804256006632171/305175781250 * (x - 80/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest3 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 50/100) : capP x ≤ 267/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 50/100 - x := sub_nonneg.mpr hy
  have hid : (267/100*x^2 + 7/1000) - (capP x) =
      8262067362297/312500000000000 * (50/100 - x)^5 +
      60411078885737/125000000000000 * (x - 0) * (50/100 - x)^4 +
      239389483767177/125000000000000 * (x - 0)^2 * (50/100 - x)^3 +
      5124875352706617/250000000000000 * (x - 0)^3 * (50/100 - x)^2 +
      10118339896404057/1000000000000000 * (x - 0)^4 * (50/100 - x) +
      449107465559497/10000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak3Left {x : ℝ} (hx : 84/100 ≤ x) (hy : x ≤ 88/100) :
    capP x + 21/1000 + 267/100 * capMix x (1) (33/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 84/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 88/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 267/100 * capMix x (1) (33/100)) =
      8638008561596995097/9765625000000 * (88/100 - x)^5 +
      14943704260113239333/3906250000000 * (x - 84/100) * (88/100 - x)^4 +
      204398382818200972871/31250000000000 * (x - 84/100)^2 * (88/100 - x)^3 +
      43187639211151992343/7812500000000 * (x - 84/100)^3 * (88/100 - x)^2 +
      1157044291269531762357/500000000000000 * (x - 84/100)^4 * (88/100 - x) +
      3857717676189890328571/10000000000000000 * (x - 84/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak3Right {x : ℝ} (hx : 84/100 ≤ x) (hy : x ≤ 88/100) :
    capP x + 21/1000 + 267/100 * capMix x (134/100) (33/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 84/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 88/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 267/100 * capMix x (134/100) (33/100)) =
      10886815005274068319/19531250000000 * (88/100 - x)^5 +
      4734364718557596229/1953125000000 * (x - 84/100) * (88/100 - x)^4 +
      131426422368982222871/31250000000000 * (x - 84/100)^2 * (88/100 - x)^3 +
      28601558278534804843/7812500000000 * (x - 84/100)^3 * (88/100 - x)^2 +
      807310795175781762357/500000000000000 * (x - 84/100)^4 * (88/100 - x) +
      2926868066814890328571/10000000000000000 * (x - 84/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest4 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 46/100) : capP x ≤ 257/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 46/100 - x := sub_nonneg.mpr hy
  have hid : (257/100*x^2 + 7/1000) - (capP x) =
      8262067362297/205962976000000 * (46/100 - x)^5 +
      1422503083821139/2059629760000000 * (x - 0) * (46/100 - x)^4 +
      84984868505608993/51490744000000000 * (x - 0)^2 * (46/100 - x)^3 +
      56006225462736489291/2574537200000000000 * (x - 0)^3 * (46/100 - x)^2 +
      3048211060677066543817/257453720000000000000 * (x - 0)^4 * (46/100 - x) +
      3455668803958379878979/64363430000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak4Left {x : ℝ} (hx : 88/100 ≤ x) (hy : x ≤ 92/100) :
    capP x + 21/1000 + 257/100 * capMix x (1) (35/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 88/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 92/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 257/100 * capMix x (1) (35/100)) =
      6440342676189890328571/10000000000000000 * (92/100 - x)^5 +
      2755266593650826803857/1000000000000000 * (x - 88/100) * (92/100 - x)^4 +
      1176991840868627034119/250000000000000 * (x - 88/100)^2 * (92/100 - x)^3 +
      506142074070487127873/125000000000000 * (x - 88/100)^3 * (92/100 - x)^2 +
      221989485807226852291/125000000000000 * (x - 88/100)^4 * (92/100 - x) +
      101101030982185790097/312500000000000 * (x - 88/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak4Right {x : ℝ} (hx : 88/100 ≤ x) (hy : x ≤ 92/100) :
    capP x + 21/1000 + 257/100 * capMix x (134/100) (35/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 88/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 92/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 257/100 * capMix x (134/100) (35/100)) =
      4093711816814890328571/10000000000000000 * (92/100 - x)^5 +
      1820880851463326803857/1000000000000000 * (x - 88/100) * (92/100 - x)^4 +
      829263813524877034119/250000000000000 * (x - 88/100)^2 * (92/100 - x)^3 +
      392010482273612127873/125000000000000 * (x - 88/100)^3 * (92/100 - x)^2 +
      194789900846289352291/125000000000000 * (x - 88/100)^4 * (92/100 - x) +
      102434343970467040097/312500000000000 * (x - 88/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest5 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 42/100) : capP x ≤ 248/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 42/100 - x := sub_nonneg.mpr hy
  have hid : (248/100*x^2 + 7/1000) - (capP x) =
      393431779157/6223392000000 * (42/100 - x)^5 +
      21186177706331/20744640000000 * (x - 0) * (42/100 - x)^4 +
      2028936055148557/1555848000000000 * (x - 0)^2 * (42/100 - x)^3 +
      1794022694579265193/77792400000000000 * (x - 0)^3 * (42/100 - x)^2 +
      5153997949581794417/370440000000000000 * (x - 0)^4 * (42/100 - x) +
      321514787944077174593/1944810000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak5Left {x : ℝ} (hx : 92/100 ≤ x) (hy : x ≤ 96/100) :
    capP x + 21/1000 + 248/100 * capMix x (1) (37/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 92/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 96/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 248/100 * capMix x (1) (37/100)) =
      151419390357185790097/312500000000000 * (96/100 - x)^5 +
      273480653746516308097/125000000000000 * (x - 92/100) * (96/100 - x)^4 +
      510586823952644951097/125000000000000 * (x - 92/100)^2 * (96/100 - x)^3 +
      997903243340220156597/250000000000000 * (x - 92/100)^3 * (96/100 - x)^2 +
      2058507440309046612097/1000000000000000 * (x - 92/100)^4 * (96/100 - x) +
      4482948455465960255097/10000000000000000 * (x - 92/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak5Right {x : ℝ} (hx : 92/100 ≤ x) (hy : x ≤ 96/100) :
    capP x + 21/1000 + 248/100 * capMix x (134/100) (37/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 92/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 96/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 248/100 * capMix x (134/100) (37/100)) =
      113078081763435790097/312500000000000 * (96/100 - x)^5 +
      227265224059016308097/125000000000000 * (x - 92/100) * (96/100 - x)^4 +
      479090339577644951097/125000000000000 * (x - 92/100)^2 * (96/100 - x)^3 +
      1056779024590220156597/250000000000000 * (x - 92/100)^3 * (96/100 - x)^2 +
      2419996502809046612097/1000000000000000 * (x - 92/100)^4 * (96/100 - x) +
      5693401580465960255097/10000000000000000 * (x - 92/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capRest6 {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 38/100) : capP x ≤ 239/100*x^2 + 7/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 0 := sub_nonneg.mpr hx
  have hv : 0 ≤ 38/100 - x := sub_nonneg.mpr hy
  have hid : (239/100*x^2 + 7/1000) - (capP x) =
      8262067362297/79235168000000 * (38/100 - x)^5 +
      1246955307176567/792351680000000 * (x - 0) * (38/100 - x)^4 +
      14076793312017737/19808792000000000 * (x - 0)^2 * (38/100 - x)^3 +
      23610756763149096807/990439600000000000 * (x - 0)^3 * (38/100 - x)^2 +
      1572476661703226274777/99043960000000000000 * (x - 0)^4 * (38/100 - x) +
      6112545438552777162647/24760990000000000000000 * (x - 0)^5 := by
    unfold capP musinMaj2
    ring
  rw [hid]
  positivity

theorem capPeak6Left {x : ℝ} (hx : 96/100 ≤ x) (hy : x ≤ 100/100) :
    capP x + 21/1000 + 239/100 * capMix x (1) (39/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 96/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 100/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 239/100 * capMix x (1) (39/100)) =
      5280760955465960255097/10000000000000000 * (100/100 - x)^5 +
      2745425390156913643/1000000000000 * (x - 96/100) * (100/100 - x)^4 +
      4751690318201879/800000000 * (x - 96/100)^2 * (100/100 - x)^3 +
      4255421087907/640000 * (x - 96/100)^3 * (100/100 - x)^2 +
      978281657/256 * (x - 96/100)^4 * (100/100 - x) +
      28626875/32 * (x - 96/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

theorem capPeak6Right {x : ℝ} (hx : 96/100 ≤ x) (hy : x ≤ 100/100) :
    capP x + 21/1000 + 239/100 * capMix x (134/100) (39/100) ≤ 2889/1000 := by
  apply sub_nonneg.mp
  have hu : 0 ≤ x - 96/100 := sub_nonneg.mpr hx
  have hv : 0 ≤ 100/100 - x := sub_nonneg.mpr hy
  have hid : (2889/1000) - (capP x + 21/1000 + 239/100 * capMix x (134/100) (39/100)) =
      5352180877340960255097/10000000000000000 * (100/100 - x)^5 +
      3028724413594413643/1000000000000 * (x - 96/100) * (100/100 - x)^4 +
      5601111255701879/800000000 * (x - 96/100)^2 * (100/100 - x)^3 +
      5251871837907/640000 * (x - 96/100)^3 * (100/100 - x)^2 +
      1240954607/256 * (x - 96/100)^4 * (100/100 - x) +
      147113075/128 * (x - 96/100)^5 := by
    unfold capP musinMaj2 capMix
    ring
  rw [hid]
  positivity

end Kissing3D
