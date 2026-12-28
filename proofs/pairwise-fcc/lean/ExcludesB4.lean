-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
import PieceB4_000
import PieceB4_001
import PieceB4_002
import PieceB4_003
import PieceB4_004
import PieceB4_005
import PieceB4_006
import PieceB4_007
import PieceB4_008
import PieceB4_009
import PieceB4_010
import PieceB4_011
import PieceB4_012
import PieceB4_013
import PieceB4_014
import PieceB4_015
import PieceB4_016
import PieceB4_017
import PieceB4_018
import PieceB4_019
import PieceB4_020
import PieceB4_021
import PieceB4_022
import PieceB4_023
import PieceB4_024
import PieceB4_025
import PieceB4_026
import PieceB4_027
import PieceB4_028
import PieceB4_029
import PieceB4_030
import PieceB4_031
import PieceB4_032
import PieceB4_033
import PieceB4_034
import PieceB4_035
import PieceB4_036
import PieceB4_037
import PieceB4_038
import PieceB4_039
import PieceB4_040
import PieceB4_041
import PieceB4_042
import PieceB4_043
import PieceB4_044
import PieceB4_045
import PieceB4_046
import PieceB4_047
import PieceB4_048
import PieceB4_049
import PieceB4_050
import PieceB4_051
import PieceB4_052
import PieceB4_053
import PieceB4_054
import PieceB4_055
import PieceB4_056
import PieceB4_057
import PieceB4_058
import PieceB4_059
import PieceB4_060
import PieceB4_061
import PieceB4_062
import PieceB4_063
import PieceB4_064
import PieceB4_065
import PieceB4_066
import PieceB4_067
import PieceB4_068
import PieceB4_069
import PieceB4_070
import PieceB4_071
import PieceB4_072
import PieceB4_073
import PieceB4_074
import PieceB4_075
import PieceB4_076
import PieceB4_077
import PieceB4_078
import PieceB4_079
import PieceB4_080
import PieceB4_081
import PieceB4_082
import PieceB4_083
import PieceB4_084
import PieceB4_085
import PieceB4_086
import PieceB4_087
import PieceB4_088
import PieceB4_089
import PieceB4_090
import PieceB4_091
import PieceB4_092
import PieceB4_093
import PieceB4_094
import PieceB4_095
import PieceB4_096
import PieceB4_097
import PieceB4_098
import PieceB4_099

namespace RingsCheck.GroupB4

theorem join0 : safe 12 sphereTable cfg 0x4d4d1d1d :=
  safe_split validData 4 (by decide) p4_170 p5_270

theorem join1 : safe 12 sphereTable cfg 0x1d8a4d1d1d :=
  safe_split validData 5 (by decide) p7_30 p8_346

theorem join2 : safe 12 sphereTable cfg 0x18a4d1d1d :=
  safe_split validData 4 (by decide) p6_0 join1

theorem join3 : safe 12 sphereTable cfg 0x4c1d4d8a4d1d1d :=
  safe_split validData 6 (by decide) p11_302 p12_166

theorem join4 : safe 12 sphereTable cfg 0x1d4d8a4d1d1d :=
  safe_split validData 6 (by decide) p10_46 join3

theorem join5 : safe 12 sphereTable cfg 0x14d8a4d1d1d :=
  safe_split validData 5 (by decide) p9_0 join4

theorem join6 : safe 12 sphereTable cfg 0x4d8a4d1d1d :=
  safe_split validData 5 (by decide) join5 p13_378

theorem join7 : safe 12 sphereTable cfg 0x4c8a4d1d1d :=
  safe_split validData 4 (by decide) join6 p14_34

theorem join8 : safe 12 sphereTable cfg 0x8a4d1d1d :=
  safe_split validData 4 (by decide) join2 join7

theorem join9 : safe 12 sphereTable cfg 0x4c4d1d1d :=
  safe_split validData 3 (by decide) join0 join8

theorem join10 : safe 12 sphereTable cfg 0x4d1d1d :=
  safe_split validData 3 (by decide) p3_276 join9

theorem join11 : safe 12 sphereTable cfg 0x8a1d1d :=
  safe_split validData 3 (by decide) p15_188 p16_332

theorem join12 : safe 12 sphereTable cfg 0x4c1d1d :=
  safe_split validData 2 (by decide) join10 join11

theorem join13 : safe 12 sphereTable cfg 0x1d1d :=
  safe_split validData 2 (by decide) p2_86 join12

theorem join14 : safe 12 sphereTable cfg 0x11d :=
  safe_split validData 1 (by decide) p1_0 join13

theorem join15 : safe 12 sphereTable cfg 0x4c1d4d1d4d1d :=
  safe_split validData 5 (by decide) p21_264 p22_236

theorem join16 : safe 12 sphereTable cfg 0x1d4d1d4d1d :=
  safe_split validData 5 (by decide) p20_0 join15

theorem join17 : safe 12 sphereTable cfg 0x14d1d4d1d :=
  safe_split validData 4 (by decide) p19_0 join16

theorem join18 : safe 12 sphereTable cfg 0x4d4d1d4d1d :=
  safe_split validData 5 (by decide) p23_246 p24_270

theorem join19 : safe 12 sphereTable cfg 0x4c4d1d8a4d1d4d1d :=
  safe_split validData 7 (by decide) p28_218 p29_188

theorem join20 : safe 12 sphereTable cfg 0x4d1d8a4d1d4d1d :=
  safe_split validData 7 (by decide) p27_102 join19

theorem join21 : safe 12 sphereTable cfg 0x4c1d8a4d1d4d1d :=
  safe_split validData 6 (by decide) join20 p30_82

theorem join22 : safe 12 sphereTable cfg 0x1d8a4d1d4d1d :=
  safe_split validData 6 (by decide) p26_0 join21

theorem join23 : safe 12 sphereTable cfg 0x18a4d1d4d1d :=
  safe_split validData 5 (by decide) p25_0 join22

theorem join24 : safe 12 sphereTable cfg 0x4c1d4d8a4d1d4d1d :=
  safe_split validData 7 (by decide) p33_302 p34_216

theorem join25 : safe 12 sphereTable cfg 0x1d4d8a4d1d4d1d :=
  safe_split validData 7 (by decide) p32_0 join24

theorem join26 : safe 12 sphereTable cfg 0x14d8a4d1d4d1d :=
  safe_split validData 6 (by decide) p31_0 join25

theorem join27 : safe 12 sphereTable cfg 0x4d8a4d1d4d1d :=
  safe_split validData 6 (by decide) join26 p35_226

theorem join28 : safe 12 sphereTable cfg 0x4c8a4d1d4d1d :=
  safe_split validData 5 (by decide) join27 p36_26

theorem join29 : safe 12 sphereTable cfg 0x8a4d1d4d1d :=
  safe_split validData 5 (by decide) join23 join28

theorem join30 : safe 12 sphereTable cfg 0x4c4d1d4d1d :=
  safe_split validData 4 (by decide) join18 join29

theorem join31 : safe 12 sphereTable cfg 0x4d1d4d1d :=
  safe_split validData 4 (by decide) join17 join30

theorem join32 : safe 12 sphereTable cfg 0x4d1d8a1d4d1d :=
  safe_split validData 6 (by decide) p39_68 p40_340

theorem join33 : safe 12 sphereTable cfg 0x4c1d8a1d4d1d :=
  safe_split validData 5 (by decide) join32 p41_206

theorem join34 : safe 12 sphereTable cfg 0x1d8a1d4d1d :=
  safe_split validData 5 (by decide) p38_0 join33

theorem join35 : safe 12 sphereTable cfg 0x18a1d4d1d :=
  safe_split validData 4 (by decide) p37_0 join34

theorem join36 : safe 12 sphereTable cfg 0x4c4d1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) p45_98 p46_240

theorem join37 : safe 12 sphereTable cfg 0x4d1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) p44_0 join36

theorem join38 : safe 12 sphereTable cfg 0x4c1d4d8a1d4d8a1d4d1d :=
  safe_split validData 9 (by decide) p50_68 p51_264

theorem join39 : safe 12 sphereTable cfg 0x1d4d8a1d4d8a1d4d1d :=
  safe_split validData 9 (by decide) p49_0 join38

theorem join40 : safe 12 sphereTable cfg 0x14d8a1d4d8a1d4d1d :=
  safe_split validData 8 (by decide) p48_0 join39

theorem join41 : safe 12 sphereTable cfg 0x8a4d1d8a4e8a1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) p57_284 p58_142

theorem join42 : safe 12 sphereTable cfg 0x8a4d1d8a4d8a1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) join41 p59_4

theorem join43 : safe 12 sphereTable cfg 0x4c4d1d8a4d8a1d4d8a1d4d1d :=
  safe_split validData 11 (by decide) p56_0 join42

theorem join44 : safe 12 sphereTable cfg 0x4d1d8a4d8a1d4d8a1d4d1d :=
  safe_split validData 11 (by decide) p55_0 join43

theorem join45 : safe 12 sphereTable cfg 0x4c1d8a4d8a1d4d8a1d4d1d :=
  safe_split validData 10 (by decide) join44 p60_0

theorem join46 : safe 12 sphereTable cfg 0x1d8a4d8a1d4d8a1d4d1d :=
  safe_split validData 10 (by decide) p54_0 join45

theorem join47 : safe 12 sphereTable cfg 0x18a4d8a1d4d8a1d4d1d :=
  safe_split validData 9 (by decide) p53_0 join46

theorem join48 : safe 12 sphereTable cfg 0x8a4d8a1d4d8a1d4d1d :=
  safe_split validData 9 (by decide) join47 p61_12

theorem join49 : safe 12 sphereTable cfg 0x4c4d8a1d4d8a1d4d1d :=
  safe_split validData 8 (by decide) p52_16 join48

theorem join50 : safe 12 sphereTable cfg 0x4d8a1d4d8a1d4d1d :=
  safe_split validData 8 (by decide) join40 join49

theorem join51 : safe 12 sphereTable cfg 0x4c8a1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) join50 p62_12

theorem join52 : safe 12 sphereTable cfg 0x8a1d4d8a1d4d1d :=
  safe_split validData 7 (by decide) p47_58 join51

theorem join53 : safe 12 sphereTable cfg 0x4c1d4d8a1d4d1d :=
  safe_split validData 6 (by decide) join37 join52

theorem join54 : safe 12 sphereTable cfg 0x1d4d8a1d4d1d :=
  safe_split validData 6 (by decide) p43_0 join53

theorem join55 : safe 12 sphereTable cfg 0x14d8a1d4d1d :=
  safe_split validData 5 (by decide) p42_0 join54

theorem join56 : safe 12 sphereTable cfg 0x4c4d8a1d4d1d :=
  safe_split validData 5 (by decide) p63_156 p64_272

theorem join57 : safe 12 sphereTable cfg 0x4d8a1d4d1d :=
  safe_split validData 5 (by decide) join55 join56

theorem join58 : safe 12 sphereTable cfg 0x4c8a1d4d1d :=
  safe_split validData 4 (by decide) join57 p65_2

theorem join59 : safe 12 sphereTable cfg 0x8a1d4d1d :=
  safe_split validData 4 (by decide) join35 join58

theorem join60 : safe 12 sphereTable cfg 0x4c1d4d1d :=
  safe_split validData 3 (by decide) join31 join59

theorem join61 : safe 12 sphereTable cfg 0x1d4d1d :=
  safe_split validData 3 (by decide) p18_0 join60

theorem join62 : safe 12 sphereTable cfg 0x14d1d :=
  safe_split validData 2 (by decide) p17_0 join61

theorem join63 : safe 12 sphereTable cfg 0x8a1d4d4d1d :=
  safe_split validData 5 (by decide) p69_330 p70_386

theorem join64 : safe 12 sphereTable cfg 0x4c1d4d4d1d :=
  safe_split validData 4 (by decide) p68_404 join63

theorem join65 : safe 12 sphereTable cfg 0x1d4d4d1d :=
  safe_split validData 4 (by decide) p67_0 join64

theorem join66 : safe 12 sphereTable cfg 0x14d4d1d :=
  safe_split validData 3 (by decide) p66_0 join65

theorem join67 : safe 12 sphereTable cfg 0x4c4d1d8a4d4d1d :=
  safe_split validData 6 (by decide) p75_246 p76_376

theorem join68 : safe 12 sphereTable cfg 0x4d1d8a4d4d1d :=
  safe_split validData 6 (by decide) p74_0 join67

theorem join69 : safe 12 sphereTable cfg 0x4c1d8a4d4d1d :=
  safe_split validData 5 (by decide) join68 p77_158

theorem join70 : safe 12 sphereTable cfg 0x1d8a4d4d1d :=
  safe_split validData 5 (by decide) p73_0 join69

theorem join71 : safe 12 sphereTable cfg 0x18a4d4d1d :=
  safe_split validData 4 (by decide) p72_0 join70

theorem join72 : safe 12 sphereTable cfg 0x4c1d4d8a4d4d1d :=
  safe_split validData 6 (by decide) p80_186 p81_296

theorem join73 : safe 12 sphereTable cfg 0x1d4d8a4d4d1d :=
  safe_split validData 6 (by decide) p79_0 join72

theorem join74 : safe 12 sphereTable cfg 0x14d8a4d4d1d :=
  safe_split validData 5 (by decide) p78_0 join73

theorem join75 : safe 12 sphereTable cfg 0x4d8a4d4d1d :=
  safe_split validData 5 (by decide) join74 p82_162

theorem join76 : safe 12 sphereTable cfg 0x4c8a4d4d1d :=
  safe_split validData 4 (by decide) join75 p83_48

theorem join77 : safe 12 sphereTable cfg 0x8a4d4d1d :=
  safe_split validData 4 (by decide) join71 join76

theorem join78 : safe 12 sphereTable cfg 0x4c4d4d1d :=
  safe_split validData 3 (by decide) p71_210 join77

theorem join79 : safe 12 sphereTable cfg 0x4d4d1d :=
  safe_split validData 3 (by decide) join66 join78

theorem join80 : safe 12 sphereTable cfg 0x4c8a4d1d8a4d1d :=
  safe_split validData 6 (by decide) p89_332 p90_18

theorem join81 : safe 12 sphereTable cfg 0x8a4d1d8a4d1d :=
  safe_split validData 6 (by decide) p88_282 join80

theorem join82 : safe 12 sphereTable cfg 0x4c4d1d8a4d1d :=
  safe_split validData 5 (by decide) p87_0 join81

theorem join83 : safe 12 sphereTable cfg 0x4d1d8a4d1d :=
  safe_split validData 5 (by decide) p86_0 join82

theorem join84 : safe 12 sphereTable cfg 0x4c1d8a4d1d :=
  safe_split validData 4 (by decide) join83 p91_320

theorem join85 : safe 12 sphereTable cfg 0x1d8a4d1d :=
  safe_split validData 4 (by decide) p85_0 join84

theorem join86 : safe 12 sphereTable cfg 0x18a4d1d :=
  safe_split validData 3 (by decide) p84_0 join85

theorem join87 : safe 12 sphereTable cfg 0x4c1d4d8a4d1d :=
  safe_split validData 5 (by decide) p94_272 p95_204

theorem join88 : safe 12 sphereTable cfg 0x1d4d8a4d1d :=
  safe_split validData 5 (by decide) p93_0 join87

theorem join89 : safe 12 sphereTable cfg 0x14d8a4d1d :=
  safe_split validData 4 (by decide) p92_0 join88

theorem join90 : safe 12 sphereTable cfg 0x4d8a4d1d :=
  safe_split validData 4 (by decide) join89 p96_160

theorem join91 : safe 12 sphereTable cfg 0x4c8a4d1d :=
  safe_split validData 3 (by decide) join90 p97_6

theorem join92 : safe 12 sphereTable cfg 0x8a4d1d :=
  safe_split validData 3 (by decide) join86 join91

theorem join93 : safe 12 sphereTable cfg 0x4c4d1d :=
  safe_split validData 2 (by decide) join79 join92

theorem join94 : safe 12 sphereTable cfg 0x4d1d :=
  safe_split validData 2 (by decide) join62 join93

theorem join95 : safe 12 sphereTable cfg 0x4c1d :=
  safe_split validData 1 (by decide) join94 p98_8

theorem join96 : safe 12 sphereTable cfg 0x1d :=
  safe_split validData 1 (by decide) join14 join95

theorem join97 : safe 12 sphereTable cfg 0x1 :=
  safe_split validData 0 (by decide) p0_0 join96

theorem join98 : safe 12 sphereTable cfg 0x0 :=
  safe_split validData 0 (by decide) join97 p99_0

theorem excludes : ∀ x b : Fin 12 → ℕ, candidate cfg x b → False :=
  safe_all validData (by decide +kernel) join98


end RingsCheck.GroupB4
