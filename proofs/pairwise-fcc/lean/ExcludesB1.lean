-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
import PieceB1_000
import PieceB1_001
import PieceB1_002
import PieceB1_003
import PieceB1_004
import PieceB1_005
import PieceB1_006
import PieceB1_007
import PieceB1_008
import PieceB1_009
import PieceB1_010
import PieceB1_011
import PieceB1_012
import PieceB1_013
import PieceB1_014
import PieceB1_015
import PieceB1_016
import PieceB1_017
import PieceB1_018
import PieceB1_019
import PieceB1_020
import PieceB1_021
import PieceB1_022
import PieceB1_023
import PieceB1_024
import PieceB1_025
import PieceB1_026
import PieceB1_027
import PieceB1_028
import PieceB1_029
import PieceB1_030
import PieceB1_031
import PieceB1_032
import PieceB1_033
import PieceB1_034
import PieceB1_035
import PieceB1_036
import PieceB1_037
import PieceB1_038
import PieceB1_039
import PieceB1_040
import PieceB1_041
import PieceB1_042
import PieceB1_043
import PieceB1_044
import PieceB1_045
import PieceB1_046
import PieceB1_047
import PieceB1_048
import PieceB1_049
import PieceB1_050
import PieceB1_051
import PieceB1_052
import PieceB1_053
import PieceB1_054
import PieceB1_055
import PieceB1_056
import PieceB1_057
import PieceB1_058
import PieceB1_059
import PieceB1_060
import PieceB1_061
import PieceB1_062
import PieceB1_063
import PieceB1_064

namespace RingsCheck.GroupB1

theorem join0 : safe 12 sphereTable cfg 0x4c4d1d1d02 :=
  safe_split validData 4 (by decide) p4_100 p5_206

theorem join1 : safe 12 sphereTable cfg 0x4d1d1d02 :=
  safe_split validData 4 (by decide) p3_80 join0

theorem join2 : safe 12 sphereTable cfg 0x4d8a1d1d02 :=
  safe_split validData 5 (by decide) p7_130 p8_174

theorem join3 : safe 12 sphereTable cfg 0x4c8a1d1d02 :=
  safe_split validData 4 (by decide) join2 p9_96

theorem join4 : safe 12 sphereTable cfg 0x8a1d1d02 :=
  safe_split validData 4 (by decide) p6_112 join3

theorem join5 : safe 12 sphereTable cfg 0x4c1d1d02 :=
  safe_split validData 3 (by decide) join1 join4

theorem join6 : safe 12 sphereTable cfg 0x1d1d02 :=
  safe_split validData 3 (by decide) p2_74 join5

theorem join7 : safe 12 sphereTable cfg 0x11d02 :=
  safe_split validData 2 (by decide) p1_0 join6

theorem join8 : safe 12 sphereTable cfg 0x4d1d4d1d02 :=
  safe_split validData 5 (by decide) p12_136 p13_262

theorem join9 : safe 12 sphereTable cfg 0x4d8a1d4d1d02 :=
  safe_split validData 6 (by decide) p15_224 p16_248

theorem join10 : safe 12 sphereTable cfg 0x4c8a1d4d1d02 :=
  safe_split validData 5 (by decide) join9 p17_70

theorem join11 : safe 12 sphereTable cfg 0x8a1d4d1d02 :=
  safe_split validData 5 (by decide) p14_142 join10

theorem join12 : safe 12 sphereTable cfg 0x4c1d4d1d02 :=
  safe_split validData 4 (by decide) join8 join11

theorem join13 : safe 12 sphereTable cfg 0x1d4d1d02 :=
  safe_split validData 4 (by decide) p11_88 join12

theorem join14 : safe 12 sphereTable cfg 0x14d1d02 :=
  safe_split validData 3 (by decide) p10_0 join13

theorem join15 : safe 12 sphereTable cfg 0x4c4d4d1d02 :=
  safe_split validData 4 (by decide) p19_60 p20_234

theorem join16 : safe 12 sphereTable cfg 0x4d4d1d02 :=
  safe_split validData 4 (by decide) p18_230 join15

theorem join17 : safe 12 sphereTable cfg 0x4d1d8a4d1d02 :=
  safe_split validData 6 (by decide) p23_186 p24_236

theorem join18 : safe 12 sphereTable cfg 0x4c1d8a4d1d02 :=
  safe_split validData 5 (by decide) join17 p25_150

theorem join19 : safe 12 sphereTable cfg 0x1d8a4d1d02 :=
  safe_split validData 5 (by decide) p22_82 join18

theorem join20 : safe 12 sphereTable cfg 0x18a4d1d02 :=
  safe_split validData 4 (by decide) p21_0 join19

theorem join21 : safe 12 sphereTable cfg 0x4d8a4d1d02 :=
  safe_split validData 5 (by decide) p26_244 p27_232

theorem join22 : safe 12 sphereTable cfg 0x4c8a4d1d02 :=
  safe_split validData 4 (by decide) join21 p28_134

theorem join23 : safe 12 sphereTable cfg 0x8a4d1d02 :=
  safe_split validData 4 (by decide) join20 join22

theorem join24 : safe 12 sphereTable cfg 0x4c4d1d02 :=
  safe_split validData 3 (by decide) join16 join23

theorem join25 : safe 12 sphereTable cfg 0x4d1d02 :=
  safe_split validData 3 (by decide) join14 join24

theorem join26 : safe 12 sphereTable cfg 0x4c8a4d1d8a1d02 :=
  safe_split validData 6 (by decide) p34_362 p35_24

theorem join27 : safe 12 sphereTable cfg 0x8a4d1d8a1d02 :=
  safe_split validData 6 (by decide) p33_136 join26

theorem join28 : safe 12 sphereTable cfg 0x4c4d1d8a1d02 :=
  safe_split validData 5 (by decide) p32_354 join27

theorem join29 : safe 12 sphereTable cfg 0x4d1d8a1d02 :=
  safe_split validData 5 (by decide) p31_198 join28

theorem join30 : safe 12 sphereTable cfg 0x4d8a1d8a1d02 :=
  safe_split validData 6 (by decide) p37_256 p38_282

theorem join31 : safe 12 sphereTable cfg 0x4c8a1d8a1d02 :=
  safe_split validData 5 (by decide) join30 p39_74

theorem join32 : safe 12 sphereTable cfg 0x8a1d8a1d02 :=
  safe_split validData 5 (by decide) p36_168 join31

theorem join33 : safe 12 sphereTable cfg 0x4c1d8a1d02 :=
  safe_split validData 4 (by decide) join29 join32

theorem join34 : safe 12 sphereTable cfg 0x1d8a1d02 :=
  safe_split validData 4 (by decide) p30_110 join33

theorem join35 : safe 12 sphereTable cfg 0x18a1d02 :=
  safe_split validData 3 (by decide) p29_0 join34

theorem join36 : safe 12 sphereTable cfg 0x4c4d1d4d8a1d02 :=
  safe_split validData 6 (by decide) p43_64 p44_274

theorem join37 : safe 12 sphereTable cfg 0x4d1d4d8a1d02 :=
  safe_split validData 6 (by decide) p42_186 join36

theorem join38 : safe 12 sphereTable cfg 0x4c4d8a1d4d8a1d02 :=
  safe_split validData 7 (by decide) p47_98 p48_296

theorem join39 : safe 12 sphereTable cfg 0x4d8a1d4d8a1d02 :=
  safe_split validData 7 (by decide) p46_294 join38

theorem join40 : safe 12 sphereTable cfg 0x4c8a1d4d8a1d02 :=
  safe_split validData 6 (by decide) join39 p49_70

theorem join41 : safe 12 sphereTable cfg 0x8a1d4d8a1d02 :=
  safe_split validData 6 (by decide) p45_178 join40

theorem join42 : safe 12 sphereTable cfg 0x4c1d4d8a1d02 :=
  safe_split validData 5 (by decide) join37 join41

theorem join43 : safe 12 sphereTable cfg 0x1d4d8a1d02 :=
  safe_split validData 5 (by decide) p41_108 join42

theorem join44 : safe 12 sphereTable cfg 0x14d8a1d02 :=
  safe_split validData 4 (by decide) p40_0 join43

theorem join45 : safe 12 sphereTable cfg 0x4d4d8a1d02 :=
  safe_split validData 5 (by decide) p50_224 p51_184

theorem join46 : safe 12 sphereTable cfg 0x4c4d1d8a4d8a1d02 :=
  safe_split validData 7 (by decide) p55_102 p56_266

theorem join47 : safe 12 sphereTable cfg 0x4d1d8a4d8a1d02 :=
  safe_split validData 7 (by decide) p54_302 join46

theorem join48 : safe 12 sphereTable cfg 0x4c1d8a4d8a1d02 :=
  safe_split validData 6 (by decide) join47 p57_174

theorem join49 : safe 12 sphereTable cfg 0x1d8a4d8a1d02 :=
  safe_split validData 6 (by decide) p53_146 join48

theorem join50 : safe 12 sphereTable cfg 0x18a4d8a1d02 :=
  safe_split validData 5 (by decide) p52_0 join49

theorem join51 : safe 12 sphereTable cfg 0x4d8a4d8a1d02 :=
  safe_split validData 6 (by decide) p58_256 p59_198

theorem join52 : safe 12 sphereTable cfg 0x4c8a4d8a1d02 :=
  safe_split validData 5 (by decide) join51 p60_40

theorem join53 : safe 12 sphereTable cfg 0x8a4d8a1d02 :=
  safe_split validData 5 (by decide) join50 join52

theorem join54 : safe 12 sphereTable cfg 0x4c4d8a1d02 :=
  safe_split validData 4 (by decide) join45 join53

theorem join55 : safe 12 sphereTable cfg 0x4d8a1d02 :=
  safe_split validData 4 (by decide) join44 join54

theorem join56 : safe 12 sphereTable cfg 0x4c8a1d02 :=
  safe_split validData 3 (by decide) join55 p61_0

theorem join57 : safe 12 sphereTable cfg 0x8a1d02 :=
  safe_split validData 3 (by decide) join35 join56

theorem join58 : safe 12 sphereTable cfg 0x4c1d02 :=
  safe_split validData 2 (by decide) join25 join57

theorem join59 : safe 12 sphereTable cfg 0x1d02 :=
  safe_split validData 2 (by decide) join7 join58

theorem join60 : safe 12 sphereTable cfg 0x102 :=
  safe_split validData 1 (by decide) p0_0 join59

theorem join61 : safe 12 sphereTable cfg 0x2 :=
  safe_split validData 1 (by decide) join60 p62_0

theorem join62 : safe 12 sphereTable cfg 0x1 :=
  safe_split validData 0 (by decide) join61 p63_0

theorem join63 : safe 12 sphereTable cfg 0x0 :=
  safe_split validData 0 (by decide) join62 p64_0

theorem excludes : ∀ x b : Fin 12 → ℕ, candidate cfg x b → False :=
  safe_all validData (by decide +kernel) join63


end RingsCheck.GroupB1
