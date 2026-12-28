-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
import PieceB2_000
import PieceB2_001
import PieceB2_002
import PieceB2_003
import PieceB2_004
import PieceB2_005
import PieceB2_006
import PieceB2_007
import PieceB2_008
import PieceB2_009
import PieceB2_010
import PieceB2_011
import PieceB2_012
import PieceB2_013
import PieceB2_014
import PieceB2_015
import PieceB2_016
import PieceB2_017
import PieceB2_018
import PieceB2_019
import PieceB2_020
import PieceB2_021
import PieceB2_022
import PieceB2_023
import PieceB2_024
import PieceB2_025
import PieceB2_026
import PieceB2_027
import PieceB2_028
import PieceB2_029
import PieceB2_030
import PieceB2_031
import PieceB2_032
import PieceB2_033
import PieceB2_034
import PieceB2_035
import PieceB2_036
import PieceB2_037
import PieceB2_038
import PieceB2_039
import PieceB2_040
import PieceB2_041
import PieceB2_042
import PieceB2_043
import PieceB2_044
import PieceB2_045
import PieceB2_046
import PieceB2_047
import PieceB2_048
import PieceB2_049
import PieceB2_050
import PieceB2_051
import PieceB2_052
import PieceB2_053
import PieceB2_054
import PieceB2_055
import PieceB2_056
import PieceB2_057
import PieceB2_058
import PieceB2_059
import PieceB2_060
import PieceB2_061
import PieceB2_062
import PieceB2_063
import PieceB2_064
import PieceB2_065
import PieceB2_066
import PieceB2_067
import PieceB2_068
import PieceB2_069

namespace RingsCheck.GroupB2

theorem join0 : safe 12 sphereTable cfg 0x4d1d8a8a1d02 :=
  safe_split validData 6 (by decide) p7_196 p8_212

theorem join1 : safe 12 sphereTable cfg 0x4c1d8a8a1d02 :=
  safe_split validData 5 (by decide) join0 p9_66

theorem join2 : safe 12 sphereTable cfg 0x1d8a8a1d02 :=
  safe_split validData 5 (by decide) p6_82 join1

theorem join3 : safe 12 sphereTable cfg 0x18a8a1d02 :=
  safe_split validData 4 (by decide) p5_0 join2

theorem join4 : safe 12 sphereTable cfg 0x4c8a8a1d02 :=
  safe_split validData 4 (by decide) p10_264 p11_24

theorem join5 : safe 12 sphereTable cfg 0x8a8a1d02 :=
  safe_split validData 4 (by decide) join3 join4

theorem join6 : safe 12 sphereTable cfg 0x4c8a1d02 :=
  safe_split validData 3 (by decide) p4_0 join5

theorem join7 : safe 12 sphereTable cfg 0x8a1d02 :=
  safe_split validData 3 (by decide) p3_0 join6

theorem join8 : safe 12 sphereTable cfg 0x4c1d02 :=
  safe_split validData 2 (by decide) p2_0 join7

theorem join9 : safe 12 sphereTable cfg 0x1d02 :=
  safe_split validData 2 (by decide) p1_0 join8

theorem join10 : safe 12 sphereTable cfg 0x102 :=
  safe_split validData 1 (by decide) p0_0 join9

theorem join11 : safe 12 sphereTable cfg 0x4c1d4d1d4d02 :=
  safe_split validData 5 (by decide) p16_114 p17_196

theorem join12 : safe 12 sphereTable cfg 0x1d4d1d4d02 :=
  safe_split validData 5 (by decide) p15_18 join11

theorem join13 : safe 12 sphereTable cfg 0x14d1d4d02 :=
  safe_split validData 4 (by decide) p14_0 join12

theorem join14 : safe 12 sphereTable cfg 0x8a4d1d4d02 :=
  safe_split validData 5 (by decide) p19_156 p20_206

theorem join15 : safe 12 sphereTable cfg 0x4c4d1d4d02 :=
  safe_split validData 4 (by decide) p18_228 join14

theorem join16 : safe 12 sphereTable cfg 0x4d1d4d02 :=
  safe_split validData 4 (by decide) join13 join15

theorem join17 : safe 12 sphereTable cfg 0x4c4d1d8a1d4d02 :=
  safe_split validData 6 (by decide) p24_238 p25_356

theorem join18 : safe 12 sphereTable cfg 0x4d1d8a1d4d02 :=
  safe_split validData 6 (by decide) p23_44 join17

theorem join19 : safe 12 sphereTable cfg 0x4c1d8a1d4d02 :=
  safe_split validData 5 (by decide) join18 p26_330

theorem join20 : safe 12 sphereTable cfg 0x1d8a1d4d02 :=
  safe_split validData 5 (by decide) p22_18 join19

theorem join21 : safe 12 sphereTable cfg 0x18a1d4d02 :=
  safe_split validData 4 (by decide) p21_0 join20

theorem join22 : safe 12 sphereTable cfg 0x4d8a1d4d8a1d4d02 :=
  safe_split validData 8 (by decide) p31_222 p32_270

theorem join23 : safe 12 sphereTable cfg 0x4c8a1d4d8a1d4d02 :=
  safe_split validData 7 (by decide) join22 p33_16

theorem join24 : safe 12 sphereTable cfg 0x8a1d4d8a1d4d02 :=
  safe_split validData 7 (by decide) p30_82 join23

theorem join25 : safe 12 sphereTable cfg 0x4c1d4d8a1d4d02 :=
  safe_split validData 6 (by decide) p29_286 join24

theorem join26 : safe 12 sphereTable cfg 0x1d4d8a1d4d02 :=
  safe_split validData 6 (by decide) p28_34 join25

theorem join27 : safe 12 sphereTable cfg 0x14d8a1d4d02 :=
  safe_split validData 5 (by decide) p27_0 join26

theorem join28 : safe 12 sphereTable cfg 0x4d1d8a4d8a1d4d02 :=
  safe_split validData 8 (by decide) p37_170 p38_224

theorem join29 : safe 12 sphereTable cfg 0x4c1d8a4d8a1d4d02 :=
  safe_split validData 7 (by decide) join28 p39_50

theorem join30 : safe 12 sphereTable cfg 0x1d8a4d8a1d4d02 :=
  safe_split validData 7 (by decide) p36_28 join29

theorem join31 : safe 12 sphereTable cfg 0x18a4d8a1d4d02 :=
  safe_split validData 6 (by decide) p35_0 join30

theorem join32 : safe 12 sphereTable cfg 0x8a4d8a1d4d02 :=
  safe_split validData 6 (by decide) join31 p40_218

theorem join33 : safe 12 sphereTable cfg 0x4c4d8a1d4d02 :=
  safe_split validData 5 (by decide) p34_124 join32

theorem join34 : safe 12 sphereTable cfg 0x4d8a1d4d02 :=
  safe_split validData 5 (by decide) join27 join33

theorem join35 : safe 12 sphereTable cfg 0x8a8a1d4d02 :=
  safe_split validData 5 (by decide) p41_220 p42_110

theorem join36 : safe 12 sphereTable cfg 0x4c8a1d4d02 :=
  safe_split validData 4 (by decide) join34 join35

theorem join37 : safe 12 sphereTable cfg 0x8a1d4d02 :=
  safe_split validData 4 (by decide) join21 join36

theorem join38 : safe 12 sphereTable cfg 0x4c1d4d02 :=
  safe_split validData 3 (by decide) join16 join37

theorem join39 : safe 12 sphereTable cfg 0x1d4d02 :=
  safe_split validData 3 (by decide) p13_232 join38

theorem join40 : safe 12 sphereTable cfg 0x14d02 :=
  safe_split validData 2 (by decide) p12_0 join39

theorem join41 : safe 12 sphereTable cfg 0x4d1d4d4d02 :=
  safe_split validData 5 (by decide) p45_108 p46_270

theorem join42 : safe 12 sphereTable cfg 0x4d8a1d4d4d02 :=
  safe_split validData 6 (by decide) p48_228 p49_328

theorem join43 : safe 12 sphereTable cfg 0x4c8a1d4d4d02 :=
  safe_split validData 5 (by decide) join42 p50_58

theorem join44 : safe 12 sphereTable cfg 0x8a1d4d4d02 :=
  safe_split validData 5 (by decide) p47_134 join43

theorem join45 : safe 12 sphereTable cfg 0x4c1d4d4d02 :=
  safe_split validData 4 (by decide) join41 join44

theorem join46 : safe 12 sphereTable cfg 0x1d4d4d02 :=
  safe_split validData 4 (by decide) p44_68 join45

theorem join47 : safe 12 sphereTable cfg 0x14d4d02 :=
  safe_split validData 3 (by decide) p43_0 join46

theorem join48 : safe 12 sphereTable cfg 0x4d4d4d02 :=
  safe_split validData 4 (by decide) p51_190 p52_142

theorem join49 : safe 12 sphereTable cfg 0x4c4d1d8a4d4d02 :=
  safe_split validData 6 (by decide) p56_278 p57_288

theorem join50 : safe 12 sphereTable cfg 0x4d1d8a4d4d02 :=
  safe_split validData 6 (by decide) p55_192 join49

theorem join51 : safe 12 sphereTable cfg 0x4c1d8a4d4d02 :=
  safe_split validData 5 (by decide) join50 p58_294

theorem join52 : safe 12 sphereTable cfg 0x1d8a4d4d02 :=
  safe_split validData 5 (by decide) p54_48 join51

theorem join53 : safe 12 sphereTable cfg 0x18a4d4d02 :=
  safe_split validData 4 (by decide) p53_0 join52

theorem join54 : safe 12 sphereTable cfg 0x8a1d4d8a4d4d02 :=
  safe_split validData 7 (by decide) p62_108 p63_282

theorem join55 : safe 12 sphereTable cfg 0x4c1d4d8a4d4d02 :=
  safe_split validData 6 (by decide) p61_262 join54

theorem join56 : safe 12 sphereTable cfg 0x1d4d8a4d4d02 :=
  safe_split validData 6 (by decide) p60_56 join55

theorem join57 : safe 12 sphereTable cfg 0x14d8a4d4d02 :=
  safe_split validData 5 (by decide) p59_0 join56

theorem join58 : safe 12 sphereTable cfg 0x4d8a4d4d02 :=
  safe_split validData 5 (by decide) join57 p64_226

theorem join59 : safe 12 sphereTable cfg 0x4c8a4d4d02 :=
  safe_split validData 4 (by decide) join58 p65_84

theorem join60 : safe 12 sphereTable cfg 0x8a4d4d02 :=
  safe_split validData 4 (by decide) join53 join59

theorem join61 : safe 12 sphereTable cfg 0x4c4d4d02 :=
  safe_split validData 3 (by decide) join48 join60

theorem join62 : safe 12 sphereTable cfg 0x4d4d02 :=
  safe_split validData 3 (by decide) join47 join61

theorem join63 : safe 12 sphereTable cfg 0x4c4d02 :=
  safe_split validData 2 (by decide) join62 p66_0

theorem join64 : safe 12 sphereTable cfg 0x4d02 :=
  safe_split validData 2 (by decide) join40 join63

theorem join65 : safe 12 sphereTable cfg 0x4c02 :=
  safe_split validData 1 (by decide) join64 p67_0

theorem join66 : safe 12 sphereTable cfg 0x2 :=
  safe_split validData 1 (by decide) join10 join65

theorem join67 : safe 12 sphereTable cfg 0x1 :=
  safe_split validData 0 (by decide) join66 p68_0

theorem join68 : safe 12 sphereTable cfg 0x0 :=
  safe_split validData 0 (by decide) join67 p69_0

theorem excludes : ∀ x b : Fin 12 → ℕ, candidate cfg x b → False :=
  safe_all validData (by decide +kernel) join68


end RingsCheck.GroupB2
