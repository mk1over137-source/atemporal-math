-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
import PieceB3_000
import PieceB3_001
import PieceB3_002
import PieceB3_003
import PieceB3_004
import PieceB3_005
import PieceB3_006
import PieceB3_007
import PieceB3_008
import PieceB3_009
import PieceB3_010
import PieceB3_011
import PieceB3_012
import PieceB3_013
import PieceB3_014
import PieceB3_015
import PieceB3_016
import PieceB3_017
import PieceB3_018
import PieceB3_019
import PieceB3_020
import PieceB3_021
import PieceB3_022
import PieceB3_023
import PieceB3_024
import PieceB3_025
import PieceB3_026
import PieceB3_027
import PieceB3_028
import PieceB3_029
import PieceB3_030
import PieceB3_031
import PieceB3_032
import PieceB3_033
import PieceB3_034
import PieceB3_035
import PieceB3_036
import PieceB3_037
import PieceB3_038
import PieceB3_039
import PieceB3_040
import PieceB3_041
import PieceB3_042
import PieceB3_043
import PieceB3_044
import PieceB3_045
import PieceB3_046
import PieceB3_047
import PieceB3_048
import PieceB3_049
import PieceB3_050
import PieceB3_051
import PieceB3_052
import PieceB3_053
import PieceB3_054
import PieceB3_055
import PieceB3_056
import PieceB3_057
import PieceB3_058
import PieceB3_059
import PieceB3_060
import PieceB3_061
import PieceB3_062
import PieceB3_063
import PieceB3_064
import PieceB3_065
import PieceB3_066
import PieceB3_067
import PieceB3_068
import PieceB3_069
import PieceB3_070
import PieceB3_071
import PieceB3_072
import PieceB3_073
import PieceB3_074
import PieceB3_075
import PieceB3_076
import PieceB3_077
import PieceB3_078
import PieceB3_079
import PieceB3_080
import PieceB3_081
import PieceB3_082
import PieceB3_083
import PieceB3_084
import PieceB3_085
import PieceB3_086
import PieceB3_087
import PieceB3_088

namespace RingsCheck.GroupB3

theorem join0 : safe 12 sphereTable cfg 0x4c1d1d8a4d02 :=
  safe_split validData 5 (by decide) p6_424 p7_252

theorem join1 : safe 12 sphereTable cfg 0x1d1d8a4d02 :=
  safe_split validData 5 (by decide) p5_14 join0

theorem join2 : safe 12 sphereTable cfg 0x11d8a4d02 :=
  safe_split validData 4 (by decide) p4_0 join1

theorem join3 : safe 12 sphereTable cfg 0x4d1d4d1d8a4d02 :=
  safe_split validData 7 (by decide) p10_94 p11_314

theorem join4 : safe 12 sphereTable cfg 0x4d8a1d4d1d8a4d02 :=
  safe_split validData 8 (by decide) p13_304 p14_306

theorem join5 : safe 12 sphereTable cfg 0x4c8a1d4d1d8a4d02 :=
  safe_split validData 7 (by decide) join4 p15_20

theorem join6 : safe 12 sphereTable cfg 0x8a1d4d1d8a4d02 :=
  safe_split validData 7 (by decide) p12_144 join5

theorem join7 : safe 12 sphereTable cfg 0x4c1d4d1d8a4d02 :=
  safe_split validData 6 (by decide) join3 join6

theorem join8 : safe 12 sphereTable cfg 0x1d4d1d8a4d02 :=
  safe_split validData 6 (by decide) p9_30 join7

theorem join9 : safe 12 sphereTable cfg 0x14d1d8a4d02 :=
  safe_split validData 5 (by decide) p8_0 join8

theorem join10 : safe 12 sphereTable cfg 0x4d4d1d8a4d02 :=
  safe_split validData 6 (by decide) p16_250 p17_328

theorem join11 : safe 12 sphereTable cfg 0x4d1d8a4d1d8a4d02 :=
  safe_split validData 8 (by decide) p20_186 p21_220

theorem join12 : safe 12 sphereTable cfg 0x4c1d8a4d1d8a4d02 :=
  safe_split validData 7 (by decide) join11 p22_48

theorem join13 : safe 12 sphereTable cfg 0x1d8a4d1d8a4d02 :=
  safe_split validData 7 (by decide) p19_28 join12

theorem join14 : safe 12 sphereTable cfg 0x18a4d1d8a4d02 :=
  safe_split validData 6 (by decide) p18_0 join13

theorem join15 : safe 12 sphereTable cfg 0x4d8a4d1d8a4d02 :=
  safe_split validData 7 (by decide) p23_200 p24_182

theorem join16 : safe 12 sphereTable cfg 0x4c8a4d1d8a4d02 :=
  safe_split validData 6 (by decide) join15 p25_24

theorem join17 : safe 12 sphereTable cfg 0x8a4d1d8a4d02 :=
  safe_split validData 6 (by decide) join14 join16

theorem join18 : safe 12 sphereTable cfg 0x4c4d1d8a4d02 :=
  safe_split validData 5 (by decide) join10 join17

theorem join19 : safe 12 sphereTable cfg 0x4d1d8a4d02 :=
  safe_split validData 5 (by decide) join9 join18

theorem join20 : safe 12 sphereTable cfg 0x4d1d8a1d8a4d02 :=
  safe_split validData 7 (by decide) p28_110 p29_354

theorem join21 : safe 12 sphereTable cfg 0x4c1d8a1d8a4d02 :=
  safe_split validData 6 (by decide) join20 p30_120

theorem join22 : safe 12 sphereTable cfg 0x1d8a1d8a4d02 :=
  safe_split validData 6 (by decide) p27_32 join21

theorem join23 : safe 12 sphereTable cfg 0x18a1d8a4d02 :=
  safe_split validData 5 (by decide) p26_0 join22

theorem join24 : safe 12 sphereTable cfg 0x4c1d4d8a1d8a4d02 :=
  safe_split validData 7 (by decide) p33_152 p34_330

theorem join25 : safe 12 sphereTable cfg 0x1d4d8a1d8a4d02 :=
  safe_split validData 7 (by decide) p32_14 join24

theorem join26 : safe 12 sphereTable cfg 0x14d8a1d8a4d02 :=
  safe_split validData 6 (by decide) p31_0 join25

theorem join27 : safe 12 sphereTable cfg 0x4c4d8a1d8a4d02 :=
  safe_split validData 6 (by decide) p35_132 p36_392

theorem join28 : safe 12 sphereTable cfg 0x4d8a1d8a4d02 :=
  safe_split validData 6 (by decide) join26 join27

theorem join29 : safe 12 sphereTable cfg 0x4c8a1d8a4d02 :=
  safe_split validData 5 (by decide) join28 p37_46

theorem join30 : safe 12 sphereTable cfg 0x8a1d8a4d02 :=
  safe_split validData 5 (by decide) join23 join29

theorem join31 : safe 12 sphereTable cfg 0x4c1d8a4d02 :=
  safe_split validData 4 (by decide) join19 join30

theorem join32 : safe 12 sphereTable cfg 0x1d8a4d02 :=
  safe_split validData 4 (by decide) join2 join31

theorem join33 : safe 12 sphereTable cfg 0x18a4d02 :=
  safe_split validData 3 (by decide) p3_0 join32

theorem join34 : safe 12 sphereTable cfg 0x8a4d1d4d8a4d02 :=
  safe_split validData 7 (by decide) p42_178 p43_264

theorem join35 : safe 12 sphereTable cfg 0x4c4d1d4d8a4d02 :=
  safe_split validData 6 (by decide) p41_256 join34

theorem join36 : safe 12 sphereTable cfg 0x4d1d4d8a4d02 :=
  safe_split validData 6 (by decide) p40_204 join35

theorem join37 : safe 12 sphereTable cfg 0x4c1d8a4d8a1d4d8a4d02 :=
  safe_split validData 9 (by decide) p49_208 p50_168

theorem join38 : safe 12 sphereTable cfg 0x1d8a4d8a1d4d8a4d02 :=
  safe_split validData 9 (by decide) p48_6 join37

theorem join39 : safe 12 sphereTable cfg 0x18a4d8a1d4d8a4d02 :=
  safe_split validData 8 (by decide) p47_0 join38

theorem join40 : safe 12 sphereTable cfg 0x8a4d8a1d4d8a4d02 :=
  safe_split validData 8 (by decide) join39 p51_132

theorem join41 : safe 12 sphereTable cfg 0x4c4d8a1d4d8a4d02 :=
  safe_split validData 7 (by decide) p46_106 join40

theorem join42 : safe 12 sphereTable cfg 0x4d8a1d4d8a4d02 :=
  safe_split validData 7 (by decide) p45_228 join41

theorem join43 : safe 12 sphereTable cfg 0x4c8a1d4d8a4d02 :=
  safe_split validData 6 (by decide) join42 p52_88

theorem join44 : safe 12 sphereTable cfg 0x8a1d4d8a4d02 :=
  safe_split validData 6 (by decide) p44_258 join43

theorem join45 : safe 12 sphereTable cfg 0x4c1d4d8a4d02 :=
  safe_split validData 5 (by decide) join36 join44

theorem join46 : safe 12 sphereTable cfg 0x1d4d8a4d02 :=
  safe_split validData 5 (by decide) p39_100 join45

theorem join47 : safe 12 sphereTable cfg 0x14d8a4d02 :=
  safe_split validData 4 (by decide) p38_0 join46

theorem join48 : safe 12 sphereTable cfg 0x4c1d4d4d8a4d02 :=
  safe_split validData 6 (by decide) p55_220 p56_380

theorem join49 : safe 12 sphereTable cfg 0x1d4d4d8a4d02 :=
  safe_split validData 6 (by decide) p54_38 join48

theorem join50 : safe 12 sphereTable cfg 0x14d4d8a4d02 :=
  safe_split validData 5 (by decide) p53_0 join49

theorem join51 : safe 12 sphereTable cfg 0x4d4d8a4d02 :=
  safe_split validData 5 (by decide) join50 p57_270

theorem join52 : safe 12 sphereTable cfg 0x4c1d8a4d1d8a4d8a4d02 :=
  safe_split validData 9 (by decide) p64_186 p65_172

theorem join53 : safe 12 sphereTable cfg 0x1d8a4d1d8a4d8a4d02 :=
  safe_split validData 9 (by decide) p63_16 join52

theorem join54 : safe 12 sphereTable cfg 0x18a4d1d8a4d8a4d02 :=
  safe_split validData 8 (by decide) p62_0 join53

theorem join55 : safe 12 sphereTable cfg 0x8a4d1d8a4d8a4d02 :=
  safe_split validData 8 (by decide) join54 p66_148

theorem join56 : safe 12 sphereTable cfg 0x4c4d1d8a4d8a4d02 :=
  safe_split validData 7 (by decide) p61_122 join55

theorem join57 : safe 12 sphereTable cfg 0x4d1d8a4d8a4d02 :=
  safe_split validData 7 (by decide) p60_304 join56

theorem join58 : safe 12 sphereTable cfg 0x4c1d8a4d8a4d02 :=
  safe_split validData 6 (by decide) join57 p67_276

theorem join59 : safe 12 sphereTable cfg 0x1d8a4d8a4d02 :=
  safe_split validData 6 (by decide) p59_196 join58

theorem join60 : safe 12 sphereTable cfg 0x18a4d8a4d02 :=
  safe_split validData 5 (by decide) p58_0 join59

theorem join61 : safe 12 sphereTable cfg 0x4d8a4d8a4d02 :=
  safe_split validData 6 (by decide) p68_274 p69_200

theorem join62 : safe 12 sphereTable cfg 0x4c8a4d8a4d02 :=
  safe_split validData 5 (by decide) join61 p70_28

theorem join63 : safe 12 sphereTable cfg 0x8a4d8a4d02 :=
  safe_split validData 5 (by decide) join60 join62

theorem join64 : safe 12 sphereTable cfg 0x4c4d8a4d02 :=
  safe_split validData 4 (by decide) join51 join63

theorem join65 : safe 12 sphereTable cfg 0x4d8a4d02 :=
  safe_split validData 4 (by decide) join47 join64

theorem join66 : safe 12 sphereTable cfg 0x8a8a4d02 :=
  safe_split validData 4 (by decide) p71_264 p72_136

theorem join67 : safe 12 sphereTable cfg 0x4c8a4d02 :=
  safe_split validData 3 (by decide) join65 join66

theorem join68 : safe 12 sphereTable cfg 0x8a4d02 :=
  safe_split validData 3 (by decide) join33 join67

theorem join69 : safe 12 sphereTable cfg 0x4c4d02 :=
  safe_split validData 2 (by decide) p2_0 join68

theorem join70 : safe 12 sphereTable cfg 0x4d02 :=
  safe_split validData 2 (by decide) p1_0 join69

theorem join71 : safe 12 sphereTable cfg 0x4c1d1d8a02 :=
  safe_split validData 4 (by decide) p76_214 p77_178

theorem join72 : safe 12 sphereTable cfg 0x1d1d8a02 :=
  safe_split validData 4 (by decide) p75_16 join71

theorem join73 : safe 12 sphereTable cfg 0x11d8a02 :=
  safe_split validData 3 (by decide) p74_0 join72

theorem join74 : safe 12 sphereTable cfg 0x1d4d1d8a02 :=
  safe_split validData 5 (by decide) p79_18 p80_356

theorem join75 : safe 12 sphereTable cfg 0x14d1d8a02 :=
  safe_split validData 4 (by decide) p78_0 join74

theorem join76 : safe 12 sphereTable cfg 0x4c4d1d8a02 :=
  safe_split validData 4 (by decide) p81_84 p82_228

theorem join77 : safe 12 sphereTable cfg 0x4d1d8a02 :=
  safe_split validData 4 (by decide) join75 join76

theorem join78 : safe 12 sphereTable cfg 0x4c1d8a02 :=
  safe_split validData 3 (by decide) join77 p83_304

theorem join79 : safe 12 sphereTable cfg 0x1d8a02 :=
  safe_split validData 3 (by decide) join73 join78

theorem join80 : safe 12 sphereTable cfg 0x18a02 :=
  safe_split validData 2 (by decide) p73_0 join79

theorem join81 : safe 12 sphereTable cfg 0x4d8a02 :=
  safe_split validData 3 (by decide) p84_268 p85_244

theorem join82 : safe 12 sphereTable cfg 0x4c8a02 :=
  safe_split validData 2 (by decide) join81 p86_26

theorem join83 : safe 12 sphereTable cfg 0x8a02 :=
  safe_split validData 2 (by decide) join80 join82

theorem join84 : safe 12 sphereTable cfg 0x4c02 :=
  safe_split validData 1 (by decide) join70 join83

theorem join85 : safe 12 sphereTable cfg 0x2 :=
  safe_split validData 1 (by decide) p0_0 join84

theorem join86 : safe 12 sphereTable cfg 0x1 :=
  safe_split validData 0 (by decide) join85 p87_0

theorem join87 : safe 12 sphereTable cfg 0x0 :=
  safe_split validData 0 (by decide) join86 p88_0

theorem excludes : ∀ x b : Fin 12 → ℕ, candidate cfg x b → False :=
  safe_all validData (by decide +kernel) join87


end RingsCheck.GroupB3
