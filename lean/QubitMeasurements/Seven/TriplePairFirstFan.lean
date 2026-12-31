import QubitMeasurements.Seven.TriplePairCuts

/-! Closed subdivision for the 538 mask. The two children of a midpoint split retain opposite original generators. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

def base538 : Fan := ![n0,n1,n2,n3,n4,n5,n6,n7,n8,n9]

def fan538_1 : Fan := Function.update base538 9 n11

def fan538_2 : Fan := Function.update fan538_1 8 n12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece0 : Covered fan538_2 :=
  by_cut verified30 (by decide +kernel)

def fan538_3 : Fan := Function.update fan538_1 1 n12

def fan538_4 : Fan := Function.update fan538_3 5 n13

def fan538_5 : Fan := Function.update fan538_4 9 n14

def fan538_6 : Fan := Function.update fan538_5 5 n15

def fan538_7 : Fan := Function.update fan538_6 5 n16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece1 : Covered fan538_7 :=
  by_cut verified13 (by decide +kernel)

def fan538_8 : Fan := Function.update fan538_6 2 n16

def fan538_9 : Fan := Function.update fan538_8 5 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece2 : Covered fan538_9 :=
  by_cut verified13 (by decide +kernel)

def fan538_10 : Fan := Function.update fan538_8 2 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece3 : Covered fan538_10 :=
  by_cut verified9 (by decide +kernel)

theorem covers_fan538_8 : Covered fan538_8 :=
  Covered.split 5 2 paid17 (by decide) (by decide +kernel) piece2 piece3

theorem covers_fan538_6 : Covered fan538_6 :=
  Covered.split 5 2 paid16 (by decide) (by decide +kernel) piece1 covers_fan538_8

def fan538_11 : Fan := Function.update fan538_5 1 n15

def fan538_12 : Fan := Function.update fan538_11 2 n16

def fan538_13 : Fan := Function.update fan538_12 2 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece4 : Covered fan538_13 :=
  by_cut verified9 (by decide +kernel)

def fan538_14 : Fan := Function.update fan538_12 1 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece5 : Covered fan538_14 :=
  by_cut verified1 (by decide +kernel)

theorem covers_fan538_12 : Covered fan538_12 :=
  Covered.split 2 1 paid17 (by decide) (by decide +kernel) piece4 piece5

def fan538_15 : Fan := Function.update fan538_11 1 n16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece6 : Covered fan538_15 :=
  by_cut verified1 (by decide +kernel)

theorem covers_fan538_11 : Covered fan538_11 :=
  Covered.split 2 1 paid16 (by decide) (by decide +kernel) covers_fan538_12 piece6

theorem covers_fan538_5 : Covered fan538_5 :=
  Covered.split 5 1 paid15 (by decide) (by decide +kernel) covers_fan538_6 covers_fan538_11

def fan538_16 : Fan := Function.update fan538_4 8 n14

def fan538_17 : Fan := Function.update fan538_16 4 n18

def fan538_18 : Fan := Function.update fan538_17 5 n19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece7 : Covered fan538_18 :=
  by_cut verified13 (by decide +kernel)

def fan538_19 : Fan := Function.update fan538_17 4 n19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece8 : Covered fan538_19 :=
  by_cut verified29 (by decide +kernel)

theorem covers_fan538_17 : Covered fan538_17 :=
  Covered.split 5 4 paid19 (by decide) (by decide +kernel) piece7 piece8

def fan538_20 : Fan := Function.update fan538_16 1 n18

def fan538_21 : Fan := Function.update fan538_20 6 n20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece9 : Covered fan538_21 :=
  by_cut verified21 (by decide +kernel)

def fan538_22 : Fan := Function.update fan538_20 1 n20

def fan538_23 : Fan := Function.update fan538_22 9 n21

def fan538_24 : Fan := Function.update fan538_23 9 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece10 : Covered fan538_24 :=
  by_cut verified1 (by decide +kernel)

def fan538_25 : Fan := Function.update fan538_23 2 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece11 : Covered fan538_25 :=
  by_cut verified7 (by decide +kernel)

theorem covers_fan538_23 : Covered fan538_23 :=
  Covered.split 9 2 paid22 (by decide) (by decide +kernel) piece10 piece11

def fan538_26 : Fan := Function.update fan538_22 5 n21

def fan538_27 : Fan := Function.update fan538_26 5 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece12 : Covered fan538_27 :=
  by_cut verified13 (by decide +kernel)

def fan538_28 : Fan := Function.update fan538_26 2 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece13 : Covered fan538_28 :=
  by_cut verified7 (by decide +kernel)

theorem covers_fan538_26 : Covered fan538_26 :=
  Covered.split 5 2 paid22 (by decide) (by decide +kernel) piece12 piece13

theorem covers_fan538_22 : Covered fan538_22 :=
  Covered.split 9 5 paid21 (by decide) (by decide +kernel) covers_fan538_23 covers_fan538_26

theorem covers_fan538_20 : Covered fan538_20 :=
  Covered.split 6 1 paid20 (by decide) (by decide +kernel) piece9 covers_fan538_22

theorem covers_fan538_16 : Covered fan538_16 :=
  Covered.split 4 1 paid18 (by decide) (by decide +kernel) covers_fan538_17 covers_fan538_20

theorem covers_fan538_4 : Covered fan538_4 :=
  Covered.split 9 8 paid14 (by decide) (by decide +kernel) covers_fan538_5 covers_fan538_16

def fan538_29 : Fan := Function.update fan538_3 3 n13

def fan538_30 : Fan := Function.update fan538_29 9 n14

def fan538_31 : Fan := Function.update fan538_30 3 n15

def fan538_32 : Fan := Function.update fan538_31 3 n16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece14 : Covered fan538_32 :=
  by_cut verified22 (by decide +kernel)

def fan538_33 : Fan := Function.update fan538_31 2 n16

def fan538_34 : Fan := Function.update fan538_33 3 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece15 : Covered fan538_34 :=
  by_cut verified22 (by decide +kernel)

def fan538_35 : Fan := Function.update fan538_33 2 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece16 : Covered fan538_35 :=
  by_cut verified9 (by decide +kernel)

theorem covers_fan538_33 : Covered fan538_33 :=
  Covered.split 3 2 paid17 (by decide) (by decide +kernel) piece15 piece16

theorem covers_fan538_31 : Covered fan538_31 :=
  Covered.split 3 2 paid16 (by decide) (by decide +kernel) piece14 covers_fan538_33

def fan538_36 : Fan := Function.update fan538_30 1 n15

def fan538_37 : Fan := Function.update fan538_36 2 n16

def fan538_38 : Fan := Function.update fan538_37 2 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece17 : Covered fan538_38 :=
  by_cut verified9 (by decide +kernel)

def fan538_39 : Fan := Function.update fan538_37 1 n17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece18 : Covered fan538_39 :=
  by_cut verified1 (by decide +kernel)

theorem covers_fan538_37 : Covered fan538_37 :=
  Covered.split 2 1 paid17 (by decide) (by decide +kernel) piece17 piece18

def fan538_40 : Fan := Function.update fan538_36 1 n16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece19 : Covered fan538_40 :=
  by_cut verified1 (by decide +kernel)

theorem covers_fan538_36 : Covered fan538_36 :=
  Covered.split 2 1 paid16 (by decide) (by decide +kernel) covers_fan538_37 piece19

theorem covers_fan538_30 : Covered fan538_30 :=
  Covered.split 3 1 paid15 (by decide) (by decide +kernel) covers_fan538_31 covers_fan538_36

def fan538_41 : Fan := Function.update fan538_29 8 n14

def fan538_42 : Fan := Function.update fan538_41 4 n18

def fan538_43 : Fan := Function.update fan538_42 4 n19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece20 : Covered fan538_43 :=
  by_cut verified29 (by decide +kernel)

def fan538_44 : Fan := Function.update fan538_42 3 n19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece21 : Covered fan538_44 :=
  by_cut verified38 (by decide +kernel)

theorem covers_fan538_42 : Covered fan538_42 :=
  Covered.split 4 3 paid19 (by decide) (by decide +kernel) piece20 piece21

def fan538_45 : Fan := Function.update fan538_41 1 n18

def fan538_46 : Fan := Function.update fan538_45 6 n20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece22 : Covered fan538_46 :=
  by_cut verified21 (by decide +kernel)

def fan538_47 : Fan := Function.update fan538_45 1 n20

def fan538_48 : Fan := Function.update fan538_47 9 n21

def fan538_49 : Fan := Function.update fan538_48 9 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece23 : Covered fan538_49 :=
  by_cut verified1 (by decide +kernel)

def fan538_50 : Fan := Function.update fan538_48 2 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece24 : Covered fan538_50 :=
  by_cut verified7 (by decide +kernel)

theorem covers_fan538_48 : Covered fan538_48 :=
  Covered.split 9 2 paid22 (by decide) (by decide +kernel) piece23 piece24

def fan538_51 : Fan := Function.update fan538_47 3 n21

def fan538_52 : Fan := Function.update fan538_51 3 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece25 : Covered fan538_52 :=
  by_cut verified22 (by decide +kernel)

def fan538_53 : Fan := Function.update fan538_51 2 n22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece26 : Covered fan538_53 :=
  by_cut verified7 (by decide +kernel)

theorem covers_fan538_51 : Covered fan538_51 :=
  Covered.split 3 2 paid22 (by decide) (by decide +kernel) piece25 piece26

theorem covers_fan538_47 : Covered fan538_47 :=
  Covered.split 9 3 paid21 (by decide) (by decide +kernel) covers_fan538_48 covers_fan538_51

theorem covers_fan538_45 : Covered fan538_45 :=
  Covered.split 6 1 paid20 (by decide) (by decide +kernel) piece22 covers_fan538_47

theorem covers_fan538_41 : Covered fan538_41 :=
  Covered.split 4 1 paid18 (by decide) (by decide +kernel) covers_fan538_42 covers_fan538_45

theorem covers_fan538_29 : Covered fan538_29 :=
  Covered.split 9 8 paid14 (by decide) (by decide +kernel) covers_fan538_30 covers_fan538_41

theorem covers_fan538_3 : Covered fan538_3 :=
  Covered.split 5 3 paid13 (by decide) (by decide +kernel) covers_fan538_4 covers_fan538_29

theorem covers_fan538_1 : Covered fan538_1 :=
  Covered.split 8 1 paid12 (by decide) (by decide +kernel) piece0 covers_fan538_3

def fan538_54 : Fan := Function.update base538 0 n11

def fan538_55 : Fan := Function.update fan538_54 8 n12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece27 : Covered fan538_55 :=
  by_cut verified31 (by decide +kernel)

def fan538_56 : Fan := Function.update fan538_54 1 n12

def fan538_57 : Fan := Function.update fan538_56 5 n23

def fan538_58 : Fan := Function.update fan538_57 8 n14

def fan538_59 : Fan := Function.update fan538_58 3 n24

def fan538_60 : Fan := Function.update fan538_59 5 n25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece28 : Covered fan538_60 :=
  by_cut verified18 (by decide +kernel)

def fan538_61 : Fan := Function.update fan538_59 3 n25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece29 : Covered fan538_61 :=
  by_cut verified27 (by decide +kernel)

theorem covers_fan538_59 : Covered fan538_59 :=
  Covered.split 5 3 paid25 (by decide) (by decide +kernel) piece28 piece29

def fan538_62 : Fan := Function.update fan538_58 0 n24

def fan538_63 : Fan := Function.update fan538_62 2 n26

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece30 : Covered fan538_63 :=
  by_cut verified19 (by decide +kernel)

def fan538_64 : Fan := Function.update fan538_62 0 n26

def fan538_65 : Fan := Function.update fan538_64 5 n27

def fan538_66 : Fan := Function.update fan538_65 6 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece31 : Covered fan538_66 :=
  by_cut verified3 (by decide +kernel)

def fan538_67 : Fan := Function.update fan538_65 5 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece32 : Covered fan538_67 :=
  by_cut verified18 (by decide +kernel)

theorem covers_fan538_65 : Covered fan538_65 :=
  Covered.split 6 5 paid28 (by decide) (by decide +kernel) piece31 piece32

def fan538_68 : Fan := Function.update fan538_64 1 n27

def fan538_69 : Fan := Function.update fan538_68 6 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece33 : Covered fan538_69 :=
  by_cut verified3 (by decide +kernel)

def fan538_70 : Fan := Function.update fan538_68 1 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece34 : Covered fan538_70 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_68 : Covered fan538_68 :=
  Covered.split 6 1 paid28 (by decide) (by decide +kernel) piece33 piece34

theorem covers_fan538_64 : Covered fan538_64 :=
  Covered.split 5 1 paid27 (by decide) (by decide +kernel) covers_fan538_65 covers_fan538_68

theorem covers_fan538_62 : Covered fan538_62 :=
  Covered.split 2 0 paid26 (by decide) (by decide +kernel) piece30 covers_fan538_64

theorem covers_fan538_58 : Covered fan538_58 :=
  Covered.split 3 0 paid24 (by decide) (by decide +kernel) covers_fan538_59 covers_fan538_62

def fan538_71 : Fan := Function.update fan538_57 0 n14

def fan538_72 : Fan := Function.update fan538_71 5 n27

def fan538_73 : Fan := Function.update fan538_72 6 n28

def fan538_74 : Fan := Function.update fan538_73 6 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece35 : Covered fan538_74 :=
  by_cut verified4 (by decide +kernel)

def fan538_75 : Fan := Function.update fan538_73 5 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece36 : Covered fan538_75 :=
  by_cut verified18 (by decide +kernel)

theorem covers_fan538_73 : Covered fan538_73 :=
  Covered.split 6 5 paid29 (by decide) (by decide +kernel) piece35 piece36

def fan538_76 : Fan := Function.update fan538_72 5 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece37 : Covered fan538_76 :=
  by_cut verified18 (by decide +kernel)

theorem covers_fan538_72 : Covered fan538_72 :=
  Covered.split 6 5 paid28 (by decide) (by decide +kernel) covers_fan538_73 piece37

def fan538_77 : Fan := Function.update fan538_71 1 n27

def fan538_78 : Fan := Function.update fan538_77 6 n28

def fan538_79 : Fan := Function.update fan538_78 6 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece38 : Covered fan538_79 :=
  by_cut verified4 (by decide +kernel)

def fan538_80 : Fan := Function.update fan538_78 1 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece39 : Covered fan538_80 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_78 : Covered fan538_78 :=
  Covered.split 6 1 paid29 (by decide) (by decide +kernel) piece38 piece39

def fan538_81 : Fan := Function.update fan538_77 1 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece40 : Covered fan538_81 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_77 : Covered fan538_77 :=
  Covered.split 6 1 paid28 (by decide) (by decide +kernel) covers_fan538_78 piece40

theorem covers_fan538_71 : Covered fan538_71 :=
  Covered.split 5 1 paid27 (by decide) (by decide +kernel) covers_fan538_72 covers_fan538_77

theorem covers_fan538_57 : Covered fan538_57 :=
  Covered.split 8 0 paid14 (by decide) (by decide +kernel) covers_fan538_58 covers_fan538_71

def fan538_82 : Fan := Function.update fan538_56 4 n23

def fan538_83 : Fan := Function.update fan538_82 8 n14

def fan538_84 : Fan := Function.update fan538_83 3 n24

def fan538_85 : Fan := Function.update fan538_84 4 n25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece41 : Covered fan538_85 :=
  by_cut verified37 (by decide +kernel)

def fan538_86 : Fan := Function.update fan538_84 3 n25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece42 : Covered fan538_86 :=
  by_cut verified27 (by decide +kernel)

theorem covers_fan538_84 : Covered fan538_84 :=
  Covered.split 4 3 paid25 (by decide) (by decide +kernel) piece41 piece42

def fan538_87 : Fan := Function.update fan538_83 0 n24

def fan538_88 : Fan := Function.update fan538_87 2 n26

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece43 : Covered fan538_88 :=
  by_cut verified19 (by decide +kernel)

def fan538_89 : Fan := Function.update fan538_87 0 n26

def fan538_90 : Fan := Function.update fan538_89 4 n27

def fan538_91 : Fan := Function.update fan538_90 6 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece44 : Covered fan538_91 :=
  by_cut verified3 (by decide +kernel)

def fan538_92 : Fan := Function.update fan538_90 4 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece45 : Covered fan538_92 :=
  by_cut verified0 (by decide +kernel)

theorem covers_fan538_90 : Covered fan538_90 :=
  Covered.split 6 4 paid28 (by decide) (by decide +kernel) piece44 piece45

def fan538_93 : Fan := Function.update fan538_89 1 n27

def fan538_94 : Fan := Function.update fan538_93 6 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece46 : Covered fan538_94 :=
  by_cut verified3 (by decide +kernel)

def fan538_95 : Fan := Function.update fan538_93 1 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece47 : Covered fan538_95 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_93 : Covered fan538_93 :=
  Covered.split 6 1 paid28 (by decide) (by decide +kernel) piece46 piece47

theorem covers_fan538_89 : Covered fan538_89 :=
  Covered.split 4 1 paid27 (by decide) (by decide +kernel) covers_fan538_90 covers_fan538_93

theorem covers_fan538_87 : Covered fan538_87 :=
  Covered.split 2 0 paid26 (by decide) (by decide +kernel) piece43 covers_fan538_89

theorem covers_fan538_83 : Covered fan538_83 :=
  Covered.split 3 0 paid24 (by decide) (by decide +kernel) covers_fan538_84 covers_fan538_87

def fan538_96 : Fan := Function.update fan538_82 0 n14

def fan538_97 : Fan := Function.update fan538_96 4 n27

def fan538_98 : Fan := Function.update fan538_97 6 n28

def fan538_99 : Fan := Function.update fan538_98 6 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece48 : Covered fan538_99 :=
  by_cut verified4 (by decide +kernel)

def fan538_100 : Fan := Function.update fan538_98 4 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece49 : Covered fan538_100 :=
  by_cut verified0 (by decide +kernel)

theorem covers_fan538_98 : Covered fan538_98 :=
  Covered.split 6 4 paid29 (by decide) (by decide +kernel) piece48 piece49

def fan538_101 : Fan := Function.update fan538_97 4 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece50 : Covered fan538_101 :=
  by_cut verified0 (by decide +kernel)

theorem covers_fan538_97 : Covered fan538_97 :=
  Covered.split 6 4 paid28 (by decide) (by decide +kernel) covers_fan538_98 piece50

def fan538_102 : Fan := Function.update fan538_96 1 n27

def fan538_103 : Fan := Function.update fan538_102 6 n28

def fan538_104 : Fan := Function.update fan538_103 6 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece51 : Covered fan538_104 :=
  by_cut verified4 (by decide +kernel)

def fan538_105 : Fan := Function.update fan538_103 1 n29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece52 : Covered fan538_105 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_103 : Covered fan538_103 :=
  Covered.split 6 1 paid29 (by decide) (by decide +kernel) piece51 piece52

def fan538_106 : Fan := Function.update fan538_102 1 n28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece53 : Covered fan538_106 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan538_102 : Covered fan538_102 :=
  Covered.split 6 1 paid28 (by decide) (by decide +kernel) covers_fan538_103 piece53

theorem covers_fan538_96 : Covered fan538_96 :=
  Covered.split 4 1 paid27 (by decide) (by decide +kernel) covers_fan538_97 covers_fan538_102

theorem covers_fan538_82 : Covered fan538_82 :=
  Covered.split 8 0 paid14 (by decide) (by decide +kernel) covers_fan538_83 covers_fan538_96

theorem covers_fan538_56 : Covered fan538_56 :=
  Covered.split 5 4 paid23 (by decide) (by decide +kernel) covers_fan538_57 covers_fan538_82

theorem covers_fan538_54 : Covered fan538_54 :=
  Covered.split 8 1 paid12 (by decide) (by decide +kernel) piece27 covers_fan538_56

theorem covers_base538 : Covered base538 :=
  Covered.split 9 0 paid11 (by decide) (by decide +kernel) covers_fan538_1 covers_fan538_54

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
