import QubitMeasurements.Seven.TriplePairFirstFan

/-! Closed subdivision for the 675 mask. The two children of a midpoint split retain opposite original generators. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

def base675 : Fan := ![n0,n1,n2,n3,n4,n5,n7,n8,n9,n10]

def fan675_1 : Fan := Function.update base675 7 n12

def fan675_2 : Fan := Function.update fan675_1 8 n11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece54 : Covered fan675_2 :=
  by_cut verified32 (by decide +kernel)

def fan675_3 : Fan := Function.update fan675_1 0 n11

def fan675_4 : Fan := Function.update fan675_3 4 n30

def fan675_5 : Fan := Function.update fan675_4 8 n31

def fan675_6 : Fan := Function.update fan675_5 5 n32

def fan675_7 : Fan := Function.update fan675_6 5 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece55 : Covered fan675_7 :=
  by_cut verified25 (by decide +kernel)

def fan675_8 : Fan := Function.update fan675_6 4 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece56 : Covered fan675_8 :=
  by_cut verified15 (by decide +kernel)

theorem covers_fan675_6 : Covered fan675_6 :=
  Covered.split 5 4 paid33 (by decide) (by decide +kernel) piece55 piece56

def fan675_9 : Fan := Function.update fan675_5 0 n32

def fan675_10 : Fan := Function.update fan675_9 9 n34

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece57 : Covered fan675_10 :=
  by_cut verified24 (by decide +kernel)

def fan675_11 : Fan := Function.update fan675_9 0 n34

def fan675_12 : Fan := Function.update fan675_11 7 n35

def fan675_13 : Fan := Function.update fan675_12 7 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece58 : Covered fan675_13 :=
  by_cut verified2 (by decide +kernel)

def fan675_14 : Fan := Function.update fan675_12 3 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece59 : Covered fan675_14 :=
  by_cut verified8 (by decide +kernel)

theorem covers_fan675_12 : Covered fan675_12 :=
  Covered.split 7 3 paid36 (by decide) (by decide +kernel) piece58 piece59

def fan675_15 : Fan := Function.update fan675_11 4 n35

def fan675_16 : Fan := Function.update fan675_15 4 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece60 : Covered fan675_16 :=
  by_cut verified15 (by decide +kernel)

def fan675_17 : Fan := Function.update fan675_15 3 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece61 : Covered fan675_17 :=
  by_cut verified8 (by decide +kernel)

theorem covers_fan675_15 : Covered fan675_15 :=
  Covered.split 4 3 paid36 (by decide) (by decide +kernel) piece60 piece61

theorem covers_fan675_11 : Covered fan675_11 :=
  Covered.split 7 4 paid35 (by decide) (by decide +kernel) covers_fan675_12 covers_fan675_15

theorem covers_fan675_9 : Covered fan675_9 :=
  Covered.split 9 0 paid34 (by decide) (by decide +kernel) piece57 covers_fan675_11

theorem covers_fan675_5 : Covered fan675_5 :=
  Covered.split 5 0 paid32 (by decide) (by decide +kernel) covers_fan675_6 covers_fan675_9

def fan675_18 : Fan := Function.update fan675_4 7 n31

def fan675_19 : Fan := Function.update fan675_18 4 n37

def fan675_20 : Fan := Function.update fan675_19 4 n38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece62 : Covered fan675_20 :=
  by_cut verified15 (by decide +kernel)

def fan675_21 : Fan := Function.update fan675_19 3 n38

def fan675_22 : Fan := Function.update fan675_21 4 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece63 : Covered fan675_22 :=
  by_cut verified15 (by decide +kernel)

def fan675_23 : Fan := Function.update fan675_21 3 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece64 : Covered fan675_23 :=
  by_cut verified10 (by decide +kernel)

theorem covers_fan675_21 : Covered fan675_21 :=
  Covered.split 4 3 paid39 (by decide) (by decide +kernel) piece63 piece64

theorem covers_fan675_19 : Covered fan675_19 :=
  Covered.split 4 3 paid38 (by decide) (by decide +kernel) piece62 covers_fan675_21

def fan675_24 : Fan := Function.update fan675_18 0 n37

def fan675_25 : Fan := Function.update fan675_24 3 n38

def fan675_26 : Fan := Function.update fan675_25 3 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece65 : Covered fan675_26 :=
  by_cut verified10 (by decide +kernel)

def fan675_27 : Fan := Function.update fan675_25 0 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece66 : Covered fan675_27 :=
  by_cut verified2 (by decide +kernel)

theorem covers_fan675_25 : Covered fan675_25 :=
  Covered.split 3 0 paid39 (by decide) (by decide +kernel) piece65 piece66

def fan675_28 : Fan := Function.update fan675_24 0 n38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece67 : Covered fan675_28 :=
  by_cut verified2 (by decide +kernel)

theorem covers_fan675_24 : Covered fan675_24 :=
  Covered.split 3 0 paid38 (by decide) (by decide +kernel) covers_fan675_25 piece67

theorem covers_fan675_18 : Covered fan675_18 :=
  Covered.split 4 0 paid37 (by decide) (by decide +kernel) covers_fan675_19 covers_fan675_24

theorem covers_fan675_4 : Covered fan675_4 :=
  Covered.split 8 7 paid31 (by decide) (by decide +kernel) covers_fan675_5 covers_fan675_18

def fan675_29 : Fan := Function.update fan675_3 2 n30

def fan675_30 : Fan := Function.update fan675_29 8 n31

def fan675_31 : Fan := Function.update fan675_30 5 n32

def fan675_32 : Fan := Function.update fan675_31 5 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece68 : Covered fan675_32 :=
  by_cut verified25 (by decide +kernel)

def fan675_33 : Fan := Function.update fan675_31 2 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece69 : Covered fan675_33 :=
  by_cut verified39 (by decide +kernel)

theorem covers_fan675_31 : Covered fan675_31 :=
  Covered.split 5 2 paid33 (by decide) (by decide +kernel) piece68 piece69

def fan675_34 : Fan := Function.update fan675_30 0 n32

def fan675_35 : Fan := Function.update fan675_34 9 n34

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece70 : Covered fan675_35 :=
  by_cut verified24 (by decide +kernel)

def fan675_36 : Fan := Function.update fan675_34 0 n34

def fan675_37 : Fan := Function.update fan675_36 7 n35

def fan675_38 : Fan := Function.update fan675_37 7 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece71 : Covered fan675_38 :=
  by_cut verified2 (by decide +kernel)

def fan675_39 : Fan := Function.update fan675_37 3 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece72 : Covered fan675_39 :=
  by_cut verified8 (by decide +kernel)

theorem covers_fan675_37 : Covered fan675_37 :=
  Covered.split 7 3 paid36 (by decide) (by decide +kernel) piece71 piece72

def fan675_40 : Fan := Function.update fan675_36 2 n35

def fan675_41 : Fan := Function.update fan675_40 3 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece73 : Covered fan675_41 :=
  by_cut verified8 (by decide +kernel)

def fan675_42 : Fan := Function.update fan675_40 2 n36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece74 : Covered fan675_42 :=
  by_cut verified11 (by decide +kernel)

theorem covers_fan675_40 : Covered fan675_40 :=
  Covered.split 3 2 paid36 (by decide) (by decide +kernel) piece73 piece74

theorem covers_fan675_36 : Covered fan675_36 :=
  Covered.split 7 2 paid35 (by decide) (by decide +kernel) covers_fan675_37 covers_fan675_40

theorem covers_fan675_34 : Covered fan675_34 :=
  Covered.split 9 0 paid34 (by decide) (by decide +kernel) piece70 covers_fan675_36

theorem covers_fan675_30 : Covered fan675_30 :=
  Covered.split 5 0 paid32 (by decide) (by decide +kernel) covers_fan675_31 covers_fan675_34

def fan675_43 : Fan := Function.update fan675_29 7 n31

def fan675_44 : Fan := Function.update fan675_43 2 n37

def fan675_45 : Fan := Function.update fan675_44 3 n38

def fan675_46 : Fan := Function.update fan675_45 3 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece75 : Covered fan675_46 :=
  by_cut verified10 (by decide +kernel)

def fan675_47 : Fan := Function.update fan675_45 2 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece76 : Covered fan675_47 :=
  by_cut verified36 (by decide +kernel)

theorem covers_fan675_45 : Covered fan675_45 :=
  Covered.split 3 2 paid39 (by decide) (by decide +kernel) piece75 piece76

def fan675_48 : Fan := Function.update fan675_44 2 n38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece77 : Covered fan675_48 :=
  by_cut verified11 (by decide +kernel)

theorem covers_fan675_44 : Covered fan675_44 :=
  Covered.split 3 2 paid38 (by decide) (by decide +kernel) covers_fan675_45 piece77

def fan675_49 : Fan := Function.update fan675_43 0 n37

def fan675_50 : Fan := Function.update fan675_49 3 n38

def fan675_51 : Fan := Function.update fan675_50 3 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece78 : Covered fan675_51 :=
  by_cut verified10 (by decide +kernel)

def fan675_52 : Fan := Function.update fan675_50 0 n39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece79 : Covered fan675_52 :=
  by_cut verified2 (by decide +kernel)

theorem covers_fan675_50 : Covered fan675_50 :=
  Covered.split 3 0 paid39 (by decide) (by decide +kernel) piece78 piece79

def fan675_53 : Fan := Function.update fan675_49 0 n38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece80 : Covered fan675_53 :=
  by_cut verified2 (by decide +kernel)

theorem covers_fan675_49 : Covered fan675_49 :=
  Covered.split 3 0 paid38 (by decide) (by decide +kernel) covers_fan675_50 piece80

theorem covers_fan675_43 : Covered fan675_43 :=
  Covered.split 2 0 paid37 (by decide) (by decide +kernel) covers_fan675_44 covers_fan675_49

theorem covers_fan675_29 : Covered fan675_29 :=
  Covered.split 8 7 paid31 (by decide) (by decide +kernel) covers_fan675_30 covers_fan675_43

theorem covers_fan675_3 : Covered fan675_3 :=
  Covered.split 4 2 paid30 (by decide) (by decide +kernel) covers_fan675_4 covers_fan675_29

theorem covers_fan675_1 : Covered fan675_1 :=
  Covered.split 8 0 paid11 (by decide) (by decide +kernel) piece54 covers_fan675_3

def fan675_54 : Fan := Function.update base675 1 n12

def fan675_55 : Fan := Function.update fan675_54 8 n11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece81 : Covered fan675_55 :=
  by_cut verified28 (by decide +kernel)

def fan675_56 : Fan := Function.update fan675_54 0 n11

def fan675_57 : Fan := Function.update fan675_56 5 n23

def fan675_58 : Fan := Function.update fan675_57 8 n31

def fan675_59 : Fan := Function.update fan675_58 2 n40

def fan675_60 : Fan := Function.update fan675_59 5 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece82 : Covered fan675_60 :=
  by_cut verified14 (by decide +kernel)

def fan675_61 : Fan := Function.update fan675_59 2 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece83 : Covered fan675_61 :=
  by_cut verified26 (by decide +kernel)

theorem covers_fan675_59 : Covered fan675_59 :=
  Covered.split 5 2 paid33 (by decide) (by decide +kernel) piece82 piece83

def fan675_62 : Fan := Function.update fan675_58 0 n40

def fan675_63 : Fan := Function.update fan675_62 3 n41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece84 : Covered fan675_63 :=
  by_cut verified23 (by decide +kernel)

def fan675_64 : Fan := Function.update fan675_62 0 n41

def fan675_65 : Fan := Function.update fan675_64 5 n27

def fan675_66 : Fan := Function.update fan675_65 9 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece85 : Covered fan675_66 :=
  by_cut verified20 (by decide +kernel)

def fan675_67 : Fan := Function.update fan675_65 5 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece86 : Covered fan675_67 :=
  by_cut verified14 (by decide +kernel)

theorem covers_fan675_65 : Covered fan675_65 :=
  Covered.split 9 5 paid42 (by decide) (by decide +kernel) piece85 piece86

def fan675_68 : Fan := Function.update fan675_64 1 n27

def fan675_69 : Fan := Function.update fan675_68 9 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece87 : Covered fan675_69 :=
  by_cut verified20 (by decide +kernel)

def fan675_70 : Fan := Function.update fan675_68 1 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece88 : Covered fan675_70 :=
  by_cut verified6 (by decide +kernel)

theorem covers_fan675_68 : Covered fan675_68 :=
  Covered.split 9 1 paid42 (by decide) (by decide +kernel) piece87 piece88

theorem covers_fan675_64 : Covered fan675_64 :=
  Covered.split 5 1 paid27 (by decide) (by decide +kernel) covers_fan675_65 covers_fan675_68

theorem covers_fan675_62 : Covered fan675_62 :=
  Covered.split 3 0 paid41 (by decide) (by decide +kernel) piece84 covers_fan675_64

theorem covers_fan675_58 : Covered fan675_58 :=
  Covered.split 2 0 paid40 (by decide) (by decide +kernel) covers_fan675_59 covers_fan675_62

def fan675_71 : Fan := Function.update fan675_57 1 n31

def fan675_72 : Fan := Function.update fan675_71 5 n43

def fan675_73 : Fan := Function.update fan675_72 5 n44

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece89 : Covered fan675_73 :=
  by_cut verified17 (by decide +kernel)

def fan675_74 : Fan := Function.update fan675_72 2 n44

def fan675_75 : Fan := Function.update fan675_74 5 n45

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece90 : Covered fan675_75 :=
  by_cut verified17 (by decide +kernel)

def fan675_76 : Fan := Function.update fan675_74 2 n45

def fan675_77 : Fan := Function.update fan675_76 3 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece91 : Covered fan675_77 :=
  by_cut verified16 (by decide +kernel)

def fan675_78 : Fan := Function.update fan675_76 2 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece92 : Covered fan675_78 :=
  by_cut verified12 (by decide +kernel)

theorem covers_fan675_76 : Covered fan675_76 :=
  Covered.split 3 2 paid46 (by decide) (by decide +kernel) piece91 piece92

theorem covers_fan675_74 : Covered fan675_74 :=
  Covered.split 5 2 paid45 (by decide) (by decide +kernel) piece90 covers_fan675_76

theorem covers_fan675_72 : Covered fan675_72 :=
  Covered.split 5 2 paid44 (by decide) (by decide +kernel) piece89 covers_fan675_74

def fan675_79 : Fan := Function.update fan675_71 0 n43

def fan675_80 : Fan := Function.update fan675_79 2 n44

def fan675_81 : Fan := Function.update fan675_80 2 n45

def fan675_82 : Fan := Function.update fan675_81 3 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece93 : Covered fan675_82 :=
  by_cut verified16 (by decide +kernel)

def fan675_83 : Fan := Function.update fan675_81 2 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece94 : Covered fan675_83 :=
  by_cut verified12 (by decide +kernel)

theorem covers_fan675_81 : Covered fan675_81 :=
  Covered.split 3 2 paid46 (by decide) (by decide +kernel) piece93 piece94

def fan675_84 : Fan := Function.update fan675_80 0 n45

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece95 : Covered fan675_84 :=
  by_cut verified6 (by decide +kernel)

theorem covers_fan675_80 : Covered fan675_80 :=
  Covered.split 2 0 paid45 (by decide) (by decide +kernel) covers_fan675_81 piece95

def fan675_85 : Fan := Function.update fan675_79 0 n44

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece96 : Covered fan675_85 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan675_79 : Covered fan675_79 :=
  Covered.split 2 0 paid44 (by decide) (by decide +kernel) covers_fan675_80 piece96

theorem covers_fan675_71 : Covered fan675_71 :=
  Covered.split 5 0 paid43 (by decide) (by decide +kernel) covers_fan675_72 covers_fan675_79

theorem covers_fan675_57 : Covered fan675_57 :=
  Covered.split 8 1 paid31 (by decide) (by decide +kernel) covers_fan675_58 covers_fan675_71

def fan675_86 : Fan := Function.update fan675_56 4 n23

def fan675_87 : Fan := Function.update fan675_86 8 n31

def fan675_88 : Fan := Function.update fan675_87 2 n40

def fan675_89 : Fan := Function.update fan675_88 4 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece97 : Covered fan675_89 :=
  by_cut verified35 (by decide +kernel)

def fan675_90 : Fan := Function.update fan675_88 2 n33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece98 : Covered fan675_90 :=
  by_cut verified26 (by decide +kernel)

theorem covers_fan675_88 : Covered fan675_88 :=
  Covered.split 4 2 paid33 (by decide) (by decide +kernel) piece97 piece98

def fan675_91 : Fan := Function.update fan675_87 0 n40

def fan675_92 : Fan := Function.update fan675_91 3 n41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece99 : Covered fan675_92 :=
  by_cut verified23 (by decide +kernel)

def fan675_93 : Fan := Function.update fan675_91 0 n41

def fan675_94 : Fan := Function.update fan675_93 4 n27

def fan675_95 : Fan := Function.update fan675_94 9 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece100 : Covered fan675_95 :=
  by_cut verified20 (by decide +kernel)

def fan675_96 : Fan := Function.update fan675_94 4 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece101 : Covered fan675_96 :=
  by_cut verified0 (by decide +kernel)

theorem covers_fan675_94 : Covered fan675_94 :=
  Covered.split 9 4 paid42 (by decide) (by decide +kernel) piece100 piece101

def fan675_97 : Fan := Function.update fan675_93 1 n27

def fan675_98 : Fan := Function.update fan675_97 9 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece102 : Covered fan675_98 :=
  by_cut verified20 (by decide +kernel)

def fan675_99 : Fan := Function.update fan675_97 1 n42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece103 : Covered fan675_99 :=
  by_cut verified6 (by decide +kernel)

theorem covers_fan675_97 : Covered fan675_97 :=
  Covered.split 9 1 paid42 (by decide) (by decide +kernel) piece102 piece103

theorem covers_fan675_93 : Covered fan675_93 :=
  Covered.split 4 1 paid27 (by decide) (by decide +kernel) covers_fan675_94 covers_fan675_97

theorem covers_fan675_91 : Covered fan675_91 :=
  Covered.split 3 0 paid41 (by decide) (by decide +kernel) piece99 covers_fan675_93

theorem covers_fan675_87 : Covered fan675_87 :=
  Covered.split 2 0 paid40 (by decide) (by decide +kernel) covers_fan675_88 covers_fan675_91

def fan675_100 : Fan := Function.update fan675_86 1 n31

def fan675_101 : Fan := Function.update fan675_100 4 n43

def fan675_102 : Fan := Function.update fan675_101 9 n47

def fan675_103 : Fan := Function.update fan675_102 9 n48

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece104 : Covered fan675_103 :=
  by_cut verified34 (by decide +kernel)

def fan675_104 : Fan := Function.update fan675_102 3 n48

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece105 : Covered fan675_104 :=
  by_cut verified33 (by decide +kernel)

theorem covers_fan675_102 : Covered fan675_102 :=
  Covered.split 9 3 paid48 (by decide) (by decide +kernel) piece104 piece105

def fan675_105 : Fan := Function.update fan675_101 4 n47

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece106 : Covered fan675_105 :=
  by_cut verified0 (by decide +kernel)

theorem covers_fan675_101 : Covered fan675_101 :=
  Covered.split 9 4 paid47 (by decide) (by decide +kernel) covers_fan675_102 piece106

def fan675_106 : Fan := Function.update fan675_100 0 n43

def fan675_107 : Fan := Function.update fan675_106 2 n44

def fan675_108 : Fan := Function.update fan675_107 2 n45

def fan675_109 : Fan := Function.update fan675_108 3 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece107 : Covered fan675_109 :=
  by_cut verified16 (by decide +kernel)

def fan675_110 : Fan := Function.update fan675_108 2 n46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece108 : Covered fan675_110 :=
  by_cut verified12 (by decide +kernel)

theorem covers_fan675_108 : Covered fan675_108 :=
  Covered.split 3 2 paid46 (by decide) (by decide +kernel) piece107 piece108

def fan675_111 : Fan := Function.update fan675_107 0 n45

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece109 : Covered fan675_111 :=
  by_cut verified6 (by decide +kernel)

theorem covers_fan675_107 : Covered fan675_107 :=
  Covered.split 2 0 paid45 (by decide) (by decide +kernel) covers_fan675_108 piece109

def fan675_112 : Fan := Function.update fan675_106 0 n44

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem piece110 : Covered fan675_112 :=
  by_cut verified5 (by decide +kernel)

theorem covers_fan675_106 : Covered fan675_106 :=
  Covered.split 2 0 paid44 (by decide) (by decide +kernel) covers_fan675_107 piece110

theorem covers_fan675_100 : Covered fan675_100 :=
  Covered.split 4 0 paid43 (by decide) (by decide +kernel) covers_fan675_101 covers_fan675_106

theorem covers_fan675_86 : Covered fan675_86 :=
  Covered.split 8 1 paid31 (by decide) (by decide +kernel) covers_fan675_87 covers_fan675_100

theorem covers_fan675_56 : Covered fan675_56 :=
  Covered.split 5 4 paid23 (by decide) (by decide +kernel) covers_fan675_57 covers_fan675_86

theorem covers_fan675_54 : Covered fan675_54 :=
  Covered.split 8 0 paid11 (by decide) (by decide +kernel) piece81 covers_fan675_56

theorem covers_base675 : Covered base675 :=
  Covered.split 7 1 paid12 (by decide) (by decide +kernel) covers_fan675_1 covers_fan675_54

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
