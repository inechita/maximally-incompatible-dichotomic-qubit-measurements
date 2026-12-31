import QubitMeasurements.Seven.LossTree570Part3

/-! Coefficient subdivision for 570, part 4. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_106 : Proves book570 ![31,20,11,3,4,5,6,7,8,9,29] := by
  refine divide (g := {1,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,20,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 1 21 = ![31,21,11,3,4,5,6,7,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_102
  · have he : Function.update (![31,20,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 9 21 = ![31,20,11,3,4,5,6,7,8,21,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_105

def factor570_62 : List (Row 7) :=
  [(1,![430,-1835,9737,-5228,2006,4739,-1461]),
    (1,![-6749,-614,-1597,-8463,6380,-8690,-1001]),
    (1,![-7364,-9809,-1615,1004,-7432,1409,-9840])]

theorem node570_107 : Proves book570 ![28,21,11,3,4,5,6,31,8,9,29] :=
  terminal (l := factor570_62) (by decide +kernel)

def factor570_63 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_108 : Proves book570 ![28,20,11,3,4,5,6,31,8,21,29] :=
  terminal (l := factor570_63) (by decide +kernel)

theorem node570_109 : Proves book570 ![28,20,11,3,4,5,6,31,8,9,29] := by
  refine divide (g := {1,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,11,3,4,5,6,31,8,9,29] : Fin 11 → Fin 39) 1 21 = ![28,21,11,3,4,5,6,31,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_107
  · have he : Function.update (![28,20,11,3,4,5,6,31,8,9,29] : Fin 11 → Fin 39) 9 21 = ![28,20,11,3,4,5,6,31,8,21,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_108

theorem node570_110 : Proves book570 ![28,20,11,3,4,5,6,7,8,9,29] := by
  refine divide (g := {0,7}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 0 31 = ![31,20,11,3,4,5,6,7,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_106
  · have he : Function.update (![28,20,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 7 31 = ![28,20,11,3,4,5,6,31,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_109

theorem node570_111 : Proves book570 ![28,20,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {0,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 0 29 = ![29,20,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_99
  · have he : Function.update (![28,20,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 10 29 = ![28,20,11,3,4,5,6,7,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_110

def factor570_64 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-3615,-7987,6959,-2676,2802,-4433,2707]),
    (1,![1297,5779,3628,-8528,9546,4602,-1317]),
    (1,![-9231,1666,-6194,-4479,989,-7689,-9534])]

theorem node570_112 : Proves book570 ![30,1,14,3,4,37,6,7,20,9,10] :=
  terminal (l := factor570_64) (by decide +kernel)

def factor570_65 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-3615,-7987,6959,-2676,2802,-4433,2707]),
    (1,![1297,5779,3628,-8528,9546,4602,-1317]),
    (1,![-9231,1666,-6194,-4479,989,-7689,-9534])]

theorem node570_113 : Proves book570 ![37,1,14,3,4,26,6,7,20,9,10] :=
  terminal (l := factor570_65) (by decide +kernel)

def factor570_66 : List (Row 7) :=
  [(1,![-2551,-9937,-599,4776,-2201,-4366,2077]),
    (1,![-6642,-272,88,-8755,7636,-8969,-68]),
    (1,![-7024,1071,-9980,-706,-6067,670,-9780])]

theorem node570_114 : Proves book570 ![37,1,26,3,4,5,6,7,20,9,10] :=
  terminal (l := factor570_66) (by decide +kernel)

def factor570_67 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![4330,7383,6740,-4376,4159,4477,-209]),
    (1,![-3656,6739,-7382,-3591,-4001,3276,-9996]),
    (1,![8237,-213,-195,8241,-8164,8317,21])]

theorem node570_115 : Proves book570 ![37,1,24,3,4,5,6,7,26,9,10] :=
  terminal (l := factor570_67) (by decide +kernel)

def factor570_68 : List (Row 7) :=
  [(1,![-3094,-7707,-7707,5915,-5915,-3094,0]),
    (1,![-3465,6117,-6117,-4095,-4095,3465,-9998]),
    (1,![-8853,-1775,-1775,-6943,6943,-8853,0])]

theorem node570_116 : Proves book570 ![37,24,14,3,4,5,6,7,26,9,10] :=
  terminal (l := factor570_68) (by decide +kernel)

theorem node570_117 : Proves book570 ![37,1,14,3,4,5,6,7,26,9,10] := by
  refine divide (g := {2,1}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![37,1,14,3,4,5,6,7,26,9,10] : Fin 11 → Fin 39) 2 24 = ![37,1,24,3,4,5,6,7,26,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_115
  · have he : Function.update (![37,1,14,3,4,5,6,7,26,9,10] : Fin 11 → Fin 39) 1 24 = ![37,24,14,3,4,5,6,7,26,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_116

theorem node570_118 : Proves book570 ![37,1,14,3,4,5,6,7,20,9,10] := by
  refine divide (g := {5,2,8}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![37,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 5 26 = ![37,1,14,3,4,26,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_113
  · have he : Function.update (![37,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 2 26 = ![37,1,26,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_114
  · have he : Function.update (![37,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 8 26 = ![37,1,14,3,4,5,6,7,26,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_117

def factor570_69 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![4330,7383,6740,-4376,4159,4477,-209]),
    (1,![-3656,6739,-7382,-3591,-4001,3276,-9996]),
    (1,![8237,-213,-195,8241,-8164,8317,21])]

theorem node570_119 : Proves book570 ![36,1,24,3,4,5,6,7,37,9,10] :=
  terminal (l := factor570_69) (by decide +kernel)

def factor570_70 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-3094,-7707,-7707,5915,-5915,-3094,0]),
    (1,![-3465,6117,-6117,-4095,-4095,3465,-9998]),
    (1,![-8853,-1775,-1775,-6943,6943,-8853,0])]

theorem node570_120 : Proves book570 ![36,24,14,3,4,5,6,7,37,9,10] :=
  terminal (l := factor570_70) (by decide +kernel)

theorem node570_121 : Proves book570 ![36,1,14,3,4,5,6,7,37,9,10] := by
  refine divide (g := {2,1}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![36,1,14,3,4,5,6,7,37,9,10] : Fin 11 → Fin 39) 2 24 = ![36,1,24,3,4,5,6,7,37,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_119
  · have he : Function.update (![36,1,14,3,4,5,6,7,37,9,10] : Fin 11 → Fin 39) 1 24 = ![36,24,14,3,4,5,6,7,37,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_120

def factor570_71 : List (Row 7) :=
  [(1,![0,1,-1,0,0,0,0]),
    (1,![-3094,-7707,-7707,5915,-5915,-3094,0]),
    (1,![-3465,6117,-6117,-4095,-4095,3465,-9998]),
    (1,![-8853,-1775,-1775,-6943,6943,-8853,0])]

theorem node570_122 : Proves book570 ![30,36,14,3,4,5,6,7,37,9,10] :=
  terminal (l := factor570_71) (by decide +kernel)

theorem node570_123 : Proves book570 ![30,1,14,3,4,5,6,7,37,9,10] := by
  refine divide (g := {0,1}) (t := 36) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,1,14,3,4,5,6,7,37,9,10] : Fin 11 → Fin 39) 0 36 = ![36,1,14,3,4,5,6,7,37,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_121
  · have he : Function.update (![30,1,14,3,4,5,6,7,37,9,10] : Fin 11 → Fin 39) 1 36 = ![30,36,14,3,4,5,6,7,37,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_122

theorem node570_124 : Proves book570 ![30,1,14,3,4,5,6,7,20,9,10] := by
  refine divide (g := {5,0,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![30,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 5 37 = ![30,1,14,3,4,37,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_112
  · have he : Function.update (![30,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 0 37 = ![37,1,14,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_118
  · have he : Function.update (![30,1,14,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 8 37 = ![30,1,14,3,4,5,6,7,37,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_123

def factor570_72 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-7977,3373,-7318,-6153,-683,-3563,-8827]),
    (1,![-6027,-9412,6812,-7881,9975,-9342,4695])]

theorem node570_125 : Proves book570 ![30,1,12,23,4,5,6,7,20,14,10] :=
  terminal (l := factor570_72) (by decide +kernel)

def factor570_73 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-4442,-4873,-862,677,-4771,-442,-4075]),
    (1,![-6293,-6060,3776,-1284,6717,-9686,6279]),
    (1,![-6374,6284,-9218,-9892,5664,-2440,-6628])]

theorem node570_126 : Proves book570 ![30,1,12,3,23,5,6,7,20,14,10] :=
  terminal (l := factor570_73) (by decide +kernel)

def factor570_74 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-1159,-935,-87,-181,-223,2636,-906]),
    (1,![-1060,-7719,8363,-131,559,-1824,3103]),
    (1,![-1284,4599,3984,-9609,9939,898,-1402]),
    (1,![-9790,-4284,-3761,-2751,-903,-9427,-9356])]

theorem node570_127 : Proves book570 ![30,23,12,3,4,26,6,7,20,14,10] :=
  terminal (l := factor570_74) (by decide +kernel)

def factor570_75 : List (Row 7) :=
  [(1,![-1159,-935,-87,-181,-223,2636,-906]),
    (1,![-1060,-7719,8363,-131,559,-1824,3103]),
    (1,![-1284,4599,3984,-9609,9939,898,-1402]),
    (1,![-9790,-4284,-3761,-2751,-903,-9427,-9356])]

theorem node570_128 : Proves book570 ![30,23,12,3,4,37,6,7,20,26,10] :=
  terminal (l := factor570_75) (by decide +kernel)

def factor570_76 : List (Row 7) :=
  [(1,![-445,-743,5278,-1916,-810,3228,-2809]),
    (1,![547,7823,-4380,-5781,2199,2586,-4104]),
    (1,![-7702,-5968,-6079,-918,-5200,-1749,-8509]),
    (1,![-6335,-1613,3996,-7876,8211,-8933,1679])]

theorem node570_129 : Proves book570 ![37,23,12,3,4,5,6,7,20,26,10] :=
  terminal (l := factor570_76) (by decide +kernel)

def factor570_77 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![-1095,-2669,5771,-1258,-1308,2445,-2603]),
    (1,![-201,-7971,1620,6481,-1580,-3917,5835]),
    (1,![-6428,-4940,-7824,434,-6188,-1045,-7656]),
    (1,![-7577,-2210,1680,-7496,7580,-8806,720])]

theorem node570_130 : Proves book570 ![30,23,12,3,4,5,6,7,37,26,10] :=
  terminal (l := factor570_77) (by decide +kernel)

theorem node570_131 : Proves book570 ![30,23,12,3,4,5,6,7,20,26,10] := by
  refine divide (g := {5,0,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,26,10] : Fin 11 → Fin 39) 5 37 = ![30,23,12,3,4,37,6,7,20,26,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_128
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,26,10] : Fin 11 → Fin 39) 0 37 = ![37,23,12,3,4,5,6,7,20,26,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_129
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,26,10] : Fin 11 → Fin 39) 8 37 = ![30,23,12,3,4,5,6,7,37,26,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_130

def factor570_78 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-1095,-2669,5771,-1258,-1308,2445,-2603]),
    (1,![-201,-7972,1621,6481,-1580,-3916,5835]),
    (1,![-6428,-4940,-7824,433,-6188,-1045,-7656]),
    (1,![-7577,-2210,1680,-7496,7580,-8806,720])]

theorem node570_132 : Proves book570 ![30,23,12,3,4,5,6,7,26,14,10] :=
  terminal (l := factor570_78) (by decide +kernel)

theorem node570_133 : Proves book570 ![30,23,12,3,4,5,6,7,20,14,10] := by
  refine divide (g := {5,9,8}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 5 26 = ![30,23,12,3,4,26,6,7,20,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_127
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 9 26 = ![30,23,12,3,4,5,6,7,20,26,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_131
  · have he : Function.update (![30,23,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 8 26 = ![30,23,12,3,4,5,6,7,26,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_132

theorem node570_134 : Proves book570 ![30,1,12,3,4,5,6,7,20,14,10] := by
  refine divide (g := {3,4,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![30,1,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 3 23 = ![30,1,12,23,4,5,6,7,20,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_125
  · have he : Function.update (![30,1,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 4 23 = ![30,1,12,3,23,5,6,7,20,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_126
  · have he : Function.update (![30,1,12,3,4,5,6,7,20,14,10] : Fin 11 → Fin 39) 1 23 = ![30,23,12,3,4,5,6,7,20,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_133

theorem node570_135 : Proves book570 ![30,1,12,3,4,5,6,7,20,9,10] := by
  refine divide (g := {2,9}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,1,12,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 2 14 = ![30,1,14,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_124
  · have he : Function.update (![30,1,12,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 9 14 = ![30,1,12,3,4,5,6,7,20,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_134

def factor570_79 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-7977,3373,-7318,-6153,-683,-3563,-8827]),
    (1,![-6027,-9412,6812,-7881,9975,-9342,4695])]

theorem node570_136 : Proves book570 ![29,1,12,23,4,5,6,7,20,30,10] :=
  terminal (l := factor570_79) (by decide +kernel)

def factor570_80 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-4442,-4874,-862,677,-4771,-442,-4075]),
    (1,![-6293,-6060,3775,-1284,6717,-9686,6279]),
    (1,![-6374,6284,-9218,-9892,5664,-2440,-6628])]

theorem node570_137 : Proves book570 ![29,1,12,3,23,5,6,7,20,30,10] :=
  terminal (l := factor570_80) (by decide +kernel)

def factor570_81 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-1159,-935,-87,-181,-223,2636,-906]),
    (1,![-1060,-7719,8363,-131,559,-1824,3103]),
    (1,![-1284,4599,3984,-9609,9939,898,-1402]),
    (1,![-9790,-4284,-3761,-2751,-903,-9427,-9356])]

theorem node570_138 : Proves book570 ![29,23,12,3,4,37,6,7,20,30,10] :=
  terminal (l := factor570_81) (by decide +kernel)

def factor570_82 : List (Row 7) :=
  [(1,![-445,-743,5278,-1916,-810,3228,-2809]),
    (1,![547,7823,-4380,-5781,2199,2586,-4104]),
    (1,![-7702,-5968,-6079,-918,-5200,-1749,-8509]),
    (1,![-6335,-1613,3996,-7876,8211,-8933,1679])]

theorem node570_139 : Proves book570 ![29,23,12,3,4,5,6,7,20,37,10] :=
  terminal (l := factor570_82) (by decide +kernel)

def factor570_83 : List (Row 7) :=
  [(1,![-1095,-2669,5771,-1258,-1308,2445,-2603]),
    (1,![-201,-7971,1620,6481,-1580,-3917,5835]),
    (1,![-6428,-4940,-7824,434,-6188,-1045,-7656]),
    (1,![-7577,-2210,1680,-7496,7580,-8806,720])]

theorem node570_140 : Proves book570 ![29,23,12,3,4,5,6,7,37,30,10] :=
  terminal (l := factor570_83) (by decide +kernel)

theorem node570_141 : Proves book570 ![29,23,12,3,4,5,6,7,20,30,10] := by
  refine divide (g := {5,9,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 5 37 = ![29,23,12,3,4,37,6,7,20,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_138
  · have he : Function.update (![29,23,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 9 37 = ![29,23,12,3,4,5,6,7,20,37,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_139
  · have he : Function.update (![29,23,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 8 37 = ![29,23,12,3,4,5,6,7,37,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_140

end

end QubitSettings.Seven.Census.Thirteen.Loss
