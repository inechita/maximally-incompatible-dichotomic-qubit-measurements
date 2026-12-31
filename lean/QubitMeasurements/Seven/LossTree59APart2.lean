import QubitMeasurements.Seven.LossTree59APart1

/-! Coefficient subdivision for 59A, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59A_92 : Proves bank59A ![22,3,4,5,6,7,13,9,35,31,23] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![22,3,4,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 6 15 = ![22,3,4,5,6,7,15,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_88
  · have he : Function.update (![22,3,4,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 2 15 = ![22,3,15,5,6,7,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_91

theorem node59A_93 : Proves bank59A ![21,3,4,5,6,7,13,9,35,31,23] := by
  refine divide (g := {5,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 5 22 = ![21,3,4,5,6,22,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_87
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 0 22 = ![22,3,4,5,6,7,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_92

theorem node59A_94 : Proves bank59A ![21,3,4,5,6,7,13,9,35,31,20] := by
  refine divide (g := {6,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,31,20] : Fin 11 → Fin 38) 6 23 = ![21,3,4,5,6,7,23,9,35,31,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_86
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,31,20] : Fin 11 → Fin 38) 10 23 = ![21,3,4,5,6,7,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_93

theorem node59A_95 : Proves bank59A ![21,3,4,5,6,7,13,9,35,27,20] := by
  refine divide (g := {6,9}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,27,20] : Fin 11 → Fin 38) 6 31 = ![21,3,4,5,6,7,31,9,35,27,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_85
  · have he : Function.update (![21,3,4,5,6,7,13,9,35,27,20] : Fin 11 → Fin 38) 9 31 = ![21,3,4,5,6,7,13,9,35,31,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_94

theorem node59A_96 : Proves bank59A ![21,3,4,5,6,7,13,9,10,27,20] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,3,4,5,6,7,13,9,10,27,20] : Fin 11 → Fin 38) 5 35 = ![21,3,4,5,6,35,13,9,10,27,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_84
  · have he : Function.update (![21,3,4,5,6,7,13,9,10,27,20] : Fin 11 → Fin 38) 8 35 = ![21,3,4,5,6,7,13,9,35,27,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_95

theorem node59A_97 : Proves bank59A ![21,3,4,5,6,7,13,9,10,27,12] := by
  refine divide (g := {5,10}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,3,4,5,6,7,13,9,10,27,12] : Fin 11 → Fin 38) 5 20 = ![21,3,4,5,6,20,13,9,10,27,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_83
  · have he : Function.update (![21,3,4,5,6,7,13,9,10,27,12] : Fin 11 → Fin 38) 10 20 = ![21,3,4,5,6,7,13,9,10,27,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_96

def factor59A_51 : List (Row 7) :=
  [(1,![-2590,-4599,2414,2112,-7008,-3162,4244]),
    (1,![-9656,-7177,-4439,1225,1390,646,-8978]),
    (1,![-140,5225,-8627,9695,-6994,9463,1160])]

theorem node59A_98 : Proves bank59A ![30,3,4,5,6,7,15,9,10,27,21] :=
  terminal (l := factor59A_51) (by decide +kernel)

def factor59A_52 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,1]),
    (1,![210,6189,-4623,1533,6389,-1681,-1468]),
    (1,![-8851,-4940,-7244,5818,-2454,1698,-5834]),
    (1,![-4644,-6103,5110,-7985,7288,-9708,-7986])]

theorem node59A_99 : Proves bank59A ![30,3,15,5,17,7,13,9,10,27,21] :=
  terminal (l := factor59A_52) (by decide +kernel)

def factor59A_53 : List (Row 7) :=
  [(1,![-2,3,-2,3,3,-4,4]),
    (1,![6226,1398,4206,-377,-5169,1951,9370]),
    (1,![-7765,-8401,-320,4419,-7251,-2019,3154]),
    (1,![-950,-5237,9065,-8961,4546,-9596,1490])]

theorem node59A_100 : Proves bank59A ![30,3,17,5,6,7,13,9,10,27,21] :=
  terminal (l := factor59A_53) (by decide +kernel)

theorem node59A_101 : Proves bank59A ![30,3,15,5,6,7,13,9,10,27,21] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,3,15,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 4 17 = ![30,3,15,5,17,7,13,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_99
  · have he : Function.update (![30,3,15,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 2 17 = ![30,3,17,5,6,7,13,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_100

theorem node59A_102 : Proves bank59A ![30,3,4,5,6,7,13,9,10,27,21] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,3,4,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 6 15 = ![30,3,4,5,6,7,15,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_98
  · have he : Function.update (![30,3,4,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 2 15 = ![30,3,15,5,6,7,13,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_101

def factor59A_54 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,1,0]),
    (1,![-2138,2179,-5849,-2326,6876,1293,-9566]),
    (1,![-7036,-7671,3423,-2094,1234,-8396,-2007]),
    (1,![-6774,-6030,-7351,9496,-7153,5272,-2102])]

theorem node59A_103 : Proves bank59A ![2,3,4,5,6,35,13,9,10,30,21] :=
  terminal (l := factor59A_54) (by decide +kernel)

def factor59A_55 : List (Row 7) :=
  [(1,![1,-1,1,-1,-1,1,-1]),
    (1,![-2139,2179,-5848,-2326,6876,1293,-9566]),
    (1,![-7036,-7671,3423,-2094,1234,-8396,-2006]),
    (1,![-6774,-6030,-7351,9496,-7153,5272,-2102])]

theorem node59A_104 : Proves bank59A ![26,3,4,5,6,22,13,9,35,30,21] :=
  terminal (l := factor59A_55) (by decide +kernel)

def factor59A_56 : List (Row 7) :=
  [(1,![-2689,-3806,1986,2059,-5858,-3717,4358]),
    (1,![-9629,-7452,-4575,1266,1002,821,-8916]),
    (1,![-15,5472,-8665,9702,-8040,9245,1214])]

theorem node59A_105 : Proves bank59A ![26,3,4,5,6,7,15,9,35,30,22] :=
  terminal (l := factor59A_56) (by decide +kernel)

def factor59A_57 : List (Row 7) :=
  [(1,![-1946,1083,-3539,-902,5541,814,-9870]),
    (1,![-9808,-9110,-1262,2628,-4331,-3370,-1563]),
    (1,![42,3977,-9266,9605,-7107,9379,-344])]

theorem node59A_106 : Proves bank59A ![26,3,15,5,6,7,13,9,35,30,22] :=
  terminal (l := factor59A_57) (by decide +kernel)

theorem node59A_107 : Proves bank59A ![26,3,4,5,6,7,13,9,35,30,22] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![26,3,4,5,6,7,13,9,35,30,22] : Fin 11 → Fin 38) 6 15 = ![26,3,4,5,6,7,15,9,35,30,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_105
  · have he : Function.update (![26,3,4,5,6,7,13,9,35,30,22] : Fin 11 → Fin 38) 2 15 = ![26,3,15,5,6,7,13,9,35,30,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_106

theorem node59A_108 : Proves bank59A ![26,3,4,5,6,7,13,9,35,30,21] := by
  refine divide (g := {5,10}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![26,3,4,5,6,7,13,9,35,30,21] : Fin 11 → Fin 38) 5 22 = ![26,3,4,5,6,22,13,9,35,30,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_104
  · have he : Function.update (![26,3,4,5,6,7,13,9,35,30,21] : Fin 11 → Fin 38) 10 22 = ![26,3,4,5,6,7,13,9,35,30,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_107

def factor59A_58 : List (Row 7) :=
  [(1,![-640,-2091,3092,2330,-6949,-3980,7730]),
    (1,![-9831,-9038,-1453,704,-2595,-2161,-6336]),
    (1,![-1706,3728,-9396,9697,-6703,8913,267])]

theorem node59A_109 : Proves bank59A ![2,3,4,5,6,7,15,9,35,30,26] :=
  terminal (l := factor59A_58) (by decide +kernel)

def factor59A_59 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-2053,821,-3465,-902,5320,824,-9904]),
    (1,![-9785,-9208,-1007,2471,-4533,-3491,-1333]),
    (1,![164,-3811,9325,-9647,7151,-9333,331])]

theorem node59A_110 : Proves bank59A ![2,3,15,5,6,7,13,9,35,30,26] :=
  terminal (l := factor59A_59) (by decide +kernel)

theorem node59A_111 : Proves bank59A ![2,3,4,5,6,7,13,9,35,30,26] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,35,30,26] : Fin 11 → Fin 38) 6 15 = ![2,3,4,5,6,7,15,9,35,30,26] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_109
  · have he : Function.update (![2,3,4,5,6,7,13,9,35,30,26] : Fin 11 → Fin 38) 2 15 = ![2,3,15,5,6,7,13,9,35,30,26] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_110

theorem node59A_112 : Proves bank59A ![2,3,4,5,6,7,13,9,35,30,21] := by
  refine divide (g := {0,10}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,35,30,21] : Fin 11 → Fin 38) 0 26 = ![26,3,4,5,6,7,13,9,35,30,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_108
  · have he : Function.update (![2,3,4,5,6,7,13,9,35,30,21] : Fin 11 → Fin 38) 10 26 = ![2,3,4,5,6,7,13,9,35,30,26] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_111

theorem node59A_113 : Proves bank59A ![2,3,4,5,6,7,13,9,10,30,21] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,30,21] : Fin 11 → Fin 38) 5 35 = ![2,3,4,5,6,35,13,9,10,30,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_103
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,30,21] : Fin 11 → Fin 38) 8 35 = ![2,3,4,5,6,7,13,9,35,30,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_112

theorem node59A_114 : Proves bank59A ![2,3,4,5,6,7,13,9,10,27,21] := by
  refine divide (g := {0,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 0 30 = ![30,3,4,5,6,7,13,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_102
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,27,21] : Fin 11 → Fin 38) 9 30 = ![2,3,4,5,6,7,13,9,10,30,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_113

theorem node59A_115 : Proves bank59A ![2,3,4,5,6,7,13,9,10,27,12] := by
  refine divide (g := {0,10}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,27,12] : Fin 11 → Fin 38) 0 21 = ![21,3,4,5,6,7,13,9,10,27,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_97
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,27,12] : Fin 11 → Fin 38) 10 21 = ![2,3,4,5,6,7,13,9,10,27,21] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_114

theorem node59A_116 : Proves bank59A ![2,3,4,5,6,7,13,9,10,24,12] := by
  refine divide (g := {0,9}) (t := 27) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,24,12] : Fin 11 → Fin 38) 0 27 = ![27,3,4,5,6,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_82
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,24,12] : Fin 11 → Fin 38) 9 27 = ![2,3,4,5,6,7,13,9,10,27,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_115

theorem node59A_117 : Proves bank59A ![2,3,4,5,6,7,13,9,10,11,12] := by
  refine divide (g := {0,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 0 24 = ![24,3,4,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_63
  · have he : Function.update (![2,3,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![2,3,4,5,6,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_116

theorem node59A_118 : Proves bank59A ![2,3,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {0,6}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 0 13 = ![13,3,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_32
  · have he : Function.update (![2,3,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 6 13 = ![2,3,4,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_117

def factor59A_60 : List (Row 7) :=
  [(1,![-486,164,448,3894,-736,-1510,2709]),
    (1,![-979,-6379,647,2549,-7543,4556,-3072]),
    (1,![-8522,-7339,2574,-2088,2754,-8388,-2436]),
    (1,![-5114,2318,-9629,8599,5910,2564,-8789])]

theorem node59A_119 : Proves bank59A ![0,13,4,5,6,7,8,9,10,11,12] :=
  terminal (l := factor59A_60) (by decide +kernel)

def factor59A_61 : List (Row 7) :=
  [(1,![-496,225,259,3172,-510,-1391,2397]),
    (1,![-1063,-6069,577,2822,-7778,4412,-2542]),
    (1,![-8849,-7403,2004,-1798,2834,-8252,-3156]),
    (1,![-4504,2875,-9775,8872,5583,3235,-8820])]

theorem node59A_120 : Proves bank59A ![0,24,4,5,6,7,13,9,10,11,12] :=
  terminal (l := factor59A_61) (by decide +kernel)

def factor59A_62 : List (Row 7) :=
  [(1,![-352,722,-307,1620,486,-1461,1786]),
    (1,![-124,2496,245,-5327,8628,-5083,-2667]),
    (1,![-9947,-7871,-1028,2900,-1228,-5694,-5912]),
    (1,![-935,5591,-9937,7781,4876,6290,-7397])]

theorem node59A_121 : Proves bank59A ![0,2,4,5,6,7,13,9,10,24,12] :=
  terminal (l := factor59A_62) (by decide +kernel)

theorem node59A_122 : Proves bank59A ![0,2,4,5,6,7,13,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 1 24 = ![0,24,4,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_120
  · have he : Function.update (![0,2,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![0,2,4,5,6,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_121

theorem node59A_123 : Proves bank59A ![0,2,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,6}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 1 13 = ![0,13,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_119
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 6 13 = ![0,2,4,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_122

def factor59A_63 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![0,-1,0,0,0,0,-1]),
    (1,![1619,2172,-2935,6136,-4240,4168,2555]),
    (1,![-9716,684,-4577,7707,4143,-7628,1128]),
    (1,![-1721,-9736,8392,1709,-8052,-4942,9601])]

theorem node59A_124 : Proves bank59A ![0,13,3,5,6,7,8,9,10,11,12] :=
  terminal (l := factor59A_63) (by decide +kernel)

def factor59A_64 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![0,-1,0,0,0,0,0]),
    (1,![1742,2247,-2751,5909,-4047,4062,2644]),
    (1,![-9633,890,-4801,7852,4153,-7535,978]),
    (1,![-2037,-9703,8328,1848,-8146,-5168,9593])]

theorem node59A_125 : Proves bank59A ![0,24,3,5,6,7,13,9,10,11,12] :=
  terminal (l := factor59A_64) (by decide +kernel)

def factor59A_65 : List (Row 7) :=
  [(1,![-1,-2,-1,0,-1,1,-2]),
    (1,![2119,1755,-1498,3639,-2994,3453,2844]),
    (1,![-7498,3446,-7435,8586,4436,-5423,-187]),
    (1,![-6264,-9220,6514,3606,-8445,-7657,9583])]

theorem node59A_126 : Proves bank59A ![0,2,3,5,6,7,13,9,10,24,12] :=
  terminal (l := factor59A_65) (by decide +kernel)

theorem node59A_127 : Proves bank59A ![0,2,3,5,6,7,13,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 1 24 = ![0,24,3,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_125
  · have he : Function.update (![0,2,3,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![0,2,3,5,6,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_126

theorem node59A_128 : Proves bank59A ![0,2,3,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,6}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 1 13 = ![0,13,3,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_124
  · have he : Function.update (![0,2,3,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 6 13 = ![0,2,3,5,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_127

def factor59A_66 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![5,0,1,-10,-2,6,-2]),
    (1,![2871,5791,813,-2458,4555,-3812,4480]),
    (1,![-2778,4292,-8914,-931,7861,2647,-8402]),
    (1,![-9165,-6929,4454,-9646,4174,-8855,-3051])]

theorem node59A_129 : Proves bank59A ![0,13,3,4,6,7,8,9,10,11,12] :=
  terminal (l := factor59A_66) (by decide +kernel)

def factor59A_67 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![1,0,0,-1,0,1,0]),
    (1,![3145,4805,1248,-2536,4626,-3664,3938]),
    (1,![-3273,2969,-7389,-2472,8620,1501,-8990]),
    (1,![-8908,-8250,6618,-9350,2064,-9181,-1905])]

theorem node59A_130 : Proves bank59A ![0,24,3,4,6,7,13,9,10,11,12] :=
  terminal (l := factor59A_67) (by decide +kernel)

def factor59A_68 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-5199,-4191,-3103,3745,-4134,3532,-4794]),
    (1,![-1966,1887,-4307,-5348,9042,-63,-8752]),
    (1,![-8311,-8879,8472,-7571,-1051,-9353,-609])]

theorem node59A_131 : Proves bank59A ![0,2,3,4,6,7,13,9,10,24,12] :=
  terminal (l := factor59A_68) (by decide +kernel)

theorem node59A_132 : Proves bank59A ![0,2,3,4,6,7,13,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 1 24 = ![0,24,3,4,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_130
  · have he : Function.update (![0,2,3,4,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![0,2,3,4,6,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_131

theorem node59A_133 : Proves bank59A ![0,2,3,4,6,7,8,9,10,11,12] := by
  refine divide (g := {1,6}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 1 13 = ![0,13,3,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_129
  · have he : Function.update (![0,2,3,4,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 6 13 = ![0,2,3,4,6,7,13,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_132

def factor59A_69 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,-1]),
    (1,![825,1074,705,575,-269,-4295,2358]),
    (1,![5549,5810,271,-6158,6145,744,-1112]),
    (1,![-3032,7164,-9597,7251,3799,1273,1652]),
    (1,![-7700,-3706,-2701,-3021,6906,-8907,-9510])]

theorem node59A_134 : Proves bank59A ![0,24,3,4,5,7,8,9,10,11,12] :=
  terminal (l := factor59A_69) (by decide +kernel)

def factor59A_70 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![757,962,726,534,-259,-4009,2288]),
    (1,![5684,5900,321,-6155,6269,667,-1146]),
    (1,![-2996,7087,-9645,7239,3830,1011,1589]),
    (1,![-7622,-3741,-2512,-3064,6777,-9078,-9534])]

theorem node59A_135 : Proves bank59A ![0,13,3,4,5,7,8,9,10,24,12] :=
  terminal (l := factor59A_70) (by decide +kernel)

def factor59A_71 : List (Row 7) :=
  [(1,![-187,1572,-396,1344,1147,-3547,2552]),
    (1,![-7445,-3914,-4944,8549,-5343,786,87]),
    (1,![-3390,3064,-6537,96,8359,-1237,-8675]),
    (1,![-5745,-8531,5712,-5006,-470,-9232,-4264])]

theorem node59A_136 : Proves bank59A ![0,2,3,4,5,7,13,9,10,24,12] :=
  terminal (l := factor59A_71) (by decide +kernel)

theorem node59A_137 : Proves bank59A ![0,2,3,4,5,7,8,9,10,24,12] := by
  refine divide (g := {1,6}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,24,12] : Fin 11 → Fin 38) 1 13 = ![0,13,3,4,5,7,8,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_135
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,24,12] : Fin 11 → Fin 38) 6 13 = ![0,2,3,4,5,7,13,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_136

end

end QubitSettings.Seven.Census.Thirteen.Loss
