import QubitMeasurements.Seven.LossTree67Part3

/-! Coefficient subdivision for 67, part 4. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node67_103 : Proves book67 ![0,19,2,3,4,5,6,7,12,22] := by
  refine divide (g := {5,7,4}) (t := 10) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,19,2,3,4,5,6,7,12,22] : Fin 10 → Fin 25) 5 10 = ![0,19,2,3,4,10,6,7,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_97
  · have he : Function.update (![0,19,2,3,4,5,6,7,12,22] : Fin 10 → Fin 25) 7 10 = ![0,19,2,3,4,5,6,10,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_98
  · have he : Function.update (![0,19,2,3,4,5,6,7,12,22] : Fin 10 → Fin 25) 4 10 = ![0,19,2,3,10,5,6,7,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_102

def factor67_66 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-2092,-3553,4418,-5020,1407,3260,-874]),
    (1,![-6178,-7561,4877,7615,-617,-4867,7286]),
    (1,![-7577,-5492,-7527,4095,-9879,8102,-6790])]

theorem node67_104 : Proves book67 ![22,19,2,3,4,10,6,7,12,15] :=
  terminal (l := factor67_66) (by decide +kernel)

def factor67_67 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![6757,351,1369,4137,-4957,821,5989]),
    (1,![-5041,-6436,-6722,7755,-7025,272,-3609]),
    (1,![-5375,-7643,7274,4764,5103,-9961,7146])]

theorem node67_105 : Proves book67 ![22,19,2,3,4,5,6,10,12,15] :=
  terminal (l := factor67_67) (by decide +kernel)

def factor67_68 : List (Row 7) :=
  [(1,![698,-516,747,-559,-333,754,345]),
    (1,![-6073,-1094,1973,-8174,4329,797,-4451]),
    (1,![-7593,-9583,3876,5665,-1803,-936,2109]),
    (1,![-2223,-2581,-8971,857,-8824,9893,-8694])]

theorem node67_106 : Proves book67 ![22,19,2,3,10,17,6,7,12,15] :=
  terminal (l := factor67_68) (by decide +kernel)

def factor67_69 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,-1]),
    (1,![334,-582,648,-535,-165,626,119]),
    (1,![-9747,-5894,-669,-2513,2127,-142,-5427]),
    (1,![-738,-7810,-422,9649,-5683,-284,3170]),
    (1,![-2073,-1972,9946,512,7944,-9973,7774])]

theorem node67_107 : Proves book67 ![22,19,2,3,10,5,6,17,12,15] :=
  terminal (l := factor67_69) (by decide +kernel)

def factor67_70 : List (Row 7) :=
  [(1,![3012,-3276,3813,-3227,-1277,3872,1166]),
    (1,![-8250,-3245,2058,-4892,3819,-105,-3545]),
    (1,![-4222,-8644,1863,8068,-3579,-1488,3875]),
    (1,![-2235,-1993,-8815,720,-8422,9096,-8427])]

theorem node67_108 : Proves book67 ![22,19,2,3,10,14,6,7,12,17] :=
  terminal (l := factor67_70) (by decide +kernel)

def factor67_71 : List (Row 7) :=
  [(1,![0,0,-1,0,1,0,0]),
    (1,![-1031,4233,-3632,3526,536,-3615,-54]),
    (1,![-9873,-4877,-1356,-305,1957,-1477,-4198]),
    (1,![-541,7472,540,-9333,6148,230,-4121]),
    (1,![-1063,-1558,9200,569,7619,-9201,8084])]

theorem node67_109 : Proves book67 ![22,19,2,3,10,5,6,14,12,17] :=
  terminal (l := factor67_71) (by decide +kernel)

def factor67_72 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-259,-5472,4801,-5332,16,4610,-649]),
    (1,![9487,3803,1559,-2001,-313,1449,2401]),
    (1,![-2745,7429,-1050,-8217,6281,-600,-5910]),
    (1,![-1533,-597,8566,-61,7773,-8732,7672])]

theorem node67_110 : Proves book67 ![22,19,2,3,10,5,6,7,14,17] :=
  terminal (l := factor67_72) (by decide +kernel)

theorem node67_111 : Proves book67 ![22,19,2,3,10,5,6,7,12,17] := by
  refine divide (g := {5,7,8}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 5 14 = ![22,19,2,3,10,14,6,7,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_108
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 7 14 = ![22,19,2,3,10,5,6,14,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_109
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 8 14 = ![22,19,2,3,10,5,6,7,14,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_110

theorem node67_112 : Proves book67 ![22,19,2,3,10,5,6,7,12,15] := by
  refine divide (g := {5,7,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 5 17 = ![22,19,2,3,10,17,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_106
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 7 17 = ![22,19,2,3,10,5,6,17,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_107
  · have he : Function.update (![22,19,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 9 17 = ![22,19,2,3,10,5,6,7,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_111

theorem node67_113 : Proves book67 ![22,19,2,3,4,5,6,7,12,15] := by
  refine divide (g := {5,7,4}) (t := 10) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,19,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 5 10 = ![22,19,2,3,4,10,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_104
  · have he : Function.update (![22,19,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 7 10 = ![22,19,2,3,4,5,6,10,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_105
  · have he : Function.update (![22,19,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 4 10 = ![22,19,2,3,10,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_112

theorem node67_114 : Proves book67 ![0,19,2,3,4,5,6,7,12,15] := by
  refine divide (g := {9,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,19,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 9 22 = ![0,19,2,3,4,5,6,7,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_103
  · have he : Function.update (![0,19,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 0 22 = ![22,19,2,3,4,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_113

def factor67_73 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-2091,-3553,4418,-5020,1407,3260,-874]),
    (1,![-6178,-7561,4877,7615,-617,-4867,7286]),
    (1,![-7577,-5492,-7527,4095,-9879,8102,-6790])]

theorem node67_115 : Proves book67 ![19,11,2,3,4,10,6,7,12,15] :=
  terminal (l := factor67_73) (by decide +kernel)

def factor67_74 : List (Row 7) :=
  [(1,![6757,351,1369,4137,-4957,821,5989]),
    (1,![-5041,-6436,-6722,7755,-7025,272,-3608]),
    (1,![-5375,-7643,7274,4764,5103,-9961,7146])]

theorem node67_116 : Proves book67 ![19,11,2,3,4,5,6,10,12,15] :=
  terminal (l := factor67_74) (by decide +kernel)

def factor67_75 : List (Row 7) :=
  [(1,![698,-516,747,-559,-333,754,345]),
    (1,![-6073,-1094,1973,-8174,4329,797,-4451]),
    (1,![-7593,-9583,3876,5665,-1803,-936,2109]),
    (1,![-2223,-2581,-8971,857,-8824,9893,-8694])]

theorem node67_117 : Proves book67 ![19,11,2,3,10,13,6,7,12,15] :=
  terminal (l := factor67_75) (by decide +kernel)

def factor67_76 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![334,-582,648,-535,-165,626,119]),
    (1,![-9747,-5894,-669,-2513,2127,-142,-5427]),
    (1,![-738,-7810,-422,9649,-5683,-284,3170]),
    (1,![-2073,-1972,9946,512,7944,-9973,7774])]

theorem node67_118 : Proves book67 ![19,11,2,3,10,5,6,13,12,15] :=
  terminal (l := factor67_76) (by decide +kernel)

def factor67_77 : List (Row 7) :=
  [(1,![698,-516,747,-559,-333,754,345]),
    (1,![-6073,-1094,1973,-8174,4329,797,-4451]),
    (1,![-7593,-9583,3876,5665,-1803,-936,2109]),
    (1,![-2223,-2581,-8971,857,-8824,9893,-8694])]

theorem node67_119 : Proves book67 ![19,13,2,3,10,17,6,7,12,15] :=
  terminal (l := factor67_77) (by decide +kernel)

def factor67_78 : List (Row 7) :=
  [(1,![334,-582,648,-535,-165,626,119]),
    (1,![-9747,-5894,-669,-2513,2127,-142,-5427]),
    (1,![-738,-7810,-422,9649,-5683,-284,3170]),
    (1,![-2073,-1972,9946,512,7944,-9973,7774])]

theorem node67_120 : Proves book67 ![19,13,2,3,10,5,6,17,12,15] :=
  terminal (l := factor67_78) (by decide +kernel)

def factor67_79 : List (Row 7) :=
  [(1,![3012,-3276,3813,-3227,-1277,3872,1166]),
    (1,![-8250,-3245,2058,-4892,3819,-105,-3545]),
    (1,![-4222,-8644,1863,8068,-3579,-1488,3875]),
    (1,![-2235,-1993,-8815,720,-8422,9096,-8427])]

theorem node67_121 : Proves book67 ![19,13,2,3,10,14,6,7,12,17] :=
  terminal (l := factor67_79) (by decide +kernel)

def factor67_80 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-1031,4233,-3632,3526,536,-3615,-54]),
    (1,![-9873,-4877,-1356,-305,1957,-1477,-4198]),
    (1,![-541,7472,540,-9333,6148,230,-4121]),
    (1,![-1063,-1558,9200,569,7619,-9201,8084])]

theorem node67_122 : Proves book67 ![19,13,2,3,10,5,6,14,12,17] :=
  terminal (l := factor67_80) (by decide +kernel)

def factor67_81 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-262,-5474,4800,-5331,16,4609,-650]),
    (1,![9487,3801,1561,-2003,-313,1451,2400]),
    (1,![-2745,7429,-1050,-8217,6281,-600,-5909]),
    (1,![-1533,-597,8566,-61,7773,-8732,7672])]

theorem node67_123 : Proves book67 ![19,13,2,3,10,5,6,7,14,17] :=
  terminal (l := factor67_81) (by decide +kernel)

theorem node67_124 : Proves book67 ![19,13,2,3,10,5,6,7,12,17] := by
  refine divide (g := {5,7,8}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 5 14 = ![19,13,2,3,10,14,6,7,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_121
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 7 14 = ![19,13,2,3,10,5,6,14,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_122
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,17] : Fin 10 → Fin 25) 8 14 = ![19,13,2,3,10,5,6,7,14,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_123

theorem node67_125 : Proves book67 ![19,13,2,3,10,5,6,7,12,15] := by
  refine divide (g := {5,7,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 5 17 = ![19,13,2,3,10,17,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_119
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 7 17 = ![19,13,2,3,10,5,6,17,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_120
  · have he : Function.update (![19,13,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 9 17 = ![19,13,2,3,10,5,6,7,12,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_124

theorem node67_126 : Proves book67 ![19,11,2,3,10,5,6,7,12,15] := by
  refine divide (g := {5,7,1}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,11,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 5 13 = ![19,11,2,3,10,13,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_117
  · have he : Function.update (![19,11,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 7 13 = ![19,11,2,3,10,5,6,13,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_118
  · have he : Function.update (![19,11,2,3,10,5,6,7,12,15] : Fin 10 → Fin 25) 1 13 = ![19,13,2,3,10,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_125

theorem node67_127 : Proves book67 ![19,11,2,3,4,5,6,7,12,15] := by
  refine divide (g := {5,7,4}) (t := 10) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,11,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 5 10 = ![19,11,2,3,4,10,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_115
  · have he : Function.update (![19,11,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 7 10 = ![19,11,2,3,4,5,6,10,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_116
  · have he : Function.update (![19,11,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 4 10 = ![19,11,2,3,10,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_126

theorem node67_128 : Proves book67 ![0,11,2,3,4,5,6,7,12,15] := by
  refine divide (g := {1,0}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,11,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 1 19 = ![0,19,2,3,4,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_114
  · have he : Function.update (![0,11,2,3,4,5,6,7,12,15] : Fin 10 → Fin 25) 0 19 = ![19,11,2,3,4,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_127

theorem node67_129 : Proves book67 ![0,11,2,3,4,5,6,7,8,15] := by
  refine divide (g := {1,8}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,11,2,3,4,5,6,7,8,15] : Fin 10 → Fin 25) 1 12 = ![0,12,2,3,4,5,6,7,8,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_96
  · have he : Function.update (![0,11,2,3,4,5,6,7,8,15] : Fin 10 → Fin 25) 8 12 = ![0,11,2,3,4,5,6,7,12,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_128

theorem node67_130 : Proves book67 ![0,11,2,3,4,5,6,7,8,9] := by
  refine divide (g := {0,9}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 0 15 = ![15,11,2,3,4,5,6,7,8,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_35
  · have he : Function.update (![0,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 9 15 = ![0,11,2,3,4,5,6,7,8,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_129

theorem node67_131 : Proves book67 ![0,1,2,3,4,5,6,7,8,9] := by
  refine divide (g := {8,1}) (t := 11) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 8 11 = ![0,1,2,3,4,5,6,7,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_21
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 1 11 = ![0,11,2,3,4,5,6,7,8,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_130

end

end QubitSettings.Seven.Census.Thirteen.Loss
