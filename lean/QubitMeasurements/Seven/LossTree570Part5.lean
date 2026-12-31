import QubitMeasurements.Seven.LossTree570Part4

/-! Coefficient subdivision for 570, part 5. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_142 : Proves book570 ![29,1,12,3,4,5,6,7,20,30,10] := by
  refine divide (g := {3,4,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 3 23 = ![29,1,12,23,4,5,6,7,20,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_136
  · have he : Function.update (![29,1,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 4 23 = ![29,1,12,3,23,5,6,7,20,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_137
  · have he : Function.update (![29,1,12,3,4,5,6,7,20,30,10] : Fin 11 → Fin 39) 1 23 = ![29,23,12,3,4,5,6,7,20,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_141

theorem node570_143 : Proves book570 ![29,1,12,3,4,5,6,7,20,9,10] := by
  refine divide (g := {0,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,1,12,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 0 30 = ![30,1,12,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_135
  · have he : Function.update (![29,1,12,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 9 30 = ![29,1,12,3,4,5,6,7,20,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_142

def factor570_84 : List (Row 7) :=
  [(1,![-4676,-4497,-52,462,-3907,-224,-3894]),
    (1,![-4244,-7115,5254,320,5818,-7541,7875]),
    (1,![-7752,5396,-8506,-9982,7131,-6561,-4772])]

theorem node570_144 : Proves book570 ![29,1,13,3,23,5,6,7,20,9,14] :=
  terminal (l := factor570_84) (by decide +kernel)

def factor570_85 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![680,2237,3970,-4295,1324,3286,-2608]),
    (1,![-9435,3081,-7048,-6390,147,-5819,-7281]),
    (1,![-3236,-9245,5876,-6378,9909,-7436,6336])]

theorem node570_145 : Proves book570 ![29,1,13,23,4,5,6,7,20,9,14] :=
  terminal (l := factor570_85) (by decide +kernel)

def factor570_86 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-4463,-8785,6247,-1182,86,2088,-855]),
    (1,![389,4752,5100,-9023,9982,246,485]),
    (1,![-8938,-454,-5910,-4141,564,-9774,-9950])]

theorem node570_146 : Proves book570 ![29,23,13,3,4,25,6,7,20,9,14] :=
  terminal (l := factor570_86) (by decide +kernel)

def factor570_87 : List (Row 7) :=
  [(1,![-598,-1257,3076,-1761,-347,2061,-1904]),
    (1,![-933,-8527,2806,4219,-804,-2892,3569]),
    (1,![-4875,282,2634,-8694,8915,-8822,2466]),
    (1,![-8658,-5059,-8700,-1865,-4440,-3086,-8804])]

theorem node570_147 : Proves book570 ![30,23,25,3,4,5,6,7,20,9,14] :=
  terminal (l := factor570_87) (by decide +kernel)

def factor570_88 : List (Row 7) :=
  [(1,![-4462,-8785,6248,-1182,86,2087,-854]),
    (1,![388,4752,5100,-9023,9982,246,485]),
    (1,![-8939,-455,-5909,-4141,564,-9775,-9950])]

theorem node570_148 : Proves book570 ![29,23,25,3,4,37,6,7,20,30,14] :=
  terminal (l := factor570_88) (by decide +kernel)

def factor570_89 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-4462,-8785,6247,-1182,86,2087,-854]),
    (1,![389,4752,5100,-9023,9982,246,485]),
    (1,![-8938,-454,-5909,-4141,565,-9775,-9950])]

theorem node570_149 : Proves book570 ![29,23,25,3,4,26,6,7,20,37,14] :=
  terminal (l := factor570_89) (by decide +kernel)

def factor570_90 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,1]),
    (1,![-445,-743,5278,-1916,-810,3228,-2809]),
    (1,![547,7823,-4380,-5781,2199,2586,-4104]),
    (1,![-7702,-5968,-6079,-918,-5200,-1749,-8509]),
    (1,![-6335,-1613,3996,-7876,8211,-8933,1679])]

theorem node570_150 : Proves book570 ![29,23,25,3,4,5,6,7,20,37,26] :=
  terminal (l := factor570_90) (by decide +kernel)

def factor570_91 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-1095,-2669,5771,-1258,-1308,2445,-2603]),
    (1,![-201,-7971,1620,6481,-1580,-3917,5835]),
    (1,![-6428,-4940,-7824,434,-6188,-1045,-7656]),
    (1,![-7577,-2210,1680,-7496,7580,-8806,720])]

theorem node570_151 : Proves book570 ![29,23,25,3,4,5,6,7,26,37,14] :=
  terminal (l := factor570_91) (by decide +kernel)

theorem node570_152 : Proves book570 ![29,23,25,3,4,5,6,7,20,37,14] := by
  refine divide (g := {5,10,8}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,37,14] : Fin 11 → Fin 39) 5 26 = ![29,23,25,3,4,26,6,7,20,37,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_149
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,37,14] : Fin 11 → Fin 39) 10 26 = ![29,23,25,3,4,5,6,7,20,37,26] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_150
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,37,14] : Fin 11 → Fin 39) 8 26 = ![29,23,25,3,4,5,6,7,26,37,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_151

def factor570_92 : List (Row 7) :=
  [(1,![-1095,-2669,5771,-1258,-1308,2445,-2603]),
    (1,![-201,-7971,1620,6481,-1580,-3916,5835]),
    (1,![-6428,-4940,-7824,434,-6188,-1045,-7656]),
    (1,![-7577,-2210,1680,-7496,7580,-8806,720])]

theorem node570_153 : Proves book570 ![29,23,25,3,4,5,6,7,37,30,14] :=
  terminal (l := factor570_92) (by decide +kernel)

theorem node570_154 : Proves book570 ![29,23,25,3,4,5,6,7,20,30,14] := by
  refine divide (g := {5,9,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,30,14] : Fin 11 → Fin 39) 5 37 = ![29,23,25,3,4,37,6,7,20,30,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_148
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,30,14] : Fin 11 → Fin 39) 9 37 = ![29,23,25,3,4,5,6,7,20,37,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_152
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,30,14] : Fin 11 → Fin 39) 8 37 = ![29,23,25,3,4,5,6,7,37,30,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_153

theorem node570_155 : Proves book570 ![29,23,25,3,4,5,6,7,20,9,14] := by
  refine divide (g := {0,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 0 30 = ![30,23,25,3,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_147
  · have he : Function.update (![29,23,25,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 9 30 = ![29,23,25,3,4,5,6,7,20,30,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_154

def factor570_93 : List (Row 7) :=
  [(1,![1095,1458,-5641,3328,155,-3112,3777]),
    (1,![-3927,-9850,1066,3618,-2924,-3030,966]),
    (1,![-3503,845,-7831,-182,-6077,1773,-9135]),
    (1,![-8431,318,-2382,-8704,7379,-8829,-1145])]

theorem node570_156 : Proves book570 ![29,23,13,3,35,5,6,7,25,9,14] :=
  terminal (l := factor570_93) (by decide +kernel)

def factor570_94 : List (Row 7) :=
  [(1,![-813,-2771,2149,-600,-1466,1555,-2162]),
    (1,![1681,5659,5011,-5729,3941,3061,-1787]),
    (1,![-6091,3909,-8036,-4692,-2365,-1756,-9068]),
    (1,![-7705,-6707,2377,-6691,8757,-9224,3142])]

theorem node570_157 : Proves book570 ![29,23,13,35,4,5,6,7,25,9,14] :=
  terminal (l := factor570_94) (by decide +kernel)

def factor570_95 : List (Row 7) :=
  [(1,![-1,0,1,0,0,0,0]),
    (1,![1330,3114,-6188,3944,200,-4001,4469]),
    (1,![-1840,-8981,1749,2960,-281,-3143,3814]),
    (1,![-5941,-2874,-7588,1137,-6378,-702,-8083]),
    (1,![-7714,1162,-1013,-8623,7691,-8578,-330])]

theorem node570_158 : Proves book570 ![35,23,13,3,4,5,6,7,25,9,14] :=
  terminal (l := factor570_95) (by decide +kernel)

theorem node570_159 : Proves book570 ![29,23,13,3,4,5,6,7,25,9,14] := by
  refine divide (g := {4,3,0}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,13,3,4,5,6,7,25,9,14] : Fin 11 → Fin 39) 4 35 = ![29,23,13,3,35,5,6,7,25,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_156
  · have he : Function.update (![29,23,13,3,4,5,6,7,25,9,14] : Fin 11 → Fin 39) 3 35 = ![29,23,13,35,4,5,6,7,25,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_157
  · have he : Function.update (![29,23,13,3,4,5,6,7,25,9,14] : Fin 11 → Fin 39) 0 35 = ![35,23,13,3,4,5,6,7,25,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_158

theorem node570_160 : Proves book570 ![29,23,13,3,4,5,6,7,20,9,14] := by
  refine divide (g := {5,2,8}) (t := 25) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 5 25 = ![29,23,13,3,4,25,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_146
  · have he : Function.update (![29,23,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 2 25 = ![29,23,25,3,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_155
  · have he : Function.update (![29,23,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 8 25 = ![29,23,13,3,4,5,6,7,25,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_159

theorem node570_161 : Proves book570 ![29,1,13,3,4,5,6,7,20,9,14] := by
  refine divide (g := {4,3,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 4 23 = ![29,1,13,3,23,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_144
  · have he : Function.update (![29,1,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 3 23 = ![29,1,13,23,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_145
  · have he : Function.update (![29,1,13,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 1 23 = ![29,23,13,3,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_160

def factor570_96 : List (Row 7) :=
  [(1,![0,1,1,-1,0,1,-1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_162 : Proves book570 ![29,1,11,3,19,5,6,7,20,13,14] :=
  terminal (l := factor570_96) (by decide +kernel)

def factor570_97 : List (Row 7) :=
  [(1,![-359,-941,-1056,1402,-363,-1415,1217]),
    (1,![4024,8915,-3256,-313,3429,-1750,4605]),
    (1,![-4235,4134,-9277,-518,-3789,-1844,-8776]),
    (1,![-8106,-1583,1476,-9881,8586,-9565,492])]

theorem node570_163 : Proves book570 ![29,1,11,19,4,5,6,7,20,13,14] :=
  terminal (l := factor570_97) (by decide +kernel)

def factor570_98 : List (Row 7) :=
  [(1,![0,1,1,-1,0,1,-1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_164 : Proves book570 ![29,1,19,3,23,5,6,7,20,13,14] :=
  terminal (l := factor570_98) (by decide +kernel)

def factor570_99 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-359,-941,-1056,1402,-363,-1415,1217]),
    (1,![4024,8915,-3256,-313,3429,-1750,4605]),
    (1,![-4235,4134,-9277,-518,-3789,-1844,-8776]),
    (1,![-8106,-1583,1476,-9881,8586,-9565,492])]

theorem node570_165 : Proves book570 ![29,1,19,23,4,5,6,7,20,13,14] :=
  terminal (l := factor570_99) (by decide +kernel)

def factor570_100 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-4463,-8785,6247,-1182,86,2088,-854]),
    (1,![388,4752,5100,-9023,9982,246,485]),
    (1,![-8938,-454,-5909,-4141,564,-9775,-9950])]

theorem node570_166 : Proves book570 ![29,23,19,3,4,25,6,7,20,13,14] :=
  terminal (l := factor570_100) (by decide +kernel)

def factor570_101 : List (Row 7) :=
  [(1,![-4463,-8785,6247,-1182,86,2087,-854]),
    (1,![388,4752,5100,-9023,9982,246,485]),
    (1,![-8938,-455,-5909,-4140,564,-9775,-9950])]

theorem node570_167 : Proves book570 ![29,23,19,3,4,26,6,7,20,25,14] :=
  terminal (l := factor570_101) (by decide +kernel)

def factor570_102 : List (Row 7) :=
  [(1,![-293,-58,4893,-2766,-334,3795,-3260]),
    (1,![948,8156,-5642,-4264,1708,1666,-3316]),
    (1,![-7303,-5650,-5998,-340,-5536,-1214,-8805]),
    (1,![-6755,-1229,2865,-8603,8141,-9017,896])]

theorem node570_168 : Proves book570 ![29,23,19,3,4,5,6,7,20,25,26] :=
  terminal (l := factor570_102) (by decide +kernel)

def factor570_103 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![857,1937,-6062,2422,776,-3528,3337]),
    (1,![-993,-8450,3213,4934,-1394,-3072,4492]),
    (1,![-6629,-4803,-7110,305,-6000,-969,-8276]),
    (1,![-7368,-1317,1531,-8346,7837,-8783,390])]

theorem node570_169 : Proves book570 ![29,23,19,3,4,5,6,7,26,25,14] :=
  terminal (l := factor570_103) (by decide +kernel)

theorem node570_170 : Proves book570 ![29,23,19,3,4,5,6,7,20,25,14] := by
  refine divide (g := {5,10,8}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,25,14] : Fin 11 → Fin 39) 5 26 = ![29,23,19,3,4,26,6,7,20,25,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_167
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,25,14] : Fin 11 → Fin 39) 10 26 = ![29,23,19,3,4,5,6,7,20,25,26] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_168
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,25,14] : Fin 11 → Fin 39) 8 26 = ![29,23,19,3,4,5,6,7,26,25,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_169

end

end QubitSettings.Seven.Census.Thirteen.Loss
