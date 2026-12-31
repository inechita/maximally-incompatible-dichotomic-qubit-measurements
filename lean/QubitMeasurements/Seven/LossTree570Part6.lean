import QubitMeasurements.Seven.LossTree570Part5

/-! Coefficient subdivision for 570, part 6. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor570_104 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![160,1144,3838,-3512,517,3457,-3338]),
    (1,![-3906,-9827,5500,1230,-1649,-1218,-43]),
    (1,![-4681,-1175,-7198,292,-5990,720,-9392]),
    (1,![-7922,833,-1780,-9275,7816,-9274,-775])]

theorem node570_171 : Proves book570 ![29,23,19,3,35,5,6,7,25,13,14] :=
  terminal (l := factor570_104) (by decide +kernel)

def factor570_105 : List (Row 7) :=
  [(1,![-486,-2147,-3140,3803,-571,-3785,3681]),
    (1,![2700,9664,-4832,-759,2363,-1316,1668]),
    (1,![-5387,210,-8139,-45,-5351,-805,-9144]),
    (1,![-7963,-1387,712,-9215,8088,-9125,142])]

theorem node570_172 : Proves book570 ![29,23,19,35,4,5,6,7,25,13,14] :=
  terminal (l := factor570_105) (by decide +kernel)

def factor570_106 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![1330,3114,-6188,3944,200,-4001,4469]),
    (1,![-1840,-8981,1749,2960,-281,-3143,3814]),
    (1,![-5941,-2874,-7588,1137,-6378,-702,-8083]),
    (1,![-7714,1162,-1013,-8623,7691,-8578,-330])]

theorem node570_173 : Proves book570 ![35,23,19,3,4,5,6,7,25,13,14] :=
  terminal (l := factor570_106) (by decide +kernel)

theorem node570_174 : Proves book570 ![29,23,19,3,4,5,6,7,25,13,14] := by
  refine divide (g := {4,3,0}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,19,3,4,5,6,7,25,13,14] : Fin 11 → Fin 39) 4 35 = ![29,23,19,3,35,5,6,7,25,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_171
  · have he : Function.update (![29,23,19,3,4,5,6,7,25,13,14] : Fin 11 → Fin 39) 3 35 = ![29,23,19,35,4,5,6,7,25,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_172
  · have he : Function.update (![29,23,19,3,4,5,6,7,25,13,14] : Fin 11 → Fin 39) 0 35 = ![35,23,19,3,4,5,6,7,25,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_173

theorem node570_175 : Proves book570 ![29,23,19,3,4,5,6,7,20,13,14] := by
  refine divide (g := {5,9,8}) (t := 25) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 5 25 = ![29,23,19,3,4,25,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_166
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 9 25 = ![29,23,19,3,4,5,6,7,20,25,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_170
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 8 25 = ![29,23,19,3,4,5,6,7,25,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_174

theorem node570_176 : Proves book570 ![29,1,19,3,4,5,6,7,20,13,14] := by
  refine divide (g := {4,3,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 4 23 = ![29,1,19,3,23,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_164
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 3 23 = ![29,1,19,23,4,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_165
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 1 23 = ![29,23,19,3,4,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_175

theorem node570_177 : Proves book570 ![29,1,11,3,4,5,6,7,20,13,14] := by
  refine divide (g := {4,3,2}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 4 19 = ![29,1,11,3,19,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_162
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 3 19 = ![29,1,11,19,4,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_163
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,13,14] : Fin 11 → Fin 39) 2 19 = ![29,1,19,3,4,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_176

theorem node570_178 : Proves book570 ![29,1,11,3,4,5,6,7,20,9,14] := by
  refine divide (g := {2,9}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 2 13 = ![29,1,13,3,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_161
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,14] : Fin 11 → Fin 39) 9 13 = ![29,1,11,3,4,5,6,7,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_177

def factor570_107 : List (Row 7) :=
  [(1,![0,1,1,-1,0,1,-1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_179 : Proves book570 ![29,1,11,3,19,5,6,7,20,14,12] :=
  terminal (l := factor570_107) (by decide +kernel)

def factor570_108 : List (Row 7) :=
  [(1,![-396,-1043,-1205,1577,-404,-1597,1374]),
    (1,![4010,8922,-3243,-354,3425,-1701,4522]),
    (1,![-4254,4096,-9262,-559,-3795,-1796,-8797]),
    (1,![-8101,-1577,1485,-9851,8583,-9555,495])]

theorem node570_180 : Proves book570 ![29,1,11,19,4,5,6,7,20,14,12] :=
  terminal (l := factor570_108) (by decide +kernel)

def factor570_109 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![-396,-1044,-1205,1577,-404,-1597,1375]),
    (1,![4010,8922,-3243,-354,3425,-1701,4522]),
    (1,![-4254,4096,-9262,-559,-3795,-1796,-8797]),
    (1,![-8101,-1577,1485,-9851,8583,-9555,495])]

theorem node570_181 : Proves book570 ![29,1,19,23,4,5,6,7,20,14,12] :=
  terminal (l := factor570_109) (by decide +kernel)

def factor570_110 : List (Row 7) :=
  [(1,![0,0,-1,1,0,-1,1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_182 : Proves book570 ![29,1,19,3,23,5,6,7,20,14,12] :=
  terminal (l := factor570_110) (by decide +kernel)

def factor570_111 : List (Row 7) :=
  [(1,![-1300,-901,-269,-212,-258,3027,-1097]),
    (1,![-1558,-7984,8118,-176,410,-1350,2626]),
    (1,![-1228,4546,4096,-9591,9950,891,-1306]),
    (1,![-9713,-3838,-4147,-2810,-851,-9390,-9495])]

theorem node570_183 : Proves book570 ![29,23,19,3,4,26,6,7,20,14,12] :=
  terminal (l := factor570_111) (by decide +kernel)

def factor570_112 : List (Row 7) :=
  [(1,![-293,-58,4893,-2766,-334,3795,-3260]),
    (1,![948,8156,-5642,-4264,1708,1666,-3316]),
    (1,![-7303,-5650,-5998,-340,-5536,-1214,-8805]),
    (1,![-6755,-1229,2865,-8603,8141,-9017,896])]

theorem node570_184 : Proves book570 ![29,23,19,3,4,5,6,7,20,26,12] :=
  terminal (l := factor570_112) (by decide +kernel)

def factor570_113 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![857,1937,-6062,2422,776,-3528,3337]),
    (1,![-993,-8450,3213,4934,-1394,-3072,4492]),
    (1,![-6629,-4803,-7110,305,-6000,-969,-8276]),
    (1,![-7368,-1317,1531,-8346,7837,-8783,390])]

theorem node570_185 : Proves book570 ![29,23,19,3,4,5,6,7,26,14,12] :=
  terminal (l := factor570_113) (by decide +kernel)

theorem node570_186 : Proves book570 ![29,23,19,3,4,5,6,7,20,14,12] := by
  refine divide (g := {5,9,8}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 5 26 = ![29,23,19,3,4,26,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_183
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 9 26 = ![29,23,19,3,4,5,6,7,20,26,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_184
  · have he : Function.update (![29,23,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 8 26 = ![29,23,19,3,4,5,6,7,26,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_185

theorem node570_187 : Proves book570 ![29,1,19,3,4,5,6,7,20,14,12] := by
  refine divide (g := {3,4,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 3 23 = ![29,1,19,23,4,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_181
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 4 23 = ![29,1,19,3,23,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_182
  · have he : Function.update (![29,1,19,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 1 23 = ![29,23,19,3,4,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_186

theorem node570_188 : Proves book570 ![29,1,11,3,4,5,6,7,20,14,12] := by
  refine divide (g := {4,3,2}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 4 19 = ![29,1,11,3,19,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_179
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 3 19 = ![29,1,11,19,4,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_180
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,14,12] : Fin 11 → Fin 39) 2 19 = ![29,1,19,3,4,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_187

theorem node570_189 : Proves book570 ![29,1,11,3,4,5,6,7,20,9,12] := by
  refine divide (g := {10,9}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,12] : Fin 11 → Fin 39) 10 14 = ![29,1,11,3,4,5,6,7,20,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_178
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,12] : Fin 11 → Fin 39) 9 14 = ![29,1,11,3,4,5,6,7,20,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_188

theorem node570_190 : Proves book570 ![29,1,11,3,4,5,6,7,20,9,10] := by
  refine divide (g := {2,10}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 2 12 = ![29,1,12,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_143
  · have he : Function.update (![29,1,11,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 10 12 = ![29,1,11,3,4,5,6,7,20,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_189

def factor570_114 : List (Row 7) :=
  [(1,![6334,7726,-4466,2191,662,579,3373]),
    (1,![2303,-1934,6835,-1584,5899,-1743,9328]),
    (1,![-7385,6044,-5770,-9626,8045,-9828,-1255])]

theorem node570_191 : Proves book570 ![28,1,11,3,19,5,6,7,20,9,36] :=
  terminal (l := factor570_114) (by decide +kernel)

def factor570_115 : List (Row 7) :=
  [(1,![6334,7726,-4466,2191,662,579,3372]),
    (1,![2303,-1934,6835,-1584,5899,-1743,9328]),
    (1,![-7385,6044,-5770,-9626,8045,-9828,-1255])]

theorem node570_192 : Proves book570 ![28,1,19,3,34,5,6,7,20,9,36] :=
  terminal (l := factor570_115) (by decide +kernel)

def factor570_116 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![4839,8401,-2901,438,689,956,1176]),
    (1,![2692,370,8140,-6902,8983,-1513,4900]),
    (1,![-8325,5408,-5029,-7220,4334,-9836,-8635])]

theorem node570_193 : Proves book570 ![34,1,19,3,4,22,6,7,20,9,36] :=
  terminal (l := factor570_116) (by decide +kernel)

def factor570_117 : List (Row 7) :=
  [(1,![114,256,2082,-1483,288,2001,-1693]),
    (1,![4370,5969,-5,-815,2738,673,3166]),
    (1,![2228,-7752,9695,1301,3161,-822,9330]),
    (1,![-8711,2043,1276,-9767,9077,-9738,-118])]

theorem node570_194 : Proves book570 ![34,1,19,3,4,5,6,7,20,22,36] :=
  terminal (l := factor570_117) (by decide +kernel)

def factor570_118 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![2168,3530,-3527,2242,998,-2505,4190]),
    (1,![3750,6261,3626,-3206,2554,3847,-755]),
    (1,![2255,-6245,8555,-37,5226,-1840,8971]),
    (1,![-8724,3052,-1089,-9201,8070,-8689,-1167])]

theorem node570_195 : Proves book570 ![34,1,19,3,4,5,6,7,22,9,36] :=
  terminal (l := factor570_118) (by decide +kernel)

theorem node570_196 : Proves book570 ![34,1,19,3,4,5,6,7,20,9,36] := by
  refine divide (g := {5,9,8}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 5 22 = ![34,1,19,3,4,22,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_193
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 9 22 = ![34,1,19,3,4,5,6,7,20,22,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_194
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 8 22 = ![34,1,19,3,4,5,6,7,22,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_195

def factor570_119 : List (Row 7) :=
  [(1,![0,0,-1,0,0,1,0]),
    (1,![-780,-1838,-1204,1729,-567,-1730,1451]),
    (1,![-4482,-7463,2360,-1780,-2644,1996,-6432]),
    (1,![-3002,6194,-9597,1787,-4963,-1437,-7515]),
    (1,![-8382,1590,-918,-9519,8247,-9535,-56])]

theorem node570_197 : Proves book570 ![28,1,19,34,4,5,6,7,20,9,36] :=
  terminal (l := factor570_119) (by decide +kernel)

theorem node570_198 : Proves book570 ![28,1,19,3,4,5,6,7,20,9,36] := by
  refine divide (g := {4,0,3}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 4 34 = ![28,1,19,3,34,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_192
  · have he : Function.update (![28,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 0 34 = ![34,1,19,3,4,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_196
  · have he : Function.update (![28,1,19,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 3 34 = ![28,1,19,34,4,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_197

def factor570_120 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![-780,-1838,-1204,1729,-567,-1730,1451]),
    (1,![-4482,-7463,2360,-1780,-2644,1996,-6432]),
    (1,![-3002,6194,-9597,1787,-4963,-1437,-7515]),
    (1,![-8382,1590,-918,-9519,8247,-9535,-56])]

theorem node570_199 : Proves book570 ![28,1,11,19,4,5,6,7,20,9,36] :=
  terminal (l := factor570_120) (by decide +kernel)

theorem node570_200 : Proves book570 ![28,1,11,3,4,5,6,7,20,9,36] := by
  refine divide (g := {4,2,3}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 4 19 = ![28,1,11,3,19,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_191
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 2 19 = ![28,1,19,3,4,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_198
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,36] : Fin 11 → Fin 39) 3 19 = ![28,1,11,19,4,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_199

def factor570_121 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,0]),
    (1,![-3722,-7025,7080,-3006,2662,-1272,1829]),
    (1,![-6329,-3971,-2838,-275,-5207,296,-9818]),
    (1,![-6786,5902,-6463,-9532,8109,-9912,-477])]

theorem node570_201 : Proves book570 ![28,36,11,3,19,5,6,7,20,9,30] :=
  terminal (l := factor570_121) (by decide +kernel)

def factor570_122 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-840,-2767,-1775,2848,-673,-2691,2577]),
    (1,![3542,9219,-4333,1405,2297,-2414,4594]),
    (1,![-4675,2703,-8830,897,-5284,-1361,-8498]),
    (1,![-8053,-59,-236,-9438,8143,-9222,74])]

theorem node570_202 : Proves book570 ![28,36,11,19,4,5,6,7,20,9,30] :=
  terminal (l := factor570_122) (by decide +kernel)

def factor570_123 : List (Row 7) :=
  [(1,![0,1,1,-1,0,1,-1]),
    (1,![-3722,-7025,7080,-3006,2662,-1272,1829]),
    (1,![-6329,-3971,-2837,-275,-5207,296,-9818]),
    (1,![-6786,5902,-6464,-9531,8109,-9912,-477])]

theorem node570_203 : Proves book570 ![28,36,19,3,34,5,6,7,20,9,30] :=
  terminal (l := factor570_123) (by decide +kernel)

def factor570_124 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-840,-2767,-1775,2848,-673,-2691,2577]),
    (1,![3542,9219,-4333,1405,2297,-2414,4594]),
    (1,![-4675,2703,-8830,897,-5284,-1361,-8498]),
    (1,![-8053,-59,-236,-9438,8143,-9222,74])]

theorem node570_204 : Proves book570 ![28,36,19,34,4,5,6,7,20,9,30] :=
  terminal (l := factor570_124) (by decide +kernel)

def factor570_125 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![-671,199,-1015,-62,-265,2343,-962]),
    (1,![-4507,-9109,6073,-402,-576,1844,-470]),
    (1,![-2123,3853,4070,-9795,9848,864,-2002]),
    (1,![-8642,-1453,-6744,-1964,-1605,-9504,-9737])]

theorem node570_205 : Proves book570 ![34,36,19,3,4,38,6,7,20,9,30] :=
  terminal (l := factor570_125) (by decide +kernel)

def factor570_126 : List (Row 7) :=
  [(1,![-1722,-3719,4864,-2223,-1002,2746,-3634]),
    (1,![3346,8983,2371,-4532,2710,4268,-2356]),
    (1,![-4427,2303,-8405,-874,-5212,700,-9009]),
    (1,![-8136,353,-193,-8586,8028,-8586,-211])]

theorem node570_206 : Proves book570 ![34,36,19,3,4,5,6,7,38,9,30] :=
  terminal (l := factor570_126) (by decide +kernel)

def factor570_127 : List (Row 7) :=
  [(1,![-671,199,-1015,-62,-265,2343,-962]),
    (1,![-4507,-9109,6073,-402,-576,1844,-470]),
    (1,![-2123,3853,4070,-9795,9848,864,-2002]),
    (1,![-8642,-1454,-6744,-1964,-1605,-9504,-9737])]

theorem node570_207 : Proves book570 ![38,36,19,3,4,27,6,7,20,9,30] :=
  terminal (l := factor570_127) (by decide +kernel)

def factor570_128 : List (Row 7) :=
  [(1,![-1722,-3719,4864,-2223,-1002,2746,-3634]),
    (1,![3346,8983,2371,-4532,2710,4268,-2356]),
    (1,![-4427,2303,-8405,-874,-5212,700,-9009]),
    (1,![-8136,352,-193,-8586,8028,-8586,-211])]

theorem node570_208 : Proves book570 ![38,36,19,3,4,5,6,7,27,9,30] :=
  terminal (l := factor570_128) (by decide +kernel)

def factor570_129 : List (Row 7) :=
  [(1,![-684,-27,-719,-91,-212,1999,-841]),
    (1,![-3823,-8900,6683,-411,-271,1053,296]),
    (1,![-1790,4067,4143,-9726,9899,819,-1716]),
    (1,![-9037,-2051,-6133,-2277,-1359,-9705,-9809])]

theorem node570_209 : Proves book570 ![38,36,27,3,4,37,6,7,20,9,30] :=
  terminal (l := factor570_129) (by decide +kernel)

def factor570_130 : List (Row 7) :=
  [(1,![3884,7941,1366,-2325,2024,3152,261]),
    (1,![2165,-4125,9024,-3402,8183,-4696,9002]),
    (1,![-8955,4460,-4082,-9109,5377,-8245,-4342])]

theorem node570_210 : Proves book570 ![38,36,27,3,4,5,6,7,20,9,37] :=
  terminal (l := factor570_130) (by decide +kernel)

def factor570_131 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-536,-1276,1493,-534,-402,703,-930]),
    (1,![1665,9756,2927,-6517,2990,4297,-3952]),
    (1,![-4316,956,-9269,-186,-6924,1988,-9095]),
    (1,![-8847,-1495,-1802,-7561,6551,-8778,-873])]

theorem node570_211 : Proves book570 ![38,36,27,3,4,5,6,7,37,9,30] :=
  terminal (l := factor570_131) (by decide +kernel)

theorem node570_212 : Proves book570 ![38,36,27,3,4,5,6,7,20,9,30] := by
  refine divide (g := {5,10,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![38,36,27,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 5 37 = ![38,36,27,3,4,37,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_209
  · have he : Function.update (![38,36,27,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 10 37 = ![38,36,27,3,4,5,6,7,20,9,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_210
  · have he : Function.update (![38,36,27,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 8 37 = ![38,36,27,3,4,5,6,7,37,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_211

end

end QubitSettings.Seven.Census.Thirteen.Loss
