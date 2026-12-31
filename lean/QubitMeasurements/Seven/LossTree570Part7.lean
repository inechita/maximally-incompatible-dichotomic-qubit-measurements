import QubitMeasurements.Seven.LossTree570Part6

/-! Coefficient subdivision for 570, part 7. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_213 : Proves book570 ![38,36,19,3,4,5,6,7,20,9,30] := by
  refine divide (g := {5,8,2}) (t := 27) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![38,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 5 27 = ![38,36,19,3,4,27,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_207
  · have he : Function.update (![38,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 8 27 = ![38,36,19,3,4,5,6,7,27,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_208
  · have he : Function.update (![38,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 2 27 = ![38,36,27,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_212

theorem node570_214 : Proves book570 ![34,36,19,3,4,5,6,7,20,9,30] := by
  refine divide (g := {5,8,0}) (t := 38) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 5 38 = ![34,36,19,3,4,38,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_205
  · have he : Function.update (![34,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 8 38 = ![34,36,19,3,4,5,6,7,38,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_206
  · have he : Function.update (![34,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 0 38 = ![38,36,19,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_213

theorem node570_215 : Proves book570 ![28,36,19,3,4,5,6,7,20,9,30] := by
  refine divide (g := {4,3,0}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 4 34 = ![28,36,19,3,34,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_203
  · have he : Function.update (![28,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 3 34 = ![28,36,19,34,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_204
  · have he : Function.update (![28,36,19,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 0 34 = ![34,36,19,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_214

theorem node570_216 : Proves book570 ![28,36,11,3,4,5,6,7,20,9,30] := by
  refine divide (g := {4,3,2}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,36,11,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 4 19 = ![28,36,11,3,19,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_201
  · have he : Function.update (![28,36,11,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 3 19 = ![28,36,11,19,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_202
  · have he : Function.update (![28,36,11,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 2 19 = ![28,36,19,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_215

theorem node570_217 : Proves book570 ![28,1,11,3,4,5,6,7,20,9,30] := by
  refine divide (g := {10,1}) (t := 36) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 10 36 = ![28,1,11,3,4,5,6,7,20,9,36] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_200
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,30] : Fin 11 → Fin 39) 1 36 = ![28,36,11,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_216

def factor570_132 : List (Row 7) :=
  [(1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_218 : Proves book570 ![28,1,11,3,34,5,6,7,20,30,29] :=
  terminal (l := factor570_132) (by decide +kernel)

def factor570_133 : List (Row 7) :=
  [(1,![0,0,-1,0,0,1,0]),
    (1,![-396,-1043,-1205,1577,-404,-1597,1374]),
    (1,![4010,8922,-3243,-354,3425,-1701,4522]),
    (1,![-4254,4096,-9262,-559,-3795,-1796,-8797]),
    (1,![-8101,-1577,1485,-9851,8583,-9555,495])]

theorem node570_219 : Proves book570 ![28,1,11,34,4,5,6,7,20,30,29] :=
  terminal (l := factor570_133) (by decide +kernel)

def factor570_134 : List (Row 7) :=
  [(1,![0,0,1,-1,0,1,-1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_220 : Proves book570 ![34,1,11,3,19,5,6,7,20,30,29] :=
  terminal (l := factor570_134) (by decide +kernel)

def factor570_135 : List (Row 7) :=
  [(1,![-396,-1044,-1205,1577,-404,-1597,1374]),
    (1,![4010,8922,-3243,-354,3425,-1701,4522]),
    (1,![-4254,4096,-9262,-559,-3795,-1796,-8797]),
    (1,![-8101,-1577,1485,-9851,8583,-9555,495])]

theorem node570_221 : Proves book570 ![34,1,11,19,4,5,6,7,20,30,29] :=
  terminal (l := factor570_135) (by decide +kernel)

def factor570_136 : List (Row 7) :=
  [(1,![-396,-1043,-1205,1577,-404,-1597,1374]),
    (1,![4010,8922,-3243,-354,3425,-1701,4522]),
    (1,![-4254,4096,-9262,-559,-3795,-1796,-8797]),
    (1,![-8101,-1577,1485,-9851,8583,-9555,495])]

theorem node570_222 : Proves book570 ![34,1,19,23,4,5,6,7,20,30,29] :=
  terminal (l := factor570_136) (by decide +kernel)

def factor570_137 : List (Row 7) :=
  [(1,![0,0,1,-1,0,1,-1]),
    (1,![-6112,-9025,3509,263,-3284,-402,-4569]),
    (1,![1860,-3861,9037,-302,4619,-1125,8841]),
    (1,![-7691,1898,-2447,-9990,8236,-9926,-960])]

theorem node570_223 : Proves book570 ![34,1,19,3,23,5,6,7,20,30,29] :=
  terminal (l := factor570_137) (by decide +kernel)

def factor570_138 : List (Row 7) :=
  [(1,![-1304,-904,-269,-213,-259,3039,-1101]),
    (1,![-1558,-7984,8118,-176,410,-1351,2625]),
    (1,![-1227,4547,4097,-9591,9950,892,-1305]),
    (1,![-9712,-3837,-4147,-2810,-850,-9386,-9495])]

theorem node570_224 : Proves book570 ![34,23,19,3,4,37,6,7,20,30,29] :=
  terminal (l := factor570_138) (by decide +kernel)

def factor570_139 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-293,-58,4893,-2766,-334,3795,-3260]),
    (1,![948,8156,-5642,-4264,1708,1666,-3316]),
    (1,![-7303,-5650,-5998,-340,-5536,-1214,-8805]),
    (1,![-6755,-1229,2865,-8603,8141,-9017,896])]

theorem node570_225 : Proves book570 ![34,23,19,3,4,5,6,7,20,37,29] :=
  terminal (l := factor570_139) (by decide +kernel)

def factor570_140 : List (Row 7) :=
  [(1,![857,1937,-6062,2422,776,-3528,3337]),
    (1,![-993,-8450,3213,4934,-1394,-3072,4492]),
    (1,![-6629,-4803,-7110,305,-6000,-969,-8276]),
    (1,![-7368,-1317,1531,-8346,7837,-8783,390])]

theorem node570_226 : Proves book570 ![34,23,19,3,4,5,6,7,37,30,29] :=
  terminal (l := factor570_140) (by decide +kernel)

theorem node570_227 : Proves book570 ![34,23,19,3,4,5,6,7,20,30,29] := by
  refine divide (g := {5,9,8}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,23,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 5 37 = ![34,23,19,3,4,37,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_224
  · have he : Function.update (![34,23,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 9 37 = ![34,23,19,3,4,5,6,7,20,37,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_225
  · have he : Function.update (![34,23,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 8 37 = ![34,23,19,3,4,5,6,7,37,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_226

theorem node570_228 : Proves book570 ![34,1,19,3,4,5,6,7,20,30,29] := by
  refine divide (g := {3,4,1}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 3 23 = ![34,1,19,23,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_222
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 4 23 = ![34,1,19,3,23,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_223
  · have he : Function.update (![34,1,19,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 1 23 = ![34,23,19,3,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_227

theorem node570_229 : Proves book570 ![34,1,11,3,4,5,6,7,20,30,29] := by
  refine divide (g := {4,3,2}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 4 19 = ![34,1,11,3,19,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_220
  · have he : Function.update (![34,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 3 19 = ![34,1,11,19,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_221
  · have he : Function.update (![34,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 2 19 = ![34,1,19,3,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_228

theorem node570_230 : Proves book570 ![28,1,11,3,4,5,6,7,20,30,29] := by
  refine divide (g := {4,3,0}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 4 34 = ![28,1,11,3,34,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_218
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 3 34 = ![28,1,11,34,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_219
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,30,29] : Fin 11 → Fin 39) 0 34 = ![34,1,11,3,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_229

theorem node570_231 : Proves book570 ![28,1,11,3,4,5,6,7,20,9,29] := by
  refine divide (g := {10,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,29] : Fin 11 → Fin 39) 10 30 = ![28,1,11,3,4,5,6,7,20,9,30] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_217
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,29] : Fin 11 → Fin 39) 9 30 = ![28,1,11,3,4,5,6,7,20,30,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_230

theorem node570_232 : Proves book570 ![28,1,11,3,4,5,6,7,20,9,10] := by
  refine divide (g := {0,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 0 29 = ![29,1,11,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_190
  · have he : Function.update (![28,1,11,3,4,5,6,7,20,9,10] : Fin 11 → Fin 39) 10 29 = ![28,1,11,3,4,5,6,7,20,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_231

theorem node570_233 : Proves book570 ![28,1,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 1 20 = ![28,20,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_111
  · have he : Function.update (![28,1,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 8 20 = ![28,1,11,3,4,5,6,7,20,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_232

theorem node570_234 : Proves book570 ![28,1,2,3,4,5,6,7,8,9,10] := by
  refine divide (g := {9,2}) (t := 11) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 9 11 = ![28,1,2,3,4,5,6,7,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_84
  · have he : Function.update (![28,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 2 11 = ![28,1,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_233

theorem node570_235 : Proves book570 ![0,1,2,3,4,5,6,7,8,9,10] := by
  refine divide (g := {10,0}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 10 28 = ![0,1,2,3,4,5,6,7,8,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_26
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 0 28 = ![28,1,2,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_234

end

end QubitSettings.Seven.Census.Thirteen.Loss
