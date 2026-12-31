import QubitMeasurements.Seven.LossData59B

/-! Coefficient subdivision for 59B, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor59B_0 : List (Row 7) :=
  [(1,![5367,-8603,4108,-5063,-4238,5124,-1472]),
    (1,![97,-113,7495,-8092,7500,-8097,-10]),
    (1,![-8436,-5095,-5189,-2978,5077,2857,-9890])]

theorem node59B_0 : Proves bank59B ![1,29,3,4,5,6,7,8,10,28,12] :=
  terminal (l := factor59B_0) (by decide +kernel)

def factor59B_1 : List (Row 7) :=
  [(1,![1,0,-1,0,0,0,0]),
    (1,![-2471,-2750,919,2066,-630,-2721,1485]),
    (1,![1596,-8404,3605,-6324,-980,2021,-3055]),
    (1,![-427,4174,4433,-7445,7065,-9367,473]),
    (1,![-9547,-2090,-8155,-547,6979,869,-9393])]

theorem node59B_1 : Proves bank59B ![1,29,3,4,5,6,28,8,10,11,12] :=
  terminal (l := factor59B_1) (by decide +kernel)

theorem node59B_2 : Proves bank59B ![1,29,3,4,5,6,7,8,10,11,12] := by
  refine divide (g := {9,6}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,29,3,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 9 28 = ![1,29,3,4,5,6,7,8,10,28,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_0
  · have he : Function.update (![1,29,3,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 6 28 = ![1,29,3,4,5,6,28,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_1

def factor59B_2 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-5198,8701,-4050,5089,4196,-5154,1592]),
    (1,![105,-125,7453,-8106,7457,-8110,-12]),
    (1,![8541,4925,5294,2895,-5174,-2765,9872])]

theorem node59B_3 : Proves bank59B ![1,31,3,4,5,6,7,8,10,28,29] :=
  terminal (l := factor59B_2) (by decide +kernel)

def factor59B_3 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-3102,-3329,1232,2353,-751,-3317,2213]),
    (1,![1846,-7970,3452,-5640,-1198,2068,-2636]),
    (1,![-1632,3717,4013,-7888,8462,-8991,-1147]),
    (1,![-9181,-3402,-8393,650,5136,1966,-9318])]

theorem node59B_4 : Proves bank59B ![1,31,3,4,5,6,28,8,10,11,29] :=
  terminal (l := factor59B_3) (by decide +kernel)

theorem node59B_5 : Proves bank59B ![1,31,3,4,5,6,7,8,10,11,29] := by
  refine divide (g := {9,6}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,31,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 9 28 = ![1,31,3,4,5,6,7,8,10,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_3
  · have he : Function.update (![1,31,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 6 28 = ![1,31,3,4,5,6,28,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_4

def factor59B_4 : List (Row 7) :=
  [(1,![-2716,2775,-1195,4540,730,-3510,3443]),
    (1,![-3397,-7852,3934,-171,-1887,-3277,2300]),
    (1,![-8472,-1711,-4913,-2335,7270,-3229,-8763]),
    (1,![-3048,-5263,-7678,8596,-6561,8155,-2460])]

theorem node59B_6 : Proves bank59B ![1,13,3,4,5,6,28,8,31,11,29] :=
  terminal (l := factor59B_4) (by decide +kernel)

def factor59B_5 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-4924,8878,-4471,5639,3353,-4078,1619]),
    (1,![8700,4422,4849,3026,-4620,-1894,9859]),
    (1,![-213,1269,7516,-7684,8210,-8931,412])]

theorem node59B_7 : Proves bank59B ![1,18,3,4,5,6,7,8,31,28,29] :=
  terminal (l := factor59B_5) (by decide +kernel)

def factor59B_6 : List (Row 7) :=
  [(1,![6324,7401,4341,-2406,3627,-4530,4362]),
    (1,![-6152,5675,-7892,6039,4251,-6327,369]),
    (1,![-4706,-3605,4344,-7598,8293,-6280,-8990])]

theorem node59B_8 : Proves bank59B ![1,17,3,4,5,21,7,20,31,28,29] :=
  terminal (l := factor59B_6) (by decide +kernel)

def factor59B_7 : List (Row 7) :=
  [(1,![-4930,-1118,956,1537,-480,-3129,2683]),
    (1,![-2608,7720,-5719,2724,5675,-2453,-2945]),
    (1,![-6205,-5379,755,-6857,4202,457,-8699]),
    (1,![-5511,-3194,-8112,6572,-7063,9163,-2907])]

theorem node59B_9 : Proves bank59B ![1,17,3,4,5,6,7,21,31,28,29] :=
  terminal (l := factor59B_7) (by decide +kernel)

theorem node59B_10 : Proves bank59B ![1,17,3,4,5,6,7,20,31,28,29] := by
  refine divide (g := {5,7}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,4,5,6,7,20,31,28,29] : Fin 11 → Fin 34) 5 21 = ![1,17,3,4,5,21,7,20,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_8
  · have he : Function.update (![1,17,3,4,5,6,7,20,31,28,29] : Fin 11 → Fin 34) 7 21 = ![1,17,3,4,5,6,7,21,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_9

def factor59B_8 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![4816,7036,4297,-2309,3064,-3732,3617]),
    (1,![-3382,7070,-8870,9156,-19,-2341,4734]),
    (1,![-8084,707,-1687,-3290,9518,-8977,-8031])]

theorem node59B_11 : Proves bank59B ![1,17,3,20,5,21,7,18,31,28,29] :=
  terminal (l := factor59B_8) (by decide +kernel)

def factor59B_9 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-6046,-3700,1754,1134,-1524,-2478,2923]),
    (1,![5643,-7945,5246,-4274,-4785,3823,874]),
    (1,![-5316,-4448,-2117,-5059,3543,2450,-9470]),
    (1,![-1824,-1842,-8057,7405,-7888,8557,-1003])]

theorem node59B_12 : Proves bank59B ![1,17,3,21,5,6,7,18,31,28,29] :=
  terminal (l := factor59B_9) (by decide +kernel)

theorem node59B_13 : Proves bank59B ![1,17,3,20,5,6,7,18,31,28,29] := by
  refine divide (g := {5,3}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,20,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 5 21 = ![1,17,3,20,5,21,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_11
  · have he : Function.update (![1,17,3,20,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 3 21 = ![1,17,3,21,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_12

theorem node59B_14 : Proves bank59B ![1,17,3,4,5,6,7,18,31,28,29] := by
  refine divide (g := {7,3}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,4,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 7 20 = ![1,17,3,4,5,6,7,20,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_10
  · have he : Function.update (![1,17,3,4,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 3 20 = ![1,17,3,20,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_13

theorem node59B_15 : Proves bank59B ![1,17,3,4,5,6,7,8,31,28,29] := by
  refine divide (g := {1,7}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 1 18 = ![1,18,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_7
  · have he : Function.update (![1,17,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 7 18 = ![1,17,3,4,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_14

def factor59B_10 : List (Row 7) :=
  [(1,![-6,6,-5,9,3,-9,6]),
    (1,![-5100,-6730,4725,-1306,-1191,-5143,1272]),
    (1,![-5579,-173,-4826,-3107,5936,-1675,-9761]),
    (1,![-6547,-7393,-7374,9414,-7958,8410,-1761])]

theorem node59B_16 : Proves bank59B ![17,13,3,4,5,6,32,20,31,28,29] :=
  terminal (l := factor59B_10) (by decide +kernel)

def factor59B_11 : List (Row 7) :=
  [(1,![4415,7940,2971,-2173,4469,-3446,2651]),
    (1,![-5289,5136,-9469,8327,2039,-4085,2120]),
    (1,![-7247,-3252,1223,-5091,8710,-8451,-9406])]

theorem node59B_17 : Proves bank59B ![17,13,3,4,5,21,7,20,32,28,29] :=
  terminal (l := factor59B_11) (by decide +kernel)

def factor59B_12 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-7975,-4061,1669,-1335,2709,-5439,-1254]),
    (1,![-3335,6341,-8251,9627,4738,-2047,-1442]),
    (1,![-5025,-6579,-5396,2351,-8379,8137,-9815])]

theorem node59B_18 : Proves bank59B ![17,13,23,4,5,6,7,21,32,28,29] :=
  terminal (l := factor59B_12) (by decide +kernel)

def factor59B_13 : List (Row 7) :=
  [(1,![686,1136,1131,1566,-1070,-1587,4626]),
    (1,![1156,258,686,-5585,5468,73,-7939]),
    (1,![-6698,-3559,-3689,2987,-1976,972,-2134]),
    (1,![-3094,-5899,3616,-1677,-1744,-2007,2254]),
    (1,![-2137,-2515,-6396,5215,-6571,7330,-2408]),
    (1,![2882,6301,-5314,4919,-1217,3390,318]),
    (1,![-5556,2266,-1554,1794,4164,-5222,177])]

theorem node59B_19 : Proves bank59B ![17,13,3,33,5,6,7,23,32,28,29] :=
  terminal (l := factor59B_13) (by decide +kernel)

def factor59B_14 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3800,3800,-2873,2873,3652,-3652,0]),
    (1,![630,630,-2659,-2659,3271,3271,-9740]),
    (1,![-9141,-9141,-115,-115,-1704,-1704,-2265]),
    (1,![-1258,1258,-9200,9200,-8547,8547,0])]

theorem node59B_20 : Proves bank59B ![27,13,3,24,5,6,7,23,33,28,29] :=
  terminal (l := factor59B_14) (by decide +kernel)

def factor59B_15 : List (Row 7) :=
  [(1,![-1820,-1198,3656,-1046,1245,-4789,4003]),
    (1,![1777,-1834,-36,-2227,-623,3191,-3782]),
    (1,![3595,1740,-4958,4678,-5885,7429,51]),
    (1,![804,1079,-1486,-1595,2206,1513,-4882]),
    (1,![2563,8176,-2150,-146,6297,-2021,-2631]),
    (1,![7051,4741,2819,45,-396,-652,5858]),
    (1,![-4865,1293,-6874,8336,-4330,2209,2142])]

theorem node59B_21 : Proves bank59B ![17,13,3,27,5,6,7,23,33,28,29] :=
  terminal (l := factor59B_15) (by decide +kernel)

theorem node59B_22 : Proves bank59B ![17,13,3,24,5,6,7,23,33,28,29] := by
  refine divide (g := {0,3}) (t := 27) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,24,5,6,7,23,33,28,29] : Fin 11 → Fin 34) 0 27 = ![27,13,3,24,5,6,7,23,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_20
  · have he : Function.update (![17,13,3,24,5,6,7,23,33,28,29] : Fin 11 → Fin 34) 3 27 = ![17,13,3,27,5,6,7,23,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_21

def factor59B_16 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![6846,2290,-1259,681,-1872,5005,106]),
    (1,![-2926,5185,-9222,9966,2750,-975,-1981]),
    (1,![-6675,-8238,-3656,438,-9430,8602,-9801])]

theorem node59B_23 : Proves bank59B ![19,13,22,4,5,6,7,24,33,28,29] :=
  terminal (l := factor59B_16) (by decide +kernel)

def factor59B_17 : List (Row 7) :=
  [(1,![0,0,0,0,1,1,0]),
    (1,![-1901,1783,-1519,1782,1932,-2392,617]),
    (1,![71,-1342,2761,1658,-3998,-2350,9516]),
    (1,![-9626,-9605,114,-100,-2587,-2522,-3007]),
    (1,![-1928,1661,-9489,9698,-8578,9076,-50])]

theorem node59B_24 : Proves bank59B ![22,13,3,4,5,6,7,24,33,28,29] :=
  terminal (l := factor59B_17) (by decide +kernel)

theorem node59B_25 : Proves bank59B ![19,13,3,4,5,6,7,24,33,28,29] := by
  refine divide (g := {2,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![19,13,3,4,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 2 22 = ![19,13,22,4,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_23
  · have he : Function.update (![19,13,3,4,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 0 22 = ![22,13,3,4,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_24

def factor59B_18 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![6846,2290,-1259,681,-1872,5005,106]),
    (1,![-2926,5185,-9222,9966,2750,-975,-1981]),
    (1,![-6675,-8238,-3656,438,-9430,8602,-9801])]

theorem node59B_26 : Proves bank59B ![17,13,22,19,5,6,7,24,33,28,29] :=
  terminal (l := factor59B_18) (by decide +kernel)

def factor59B_19 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-3147,2504,-2395,2188,2968,-3041,-354]),
    (1,![-859,-459,2289,2520,-2956,-3488,9647]),
    (1,![-9106,-9651,1003,-1107,-2211,-1967,-2608]),
    (1,![-2536,598,-9381,9361,-8806,8643,10])]

theorem node59B_27 : Proves bank59B ![27,13,3,22,5,6,7,24,33,28,29] :=
  terminal (l := factor59B_19) (by decide +kernel)

def factor59B_20 : List (Row 7) :=
  [(1,![-4838,2469,-2882,2425,3499,-3889,-796]),
    (1,![577,1470,2153,3277,-2467,-3596,9965]),
    (1,![-8036,-9548,3120,-1677,-3015,-2180,218]),
    (1,![-3415,-754,-8792,8975,-8518,8196,106])]

theorem node59B_28 : Proves bank59B ![17,13,3,22,5,6,7,27,33,28,29] :=
  terminal (l := factor59B_20) (by decide +kernel)

theorem node59B_29 : Proves bank59B ![17,13,3,22,5,6,7,24,33,28,29] := by
  refine divide (g := {0,7}) (t := 27) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,22,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 0 27 = ![27,13,3,22,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_27
  · have he : Function.update (![17,13,3,22,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 7 27 = ![17,13,3,22,5,6,7,27,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_28

end

end QubitSettings.Seven.Census.Thirteen.Loss
