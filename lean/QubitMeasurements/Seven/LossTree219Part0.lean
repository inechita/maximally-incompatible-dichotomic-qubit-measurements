import QubitMeasurements.Seven.LossData219

/-! Coefficient subdivision for 219, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor219_0 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![-2818,1654,3455,561,3244,-9706,4634]),
    (1,![-8691,-7810,-4928,8922,-1122,-1541,-2344]),
    (1,![-4061,6019,-7984,-4478,9390,-1837,-8543])]

theorem node219_0 : Proves bank219 ![14,13,3,4,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_0) (by decide +kernel)

def factor219_1 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-1165,2642,3658,-2310,4090,-8364,3479]),
    (1,![-9773,-6791,-5036,8119,1847,-5371,-2514]),
    (1,![-1758,6846,-7824,-5359,8934,1079,-9030])]

theorem node219_1 : Proves bank219 ![1,13,3,14,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_1) (by decide +kernel)

theorem node219_2 : Proves bank219 ![1,13,3,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {0,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,13,3,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 0 14 = ![14,13,3,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_0
  · have he : Function.update (![1,13,3,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 14 = ![1,13,3,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_1

def factor219_2 : List (Row 7) :=
  [(1,![-1385,2282,3161,-1900,4079,-8755,3230]),
    (1,![-9899,-6256,-6160,7477,2157,-4488,-4286]),
    (1,![-250,7458,-7213,-6360,8870,1780,-8435])]

theorem node219_3 : Proves bank219 ![1,15,13,14,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_2) (by decide +kernel)

def factor219_3 : List (Row 7) :=
  [(1,![1364,-2370,-1927,1432,-4467,8640,-2421]),
    (1,![-8140,-1960,-9126,4475,4241,-1886,-7309]),
    (1,![-5643,-9513,3600,8825,-7876,-4663,6377])]

theorem node219_4 : Proves bank219 ![1,2,13,14,5,6,7,8,9,10,11,15] :=
  terminal (l := factor219_3) (by decide +kernel)

theorem node219_5 : Proves bank219 ![1,2,13,14,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,13,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 15 = ![1,15,13,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_3
  · have he : Function.update (![1,2,13,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![1,2,13,14,5,6,7,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_4

def factor219_4 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-3164,1093,2839,1028,3040,-9842,4142]),
    (1,![-8956,-7642,-5633,8490,-1139,-609,-3681]),
    (1,![-3122,6353,-7757,-5179,9456,-1651,-8322])]

theorem node219_6 : Proves bank219 ![14,18,13,4,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_4) (by decide +kernel)

def factor219_5 : List (Row 7) :=
  [(1,![3814,-1294,-1062,-1465,-3381,9934,-3156]),
    (1,![-8288,-2516,-9306,4371,2413,895,-7650]),
    (1,![-4091,-9589,3498,8872,-9094,690,5611])]

theorem node219_7 : Proves bank219 ![14,2,13,4,5,6,7,8,9,18,11,12] :=
  terminal (l := factor219_5) (by decide +kernel)

theorem node219_8 : Proves bank219 ![14,2,13,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,2,13,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 18 = ![14,18,13,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_6
  · have he : Function.update (![14,2,13,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 9 18 = ![14,2,13,4,5,6,7,8,9,18,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_7

theorem node219_9 : Proves bank219 ![1,2,13,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {3,0}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,13,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 14 = ![1,2,13,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_5
  · have he : Function.update (![1,2,13,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 0 14 = ![14,2,13,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_8

theorem node219_10 : Proves bank219 ![1,2,3,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,2}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 13 = ![1,13,3,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_2
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![1,2,13,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_9

def factor219_6 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![2283,0,-1226,0,-2283,9986,-1226]),
    (1,![-6383,0,-9923,0,6383,482,-9923]),
    (1,![-7349,-9998,0,9998,-7349,0,0])]

theorem node219_11 : Proves bank219 ![0,16,15,14,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_6) (by decide +kernel)

def factor219_7 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![1533,-607,-1692,1417,-3051,9557,-1142]),
    (1,![-6594,-336,-9837,487,6641,157,-9919]),
    (1,![-7357,-9974,579,9885,-6822,-2932,525])]

theorem node219_12 : Proves bank219 ![0,1,15,14,5,6,7,8,9,10,11,16] :=
  terminal (l := factor219_7) (by decide +kernel)

theorem node219_13 : Proves bank219 ![0,1,15,14,5,6,7,8,9,10,11,12] := by
  refine divide (g := {1,11}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 16 = ![0,16,15,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_11
  · have he : Function.update (![0,1,15,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 11 16 = ![0,1,15,14,5,6,7,8,9,10,11,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_12

def factor219_8 : List (Row 7) :=
  [(1,![1488,-573,-1405,1332,-2968,9552,-842]),
    (1,![-6342,-423,-9880,577,6194,477,-9947]),
    (1,![-7585,-9973,612,9892,-7266,-2913,561])]

theorem node219_14 : Proves bank219 ![0,1,2,14,5,6,7,8,9,10,11,15] :=
  terminal (l := factor219_8) (by decide +kernel)

theorem node219_15 : Proves bank219 ![0,1,2,14,5,6,7,8,9,10,11,12] := by
  refine divide (g := {2,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 15 = ![0,1,15,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_13
  · have he : Function.update (![0,1,2,14,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![0,1,2,14,5,6,7,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_14

def factor219_9 : List (Row 7) :=
  [(1,![1,1,-1,1,0,0,1]),
    (1,![2283,0,-1226,0,-2283,9986,-1226]),
    (1,![-6383,0,-9923,0,6383,482,-9923]),
    (1,![-7349,-9998,0,9998,-7349,0,0])]

theorem node219_16 : Proves bank219 ![0,14,18,17,5,6,7,8,9,10,11,12] :=
  terminal (l := factor219_9) (by decide +kernel)

def factor219_10 : List (Row 7) :=
  [(1,![3051,607,-1142,-1418,-1533,9557,-1693]),
    (1,![-6641,335,-9919,-487,6594,157,-9837]),
    (1,![-6822,-9974,-525,9885,-7357,2932,-579])]

theorem node219_17 : Proves bank219 ![0,14,18,4,5,6,7,8,9,17,11,12] :=
  terminal (l := factor219_10) (by decide +kernel)

theorem node219_18 : Proves bank219 ![0,14,18,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {3,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,18,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 17 = ![0,14,18,17,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_16
  · have he : Function.update (![0,14,18,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 9 17 = ![0,14,18,4,5,6,7,8,9,17,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_17

def factor219_11 : List (Row 7) :=
  [(1,![2968,573,-842,-1332,-1488,9552,-1405]),
    (1,![-6194,423,-9947,-577,6342,477,-9880]),
    (1,![-7266,-9973,-561,9892,-7585,2913,-612])]

theorem node219_19 : Proves bank219 ![0,14,2,4,5,6,7,8,9,18,11,12] :=
  terminal (l := factor219_11) (by decide +kernel)

theorem node219_20 : Proves bank219 ![0,14,2,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {2,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 18 = ![0,14,18,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_18
  · have he : Function.update (![0,14,2,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 9 18 = ![0,14,2,4,5,6,7,8,9,18,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_19

theorem node219_21 : Proves bank219 ![0,1,2,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {3,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 14 = ![0,1,2,14,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_15
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,2,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_20

def factor219_12 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![-3244,-1652,4634,-561,2818,-9706,3455]),
    (1,![1122,7810,-2345,-8922,8691,-1540,-4928]),
    (1,![-9390,-6020,-8543,4478,4061,-1837,-7983])]

theorem node219_22 : Proves bank219 ![0,1,13,3,14,6,7,8,9,10,11,12] :=
  terminal (l := factor219_12) (by decide +kernel)

def factor219_13 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-4091,-2642,3479,2310,1165,-8363,3658]),
    (1,![1847,-6791,2514,8119,-9773,5371,5036]),
    (1,![-8934,-6846,-9030,5359,1758,1079,-7824])]

theorem node219_23 : Proves bank219 ![0,14,13,3,4,6,7,8,9,10,11,12] :=
  terminal (l := factor219_13) (by decide +kernel)

theorem node219_24 : Proves bank219 ![0,1,13,3,4,6,7,8,9,10,11,12] := by
  refine divide (g := {4,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,13,3,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 4 14 = ![0,1,13,3,14,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_22
  · have he : Function.update (![0,1,13,3,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,13,3,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_23

def factor219_14 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![3041,1094,-4143,1028,-3163,9842,-2839]),
    (1,![1138,7642,-3680,-8490,8956,-610,-5633]),
    (1,![9456,6353,8322,-5179,-3122,1651,7757])]

theorem node219_25 : Proves bank219 ![0,1,15,13,14,6,7,8,9,10,11,12] :=
  terminal (l := factor219_14) (by decide +kernel)

def factor219_15 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-3382,-1295,3156,-1465,3814,-9934,1062]),
    (1,![-2413,2516,-7650,-4371,8288,895,-9306]),
    (1,![-9094,-9589,-5611,8872,-4091,-690,-3498])]

theorem node219_26 : Proves bank219 ![0,1,2,13,14,6,7,8,9,10,11,15] :=
  terminal (l := factor219_15) (by decide +kernel)

theorem node219_27 : Proves bank219 ![0,1,2,13,14,6,7,8,9,10,11,12] := by
  refine divide (g := {2,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,14,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 15 = ![0,1,15,13,14,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_25
  · have he : Function.update (![0,1,2,13,14,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![0,1,2,13,14,6,7,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_26

def factor219_16 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-4079,-2282,3230,1900,1385,-8755,3161]),
    (1,![2157,-6256,4287,7477,-9898,4488,6160]),
    (1,![-8870,-7458,-8435,6360,250,1780,-7213])]

theorem node219_28 : Proves bank219 ![0,14,18,13,4,6,7,8,9,10,11,12] :=
  terminal (l := factor219_16) (by decide +kernel)

def factor219_17 : List (Row 7) :=
  [(1,![-4467,-2370,2421,1432,1364,-8640,1927]),
    (1,![-4241,1960,-7309,-4475,8140,-1886,-9126]),
    (1,![-7876,-9513,-6377,8825,-5643,4663,-3600])]

theorem node219_29 : Proves bank219 ![0,14,2,13,4,6,7,8,9,18,11,12] :=
  terminal (l := factor219_17) (by decide +kernel)

theorem node219_30 : Proves bank219 ![0,14,2,13,4,6,7,8,9,10,11,12] := by
  refine divide (g := {2,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,13,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 18 = ![0,14,18,13,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_28
  · have he : Function.update (![0,14,2,13,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 9 18 = ![0,14,2,13,4,6,7,8,9,18,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_29

theorem node219_31 : Proves bank219 ![0,1,2,13,4,6,7,8,9,10,11,12] := by
  refine divide (g := {4,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 4 14 = ![0,1,2,13,14,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_27
  · have he : Function.update (![0,1,2,13,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,2,13,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_30

theorem node219_32 : Proves bank219 ![0,1,2,3,4,6,7,8,9,10,11,12] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![0,1,13,3,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_24
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 13 = ![0,1,2,13,4,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_31

def factor219_18 : List (Row 7) :=
  [(1,![0,0,-1,0,0,1,-1]),
    (1,![0,-2,1,-2,0,0,-2]),
    (1,![-5262,-9998,0,9998,-5262,0,0]),
    (1,![-8501,0,-9998,0,8501,-9998,-9998])]

theorem node219_33 : Proves bank219 ![0,1,13,3,4,5,7,8,9,10,11,12] :=
  terminal (l := factor219_18) (by decide +kernel)

def factor219_19 : List (Row 7) :=
  [(1,![0,0,1,0,0,-1,1]),
    (1,![0,-2,1,-2,0,0,-2]),
    (1,![-5262,-9998,0,9998,-5262,0,0]),
    (1,![-8501,0,-9998,0,8501,-9998,-9998])]

theorem node219_34 : Proves bank219 ![0,1,15,13,4,5,7,8,9,10,11,12] :=
  terminal (l := factor219_19) (by decide +kernel)

def factor219_20 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![1,3,-3,4,1,0,3]),
    (1,![-5262,-9998,0,9998,-5262,0,0]),
    (1,![-8501,0,-9998,0,8501,-9998,-9998])]

theorem node219_35 : Proves bank219 ![0,1,18,13,4,5,7,8,9,10,11,15] :=
  terminal (l := factor219_20) (by decide +kernel)

def factor219_21 : List (Row 7) :=
  [(1,![-653,-1,2426,-1,653,-4149,2425]),
    (1,![-6986,-9998,0,9998,-6986,0,0]),
    (1,![-7122,0,-9699,0,7122,-9096,-9699])]

theorem node219_36 : Proves bank219 ![0,1,2,13,4,5,7,8,9,18,11,15] :=
  terminal (l := factor219_21) (by decide +kernel)

theorem node219_37 : Proves bank219 ![0,1,2,13,4,5,7,8,9,10,11,15] := by
  refine divide (g := {2,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,4,5,7,8,9,10,11,15] : Fin 12 → Fin 19) 2 18 = ![0,1,18,13,4,5,7,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_35
  · have he : Function.update (![0,1,2,13,4,5,7,8,9,10,11,15] : Fin 12 → Fin 19) 9 18 = ![0,1,2,13,4,5,7,8,9,18,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_36

end

end QubitSettings.Seven.Census.Thirteen.Loss
