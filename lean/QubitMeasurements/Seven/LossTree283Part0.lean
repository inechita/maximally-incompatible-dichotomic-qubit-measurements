import QubitMeasurements.Seven.LossData283

/-! Coefficient subdivision for 283, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor283_0 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-3244,-1652,4634,-561,2818,-9706,3455]),
    (1,![1122,7810,-2345,-8922,8691,-1540,-4928]),
    (1,![-9390,-6020,-8543,4478,4061,-1837,-7983])]

theorem node283_0 : Proves bank283 ![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
  terminal (l := factor283_0) (by decide +kernel)

def factor283_1 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-4090,-2642,3479,2310,1165,-8364,3658]),
    (1,![1847,-6791,2514,8119,-9773,5371,5036]),
    (1,![-8934,-6845,-9030,5358,1758,1079,-7824])]

theorem node283_1 : Proves bank283 ![1,17,3,4,5,6,7,8,9,18,11,12,13,14,15,16] :=
  terminal (l := factor283_1) (by decide +kernel)

theorem node283_2 : Proves bank283 ![1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {0,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 0 18 = ![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_0
  · have he : Function.update (![1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![1,17,3,4,5,6,7,8,9,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_1

def factor283_2 : List (Row 7) :=
  [(1,![-4079,-2282,3230,1900,1385,-8755,3161]),
    (1,![2157,-6256,4286,7477,-9899,4488,6160]),
    (1,![-8870,-7458,-8435,6360,250,1780,-7213])]

theorem node283_3 : Proves bank283 ![1,19,3,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
  terminal (l := factor283_2) (by decide +kernel)

def factor283_3 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-4467,-2370,2421,1432,1364,-8640,1927]),
    (1,![-4241,1960,-7309,-4475,8140,-1886,-9126]),
    (1,![-7876,-9513,-6377,8825,-5643,4663,-3600])]

theorem node283_4 : Proves bank283 ![1,2,3,4,5,6,7,8,17,18,11,12,13,14,19,16] :=
  terminal (l := factor283_3) (by decide +kernel)

theorem node283_5 : Proves bank283 ![1,2,3,4,5,6,7,8,17,18,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 19 = ![1,19,3,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_3
  · have he : Function.update (![1,2,3,4,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![1,2,3,4,5,6,7,8,17,18,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_4

def factor283_4 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![3041,1094,-4143,1028,-3163,9842,-2839]),
    (1,![1138,7642,-3680,-8490,8956,-610,-5633]),
    (1,![9456,6353,8322,-5179,-3122,1651,7757])]

theorem node283_6 : Proves bank283 ![18,22,3,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
  terminal (l := factor283_4) (by decide +kernel)

def factor283_5 : List (Row 7) :=
  [(1,![-3382,-1295,3156,-1465,3813,-9934,1062]),
    (1,![-2413,2516,-7650,-4371,8288,895,-9306]),
    (1,![-9094,-9589,-5611,8872,-4091,-690,-3498])]

theorem node283_7 : Proves bank283 ![18,2,3,4,5,6,7,8,17,10,11,22,13,14,15,16] :=
  terminal (l := factor283_5) (by decide +kernel)

theorem node283_8 : Proves bank283 ![18,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 22 = ![18,22,3,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_6
  · have he : Function.update (![18,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 22 = ![18,2,3,4,5,6,7,8,17,10,11,22,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_7

theorem node283_9 : Proves bank283 ![1,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {9,0}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![1,2,3,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_5
  · have he : Function.update (![1,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 0 18 = ![18,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_8

theorem node283_10 : Proves bank283 ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 17 = ![1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_2
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 8 17 = ![1,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_9

def factor283_6 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-2245,1448,3020,-1342,4333,-9319,3912]),
    (1,![-1747,-8499,6299,7243,-7898,-1766,4306]),
    (1,![-9586,-5065,-7154,6761,4339,-3166,-8132])]

theorem node283_11 : Proves bank283 ![0,18,17,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
  terminal (l := factor283_6) (by decide +kernel)

def factor283_7 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-3555,-670,3665,2310,2254,-9415,4372]),
    (1,![568,8955,-4586,-7646,8954,-3209,-1807]),
    (1,![-9327,-4395,-8093,6013,3836,-1012,-8808])]

theorem node283_12 : Proves bank283 ![0,1,17,4,5,6,7,8,9,18,11,12,13,14,15,16] :=
  terminal (l := factor283_7) (by decide +kernel)

theorem node283_13 : Proves bank283 ![0,1,17,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,17,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_11
  · have he : Function.update (![0,1,17,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,17,4,5,6,7,8,9,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_12

def factor283_8 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2209,1225,2752,-1266,4164,-9432,3383]),
    (1,![1433,8137,-6563,-7056,8486,1674,-5092]),
    (1,![-9645,-5679,-7023,6969,3256,-2863,-7911])]

theorem node283_14 : Proves bank283 ![0,18,22,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
  terminal (l := factor283_8) (by decide +kernel)

def factor283_9 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![2300,-1393,-1183,809,-4877,9245,-2383]),
    (1,![-1802,4358,-9459,-1847,8221,2262,-8267]),
    (1,![-9561,-8890,-3015,9793,-2931,-3062,-5092])]

theorem node283_15 : Proves bank283 ![0,18,2,4,5,6,7,8,17,10,11,22,13,14,15,16] :=
  terminal (l := factor283_9) (by decide +kernel)

theorem node283_16 : Proves bank283 ![0,18,2,4,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {2,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 22 = ![0,18,22,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_14
  · have he : Function.update (![0,18,2,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 22 = ![0,18,2,4,5,6,7,8,17,10,11,22,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_15

def factor283_10 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-3595,-550,3075,2105,2305,-9550,3875]),
    (1,![204,8486,-5382,-7351,9410,-2954,-3220]),
    (1,![-9327,-5258,-7845,6441,2471,-200,-8636])]

theorem node283_17 : Proves bank283 ![0,1,19,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
  terminal (l := factor283_10) (by decide +kernel)

def factor283_11 : List (Row 7) :=
  [(1,![1,1,-1,2,0,0,1]),
    (1,![4048,276,-1577,-2488,-2638,9631,-3023]),
    (1,![-2824,4748,-9152,-2235,8530,-928,-7134]),
    (1,![-8695,-8794,-3704,9422,-4500,2518,-6319])]

theorem node283_18 : Proves bank283 ![0,1,2,4,5,6,7,8,17,18,11,12,13,14,19,16] :=
  terminal (l := factor283_11) (by decide +kernel)

theorem node283_19 : Proves bank283 ![0,1,2,4,5,6,7,8,17,18,11,12,13,14,15,16] := by
  refine divide (g := {2,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 19 = ![0,1,19,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_17
  · have he : Function.update (![0,1,2,4,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![0,1,2,4,5,6,7,8,17,18,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_18

theorem node283_20 : Proves bank283 ![0,1,2,4,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,2,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_16
  · have he : Function.update (![0,1,2,4,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,2,4,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_19

theorem node283_21 : Proves bank283 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 17 = ![0,1,17,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_13
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 8 17 = ![0,1,2,4,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_20

def factor283_12 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2818,1652,3455,561,3244,-9706,4634]),
    (1,![-8691,-7810,-4928,8922,-1122,-1540,-2345]),
    (1,![-4061,6020,-7983,-4478,9390,-1837,-8543])]

theorem node283_22 : Proves bank283 ![0,1,17,3,5,6,7,8,9,18,11,12,13,14,15,16] :=
  terminal (l := factor283_12) (by decide +kernel)

def factor283_13 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-1165,2642,3658,-2310,4090,-8364,3479]),
    (1,![-9773,-6791,-5036,8119,1847,-5371,-2514]),
    (1,![-1758,6846,-7824,-5359,8934,1079,-9030])]

theorem node283_23 : Proves bank283 ![0,18,17,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
  terminal (l := factor283_13) (by decide +kernel)

theorem node283_24 : Proves bank283 ![0,1,17,3,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {9,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,17,3,5,6,7,8,9,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_22
  · have he : Function.update (![0,1,17,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,17,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_23

def factor283_14 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-1385,2282,3161,-1900,4079,-8755,3230]),
    (1,![-9899,-6256,-6160,7477,2157,-4488,-4287]),
    (1,![-250,7458,-7213,-6360,8870,1780,-8435])]

theorem node283_25 : Proves bank283 ![0,18,22,3,5,6,7,8,17,10,11,12,13,14,15,16] :=
  terminal (l := factor283_14) (by decide +kernel)

def factor283_15 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![1364,-2370,-1927,1433,-4467,8641,-2421]),
    (1,![-8140,-1961,-9126,4475,4240,-1885,-7309]),
    (1,![-5643,-9513,3601,8825,-7876,-4663,6377])]

theorem node283_26 : Proves bank283 ![0,18,2,3,5,6,7,8,17,10,11,22,13,14,15,16] :=
  terminal (l := factor283_15) (by decide +kernel)

theorem node283_27 : Proves bank283 ![0,18,2,3,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {2,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,3,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 22 = ![0,18,22,3,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_25
  · have he : Function.update (![0,18,2,3,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 22 = ![0,18,2,3,5,6,7,8,17,10,11,22,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_26

def factor283_16 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-3163,1094,2839,1028,3041,-9842,4143]),
    (1,![-8956,-7642,-5633,8490,-1138,-610,-3680]),
    (1,![-3122,6353,-7757,-5179,9456,-1651,-8322])]

theorem node283_28 : Proves bank283 ![0,1,19,3,5,6,7,8,17,18,11,12,13,14,15,16] :=
  terminal (l := factor283_16) (by decide +kernel)

def factor283_17 : List (Row 7) :=
  [(1,![3814,-1295,-1062,-1465,-3382,9934,-3156]),
    (1,![-8288,-2516,-9306,4371,2413,895,-7650]),
    (1,![-4091,-9589,3498,8872,-9094,690,5611])]

theorem node283_29 : Proves bank283 ![0,1,2,3,5,6,7,8,17,18,11,12,13,14,19,16] :=
  terminal (l := factor283_17) (by decide +kernel)

theorem node283_30 : Proves bank283 ![0,1,2,3,5,6,7,8,17,18,11,12,13,14,15,16] := by
  refine divide (g := {2,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 19 = ![0,1,19,3,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_28
  · have he : Function.update (![0,1,2,3,5,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![0,1,2,3,5,6,7,8,17,18,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_29

theorem node283_31 : Proves bank283 ![0,1,2,3,5,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,2,3,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_27
  · have he : Function.update (![0,1,2,3,5,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,2,3,5,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_30

theorem node283_32 : Proves bank283 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 17 = ![0,1,17,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_24
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 8 17 = ![0,1,2,3,5,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_31

def factor283_18 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2254,671,4372,-2310,3555,-9415,3665]),
    (1,![-8954,-8955,-1807,7646,-567,-3209,-4586]),
    (1,![-3836,4395,-8808,-6014,9327,-1012,-8093])]

theorem node283_33 : Proves bank283 ![0,18,17,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
  terminal (l := factor283_18) (by decide +kernel)

def factor283_19 : List (Row 7) :=
  [(1,![0,1,-1,2,0,0,1]),
    (1,![-4334,-1449,3913,1341,2244,-9318,3019]),
    (1,![-7897,-8498,-4307,7243,-1747,1767,-6299]),
    (1,![-4339,5065,-8132,-6761,9586,-3166,-7154])]

theorem node283_34 : Proves bank283 ![0,1,17,3,4,6,7,8,9,18,11,12,13,14,15,16] :=
  terminal (l := factor283_19) (by decide +kernel)

theorem node283_35 : Proves bank283 ![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,17,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_33
  · have he : Function.update (![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,17,3,4,6,7,8,9,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_34

end

end QubitSettings.Seven.Census.Thirteen.Loss
