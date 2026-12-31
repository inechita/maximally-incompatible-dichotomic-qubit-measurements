import QubitMeasurements.Seven.LossTree1251Part1

/-! Coefficient subdivision for 1251, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node1251_36 : Proves book1251 ![0,18,14,3,4,5,6,7,8,9,10] := by
  refine divide (g := {8,9,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,18,14,3,4,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_30
  · have he : Function.update (![0,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,18,14,3,4,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_31
  · have he : Function.update (![0,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,18,14,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_35

def factor1251_24 : List (Row 7) :=
  [(1,![-546,3298,-945,159,3550,-3560,2919]),
    (1,![-681,-7511,4972,7776,-4809,-8061,5561]),
    (1,![-9960,-5716,8622,-6282,8014,-4722,-7779])]

theorem node1251_37 : Proves book1251 ![0,18,13,14,4,5,6,7,21,9,10] :=
  terminal (l := factor1251_24) (by decide +kernel)

def factor1251_25 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![0,1,0,1,1,-1,1]),
    (1,![4796,2373,4852,-3766,851,3015,1628]),
    (1,![6258,3757,-6916,5279,-9143,7375,37]),
    (1,![-6147,8956,-5346,-7610,3954,6040,-9864])]

theorem node1251_38 : Proves book1251 ![0,18,13,14,4,5,6,7,8,21,10] :=
  terminal (l := factor1251_25) (by decide +kernel)

def factor1251_26 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![539,-4180,2476,-1736,-1460,2963,-2237]),
    (1,![5269,4521,6888,-3836,2282,1546,3982]),
    (1,![-5035,-5666,6604,-541,5024,-9081,1797]),
    (1,![-6823,5473,-1663,-9052,8209,2516,-8710])]

theorem node1251_39 : Proves book1251 ![21,18,13,14,4,5,6,7,8,15,10] :=
  terminal (l := factor1251_26) (by decide +kernel)

def factor1251_27 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![2721,-3538,6327,-2591,-2172,4191,-957]),
    (1,![3442,6692,4821,-2723,4530,-2038,5088]),
    (1,![-3182,-6511,5723,3517,772,-8822,2955]),
    (1,![-8402,-519,1984,-8571,8610,-651,-8027])]

theorem node1251_40 : Proves book1251 ![21,18,13,14,4,5,6,7,15,9,10] :=
  terminal (l := factor1251_27) (by decide +kernel)

def factor1251_28 : List (Row 7) :=
  [(1,![-1901,-9737,1802,2252,-3737,-1154,-1631]),
    (1,![-4780,1283,-7012,5219,777,-6100,-90]),
    (1,![-77,511,-6883,317,-4626,7837,-5070]),
    (1,![-8573,-1800,412,-8219,7999,-23,-8461])]

theorem node1251_41 : Proves book1251 ![21,18,13,15,4,5,6,7,8,9,10] :=
  terminal (l := factor1251_28) (by decide +kernel)

theorem node1251_42 : Proves book1251 ![21,18,13,14,4,5,6,7,8,9,10] := by
  refine divide (g := {9,8,3}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 15 = ![21,18,13,14,4,5,6,7,8,15,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_39
  · have he : Function.update (![21,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 15 = ![21,18,13,14,4,5,6,7,15,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_40
  · have he : Function.update (![21,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 15 = ![21,18,13,15,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_41

theorem node1251_43 : Proves book1251 ![0,18,13,14,4,5,6,7,8,9,10] := by
  refine divide (g := {8,9,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,18,13,14,4,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_37
  · have he : Function.update (![0,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,18,13,14,4,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_38
  · have he : Function.update (![0,18,13,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,18,13,14,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_42

def factor1251_29 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![1407,-3553,2092,-874,-4418,5020,-3260]),
    (1,![-617,-7561,6178,7286,-4877,-7615,4867]),
    (1,![-9879,-5492,7577,-6790,7527,-4095,-8102])]

theorem node1251_44 : Proves book1251 ![0,18,11,14,13,5,6,7,21,9,10] :=
  terminal (l := factor1251_29) (by decide +kernel)

def factor1251_30 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-3260,2092,-3553,4418,874,-5020,1407]),
    (1,![4867,6178,-7561,4877,-7286,7615,-617]),
    (1,![-8102,7577,-5492,-7527,6790,4095,-9879])]

theorem node1251_45 : Proves book1251 ![0,18,11,14,13,5,6,7,8,21,10] :=
  terminal (l := factor1251_30) (by decide +kernel)

def factor1251_31 : List (Row 7) :=
  [(1,![3265,5744,3445,-3025,3743,-352,3616]),
    (1,![3324,-2690,3790,-4256,-2563,8270,-2441]),
    (1,![-1227,-7620,8472,-1435,1728,-5597,1608]),
    (1,![-8760,1291,-1400,-8404,8741,353,-8851])]

theorem node1251_46 : Proves book1251 ![21,18,11,14,13,5,6,7,8,19,10] :=
  terminal (l := factor1251_31) (by decide +kernel)

def factor1251_32 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,-1]),
    (1,![-2288,-281,-2797,1453,-129,-1545,-922]),
    (1,![270,5479,-174,-606,4171,-3983,3321]),
    (1,![-90,7126,-5986,-4369,2225,8579,-5364]),
    (1,![-9729,-4368,7501,-8854,8809,-2847,-7701])]

theorem node1251_47 : Proves book1251 ![21,18,11,14,13,5,6,7,19,9,10] :=
  terminal (l := factor1251_32) (by decide +kernel)

def factor1251_33 : List (Row 7) :=
  [(1,![3267,5736,3454,-3033,3745,-349,3615]),
    (1,![3321,-2684,3773,-4252,-2572,8284,-2450]),
    (1,![-1225,-7629,8475,-1439,1713,-5576,1594]),
    (1,![-8761,1287,-1404,-8403,8740,351,-8851])]

theorem node1251_48 : Proves book1251 ![21,19,11,14,13,5,6,7,8,15,10] :=
  terminal (l := factor1251_33) (by decide +kernel)

def factor1251_34 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![3615,3454,5736,-3745,3033,349,3267]),
    (1,![2450,-3773,2684,-2572,-4252,8284,-3321]),
    (1,![-1594,-8475,7629,1713,-1439,-5576,1225]),
    (1,![-8851,-1404,1287,-8740,8403,-351,-8761])]

theorem node1251_49 : Proves book1251 ![21,19,11,14,13,5,6,7,15,9,10] :=
  terminal (l := factor1251_34) (by decide +kernel)

def factor1251_35 : List (Row 7) :=
  [(1,![3549,5695,2497,-4204,3271,2794,2016]),
    (1,![478,1536,-5500,-40,-3785,8443,-4012]),
    (1,![-2891,7742,-7967,3292,3476,-4560,631]),
    (1,![-8876,-2287,107,-8453,7928,267,-8911])]

theorem node1251_50 : Proves book1251 ![21,19,11,15,13,5,6,7,8,9,10] :=
  terminal (l := factor1251_35) (by decide +kernel)

theorem node1251_51 : Proves book1251 ![21,19,11,14,13,5,6,7,8,9,10] := by
  refine divide (g := {9,8,3}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,19,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 15 = ![21,19,11,14,13,5,6,7,8,15,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_48
  · have he : Function.update (![21,19,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 15 = ![21,19,11,14,13,5,6,7,15,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_49
  · have he : Function.update (![21,19,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 15 = ![21,19,11,15,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_50

theorem node1251_52 : Proves book1251 ![21,18,11,14,13,5,6,7,8,9,10] := by
  refine divide (g := {9,8,1}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 19 = ![21,18,11,14,13,5,6,7,8,19,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_46
  · have he : Function.update (![21,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 19 = ![21,18,11,14,13,5,6,7,19,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_47
  · have he : Function.update (![21,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 19 = ![21,19,11,14,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_51

theorem node1251_53 : Proves book1251 ![0,18,11,14,13,5,6,7,8,9,10] := by
  refine divide (g := {8,9,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,18,11,14,13,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_44
  · have he : Function.update (![0,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,18,11,14,13,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_45
  · have he : Function.update (![0,18,11,14,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,18,11,14,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_52

theorem node1251_54 : Proves book1251 ![0,18,11,14,4,5,6,7,8,9,10] := by
  refine divide (g := {2,4}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,11,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 13 = ![0,18,13,14,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_43
  · have he : Function.update (![0,18,11,14,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 13 = ![0,18,11,14,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_53

theorem node1251_55 : Proves book1251 ![0,18,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 14 = ![0,18,14,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_36
  · have he : Function.update (![0,18,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 14 = ![0,18,11,14,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_54

def factor1251_36 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-2919,945,-3298,3550,159,-3560,546]),
    (1,![5561,4972,-7511,4809,-7776,8061,-681]),
    (1,![-7779,8622,-5716,-8014,6282,4722,-9960])]

theorem node1251_56 : Proves book1251 ![0,20,14,3,18,5,6,7,8,21,10] :=
  terminal (l := factor1251_36) (by decide +kernel)

def factor1251_37 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-1628,-4852,-2373,851,-3766,3015,-4796]),
    (1,![-37,6916,-3757,-9143,5279,7375,-6258]),
    (1,![-9864,-5346,8956,-3954,7610,-6040,-6147])]

theorem node1251_57 : Proves book1251 ![0,20,14,3,18,5,6,7,21,9,10] :=
  terminal (l := factor1251_37) (by decide +kernel)

def factor1251_38 : List (Row 7) :=
  [(1,![957,-6327,3537,-2171,-2592,4190,-2721]),
    (1,![5088,4820,6693,-4530,2723,2037,3442]),
    (1,![-2955,-5724,6510,772,3516,-8822,3181]),
    (1,![-8027,1984,-519,-8610,8571,651,-8402])]

theorem node1251_58 : Proves book1251 ![21,20,14,3,18,5,6,7,8,19,10] :=
  terminal (l := factor1251_38) (by decide +kernel)

def factor1251_39 : List (Row 7) :=
  [(1,![2237,-2476,4180,-1460,-1736,2963,-539]),
    (1,![3982,6888,4521,-2282,3836,-1546,5269]),
    (1,![-1797,-6605,5666,5024,-541,-9081,5035]),
    (1,![-8710,-1663,5473,-8209,9052,-2516,-6823])]

theorem node1251_59 : Proves book1251 ![21,20,14,3,18,5,6,7,19,9,10] :=
  terminal (l := factor1251_39) (by decide +kernel)

def factor1251_40 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![1631,-1802,9737,-3737,2252,-1154,1901]),
    (1,![-91,-7012,1283,-776,-5219,6100,-4780]),
    (1,![-5070,-6883,511,4626,-317,-7837,-77]),
    (1,![-8461,412,-1800,-7999,8219,23,-8573])]

theorem node1251_60 : Proves book1251 ![21,20,14,3,19,5,6,7,8,9,10] :=
  terminal (l := factor1251_40) (by decide +kernel)

theorem node1251_61 : Proves book1251 ![21,20,14,3,18,5,6,7,8,9,10] := by
  refine divide (g := {9,8,4}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 19 = ![21,20,14,3,18,5,6,7,8,19,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_58
  · have he : Function.update (![21,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 19 = ![21,20,14,3,18,5,6,7,19,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_59
  · have he : Function.update (![21,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 19 = ![21,20,14,3,19,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_60

theorem node1251_62 : Proves book1251 ![0,20,14,3,18,5,6,7,8,9,10] := by
  refine divide (g := {9,8,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,20,14,3,18,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_56
  · have he : Function.update (![0,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,20,14,3,18,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_57
  · have he : Function.update (![0,20,14,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,20,14,3,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_61

def factor1251_41 : List (Row 7) :=
  [(1,![1407,-3553,2092,-874,-4418,5020,-3260]),
    (1,![-617,-7561,6178,7286,-4877,-7615,4867]),
    (1,![-9879,-5492,7577,-6790,7527,-4095,-8102])]

theorem node1251_63 : Proves book1251 ![0,20,11,14,18,5,6,7,21,9,10] :=
  terminal (l := factor1251_41) (by decide +kernel)

def factor1251_42 : List (Row 7) :=
  [(1,![-3260,2092,-3553,4418,874,-5020,1407]),
    (1,![4867,6178,-7561,4877,-7286,7615,-617]),
    (1,![-8102,7577,-5492,-7527,6790,4095,-9879])]

theorem node1251_64 : Proves book1251 ![0,20,11,14,18,5,6,7,8,21,10] :=
  terminal (l := factor1251_42) (by decide +kernel)

def factor1251_43 : List (Row 7) :=
  [(1,![-2288,-281,-2797,1453,-129,-1545,-922]),
    (1,![270,5479,-174,-606,4171,-3983,3322]),
    (1,![-90,7126,-5987,-4369,2225,8579,-5364]),
    (1,![-9729,-4368,7501,-8854,8809,-2847,-7701])]

theorem node1251_65 : Proves book1251 ![21,20,11,14,18,5,6,7,19,9,10] :=
  terminal (l := factor1251_43) (by decide +kernel)

def factor1251_44 : List (Row 7) :=
  [(1,![3266,5744,3445,-3025,3743,-352,3616]),
    (1,![3324,-2691,3790,-4256,-2563,8270,-2442]),
    (1,![-1227,-7620,8472,-1435,1728,-5597,1608]),
    (1,![-8760,1291,-1400,-8404,8741,353,-8851])]

theorem node1251_66 : Proves book1251 ![21,20,11,14,18,5,6,7,8,19,10] :=
  terminal (l := factor1251_44) (by decide +kernel)

def factor1251_45 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![-2015,-2496,-5694,3270,-4204,2795,-3549]),
    (1,![-4013,-5501,1535,3785,39,-8443,477]),
    (1,![631,-7966,7743,-3477,-3291,4561,-2891]),
    (1,![-8911,107,-2287,-7928,8453,-267,-8876])]

theorem node1251_67 : Proves book1251 ![21,20,11,14,19,5,6,7,8,9,10] :=
  terminal (l := factor1251_45) (by decide +kernel)

theorem node1251_68 : Proves book1251 ![21,20,11,14,18,5,6,7,8,9,10] := by
  refine divide (g := {8,9,4}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 19 = ![21,20,11,14,18,5,6,7,19,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_65
  · have he : Function.update (![21,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 19 = ![21,20,11,14,18,5,6,7,8,19,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_66
  · have he : Function.update (![21,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 19 = ![21,20,11,14,19,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_67

end

end QubitSettings.Seven.Census.Thirteen.Loss
