import QubitMeasurements.Seven.LossTree65Part0

/-! Coefficient subdivision for 65, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor65_20 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2531,2482,3045,937,3483,-9715,4593]),
    (1,![-9318,-7232,-5581,8375,-485,-2050,-3204]),
    (1,![-2594,6442,-7717,-5380,9359,-1176,-8283])]

theorem node65_37 : Proves bank65 ![0,1,20,17,18,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_20) (by decide +kernel)

def factor65_21 : List (Row 7) :=
  [(1,![2936,-3037,-1562,-1433,-4151,9947,-3973]),
    (1,![-8349,-2244,-9214,4349,2803,-616,-6873]),
    (1,![-4651,-9258,3552,8888,-8653,-799,6078])]

theorem node65_38 : Proves bank65 ![0,1,2,17,18,6,7,8,9,10,11,12,20,14,15] :=
  terminal (l := factor65_21) (by decide +kernel)

theorem node65_39 : Proves bank65 ![0,1,2,17,18,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,18,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 20 = ![0,1,20,17,18,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_37
  · have he : Function.update (![0,1,2,17,18,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![0,1,2,17,18,6,7,8,9,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_38

def factor65_22 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-1385,2282,3161,-1900,4079,-8755,3230]),
    (1,![-9899,-6256,-6160,7477,2157,-4488,-4287]),
    (1,![-249,7458,-7213,-6360,8870,1780,-8435])]

theorem node65_40 : Proves bank65 ![0,18,23,17,4,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_22) (by decide +kernel)

def factor65_23 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![1364,-2370,-1927,1432,-4467,8640,-2421]),
    (1,![-8140,-1960,-9126,4475,4241,-1886,-7309]),
    (1,![-5643,-9513,3600,8825,-7876,-4663,6377])]

theorem node65_41 : Proves bank65 ![0,18,2,17,4,6,7,8,9,10,23,12,13,14,15] :=
  terminal (l := factor65_23) (by decide +kernel)

theorem node65_42 : Proves bank65 ![0,18,2,17,4,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,17,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 23 = ![0,18,23,17,4,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_40
  · have he : Function.update (![0,18,2,17,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![0,18,2,17,4,6,7,8,9,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_41

theorem node65_43 : Proves bank65 ![0,1,2,17,4,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {4,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,2,17,18,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_39
  · have he : Function.update (![0,1,2,17,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,2,17,4,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_42

theorem node65_44 : Proves bank65 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,3}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_36
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 17 = ![0,1,2,17,4,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_43

def factor65_24 : List (Row 7) :=
  [(1,![86,552,-855,799,-115,758,227]),
    (1,![-701,-4561,-620,-2217,-1387,6320,-4978]),
    (1,![-4401,-8698,2243,9476,-6530,-2455,2793]),
    (1,![-8950,-1787,-9686,2150,7442,-7309,-8205])]

theorem node65_45 : Proves bank65 ![0,18,17,3,4,5,6,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_24) (by decide +kernel)

def factor65_25 : List (Row 7) :=
  [(1,![-714,2749,1935,2628,1583,-8538,4917]),
    (1,![-6190,-9609,368,9642,-6488,-407,557]),
    (1,![-7820,-312,-9803,333,7442,-5189,-8689])]

theorem node65_46 : Proves bank65 ![0,1,17,16,18,5,6,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_25) (by decide +kernel)

def factor65_26 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-1,-6,10,-7,1,-10,-1]),
    (1,![-573,-4495,-266,-4072,-542,5996,-5846]),
    (1,![-5195,-8930,378,9102,-5648,-664,859]),
    (1,![-8523,-117,-9987,723,8232,-7973,-8065])]

theorem node65_47 : Proves bank65 ![0,1,17,3,18,5,6,8,9,16,11,12,13,14,15] :=
  terminal (l := factor65_26) (by decide +kernel)

theorem node65_48 : Proves bank65 ![0,1,17,3,18,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {3,9}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,18,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 16 = ![0,1,17,16,18,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_46
  · have he : Function.update (![0,1,17,3,18,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 9 16 = ![0,1,17,3,18,5,6,8,9,16,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_47

theorem node65_49 : Proves bank65 ![0,1,17,3,4,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,4}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,17,3,4,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_45
  · have he : Function.update (![0,1,17,3,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,17,3,18,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_48

def factor65_27 : List (Row 7) :=
  [(1,![-714,2749,1935,2628,1583,-8538,4917]),
    (1,![-6190,-9609,368,9642,-6488,-407,557]),
    (1,![-7820,-312,-9803,333,7442,-5189,-8689])]

theorem node65_50 : Proves bank65 ![0,1,20,17,18,5,6,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_27) (by decide +kernel)

def factor65_28 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-13,-2690,-922,-3035,-695,8019,-5171]),
    (1,![-6960,-9629,120,9522,-7167,-48,308]),
    (1,![-7178,-47,-9955,299,6937,-5971,-8552])]

theorem node65_51 : Proves bank65 ![0,1,2,17,18,5,6,8,9,10,11,12,20,14,15] :=
  terminal (l := factor65_28) (by decide +kernel)

theorem node65_52 : Proves bank65 ![0,1,2,17,18,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,18,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 20 = ![0,1,20,17,18,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_50
  · have he : Function.update (![0,1,2,17,18,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![0,1,2,17,18,5,6,8,9,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_51

def factor65_29 : List (Row 7) :=
  [(1,![86,552,-856,800,-115,758,227]),
    (1,![-701,-4562,-620,-2217,-1386,6320,-4978]),
    (1,![-4401,-8698,2243,9475,-6530,-2455,2793]),
    (1,![-8950,-1787,-9686,2150,7442,-7309,-8205])]

theorem node65_53 : Proves bank65 ![0,18,23,17,4,5,6,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_29) (by decide +kernel)

def factor65_30 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![267,1979,-2032,2361,247,117,1959]),
    (1,![-44,-562,-2678,272,-624,7472,-2901]),
    (1,![-5040,-9411,2642,9338,-8586,220,2751]),
    (1,![-8630,-2675,-9038,2666,5078,-6638,-8952])]

theorem node65_54 : Proves bank65 ![0,18,2,17,4,5,6,8,9,10,23,12,13,14,15] :=
  terminal (l := factor65_30) (by decide +kernel)

theorem node65_55 : Proves bank65 ![0,18,2,17,4,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,17,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 23 = ![0,18,23,17,4,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_53
  · have he : Function.update (![0,18,2,17,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![0,18,2,17,4,5,6,8,9,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_54

theorem node65_56 : Proves bank65 ![0,1,2,17,4,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {4,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,2,17,18,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_52
  · have he : Function.update (![0,1,2,17,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,2,17,4,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_55

theorem node65_57 : Proves bank65 ![0,1,2,3,4,5,6,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,3}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![0,1,17,3,4,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_49
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 17 = ![0,1,2,17,4,5,6,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_56

def factor65_31 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![0,1,-1,2,0,0,0]),
    (1,![-2079,3589,2873,127,4778,-9401,4532]),
    (1,![-9071,-8312,-794,5916,713,-3389,-5022]),
    (1,![-3655,4241,-9543,-8059,8753,302,-7362])]

theorem node65_58 : Proves bank65 ![0,21,17,3,18,5,19,7,9,10,11,12,13,14,15] :=
  terminal (l := factor65_31) (by decide +kernel)

def factor65_32 : List (Row 7) :=
  [(1,![-4360,2163,2368,3289,4601,-9965,3400]),
    (1,![-7991,-9095,-1872,5838,-1924,274,-5397]),
    (1,![-4134,3544,-9531,-7420,8665,-761,-7699])]

theorem node65_59 : Proves bank65 ![0,1,17,3,18,5,19,7,9,10,11,12,21,14,15] :=
  terminal (l := factor65_32) (by decide +kernel)

theorem node65_60 : Proves bank65 ![0,1,17,3,18,5,19,7,9,10,11,12,13,14,15] := by
  refine divide (g := {1,12}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,18,5,19,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 21 = ![0,21,17,3,18,5,19,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_58
  · have he : Function.update (![0,1,17,3,18,5,19,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 21 = ![0,1,17,3,18,5,19,7,9,10,11,12,21,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_59

def factor65_33 : List (Row 7) :=
  [(1,![0,0,1,-1,0,0,0]),
    (1,![-600,-8289,-940,-431,-6049,7861,-4636]),
    (1,![-9102,-5367,-75,7135,1157,-6137,-1789]),
    (1,![-4092,1566,-9953,-6991,7876,709,-8676])]

theorem node65_61 : Proves bank65 ![0,1,17,3,18,5,6,7,9,10,11,12,19,14,15] :=
  terminal (l := factor65_33) (by decide +kernel)

theorem node65_62 : Proves bank65 ![0,1,17,3,18,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {6,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,18,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 6 19 = ![0,1,17,3,18,5,19,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_60
  · have he : Function.update (![0,1,17,3,18,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![0,1,17,3,18,5,6,7,9,10,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_61

def factor65_34 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-1422,2907,3177,-1172,4233,-8829,3918]),
    (1,![-9328,-8582,-1891,7765,306,-4690,-4061]),
    (1,![-3305,4225,-9289,-6188,9052,80,-8253])]

theorem node65_63 : Proves bank65 ![0,18,17,3,4,5,6,7,9,10,11,12,13,14,15] :=
  terminal (l := factor65_34) (by decide +kernel)

theorem node65_64 : Proves bank65 ![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {4,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,17,3,18,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_62
  · have he : Function.update (![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,17,3,4,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_63

def factor65_35 : List (Row 7) :=
  [(1,![0,2,-2,2,0,0,1]),
    (1,![-3922,-351,3086,1553,2618,-9655,3004]),
    (1,![-8813,-8105,-5170,6844,-1188,971,-6527]),
    (1,![-2628,5843,-7982,-7120,9576,-2408,-6952])]

theorem node65_65 : Proves bank65 ![0,1,20,17,18,5,19,7,9,10,11,12,13,14,15] :=
  terminal (l := factor65_35) (by decide +kernel)

def factor65_36 : List (Row 7) :=
  [(1,![3978,-1390,-949,-2715,-3633,9906,-2244]),
    (1,![-8882,-6169,-7437,3065,725,1180,-8455]),
    (1,![-2291,-7744,6614,9121,-9286,658,4841])]

theorem node65_66 : Proves bank65 ![0,1,2,17,18,5,19,7,9,10,11,12,20,14,15] :=
  terminal (l := factor65_36) (by decide +kernel)

theorem node65_67 : Proves bank65 ![0,1,2,17,18,5,19,7,9,10,11,12,13,14,15] := by
  refine divide (g := {2,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,18,5,19,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 20 = ![0,1,20,17,18,5,19,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_65
  · have he : Function.update (![0,1,2,17,18,5,19,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![0,1,2,17,18,5,19,7,9,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_66

def factor65_37 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![3722,-3130,-241,-3272,-4825,9951,-2363]),
    (1,![-9112,-7301,-6203,3609,-389,190,-7448]),
    (1,![-1758,-6071,7837,8731,-8748,-952,6237])]

theorem node65_68 : Proves bank65 ![0,1,2,17,18,5,6,7,9,10,11,12,19,14,15] :=
  terminal (l := factor65_37) (by decide +kernel)

theorem node65_69 : Proves bank65 ![0,1,2,17,18,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {6,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,18,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 6 19 = ![0,1,2,17,18,5,19,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_67
  · have he : Function.update (![0,1,2,17,18,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![0,1,2,17,18,5,6,7,9,10,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_68

def factor65_38 : List (Row 7) :=
  [(1,![-1618,2358,2934,-1062,4126,-9107,3397]),
    (1,![-9685,-8187,-3527,7295,576,-4048,-5154]),
    (1,![-1883,5232,-8883,-6754,9089,799,-7865])]

theorem node65_70 : Proves bank65 ![0,18,23,17,4,5,6,7,9,10,11,12,13,14,15] :=
  terminal (l := factor65_38) (by decide +kernel)

def factor65_39 : List (Row 7) :=
  [(1,![0,0,1,-1,0,0,0]),
    (1,![1792,-2155,-1713,684,-4614,9111,-2134]),
    (1,![-8619,-4944,-7473,2269,3170,-1525,-8880]),
    (1,![-4740,-8419,6417,9713,-8284,-3824,4068])]

theorem node65_71 : Proves bank65 ![0,18,2,17,4,5,6,7,9,10,23,12,13,14,15] :=
  terminal (l := factor65_39) (by decide +kernel)

theorem node65_72 : Proves bank65 ![0,18,2,17,4,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {2,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,17,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 23 = ![0,18,23,17,4,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_70
  · have he : Function.update (![0,18,2,17,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![0,18,2,17,4,5,6,7,9,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_71

end

end QubitSettings.Seven.Census.Thirteen.Loss
