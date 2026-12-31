import QubitMeasurements.Seven.LossTree283Part0

/-! Coefficient subdivision for 283, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor283_20 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,0]),
    (1,![-2305,550,3875,-2105,3595,-9550,3074]),
    (1,![-9410,-8486,-3220,7351,-204,-2953,-5382]),
    (1,![-2471,5258,-8636,-6441,9327,-200,-7845])]

theorem node283_36 : Proves bank283 ![0,18,22,3,4,6,7,8,17,10,11,12,13,14,15,16] :=
  terminal (l := factor283_20) (by decide +kernel)

def factor283_21 : List (Row 7) :=
  [(1,![2638,-276,-3023,2488,-4048,9631,-1576]),
    (1,![-8530,-4748,-7134,2235,2824,-928,-9152]),
    (1,![-4500,-8794,6319,9422,-8695,-2518,3704])]

theorem node283_37 : Proves bank283 ![0,18,2,3,4,6,7,8,17,10,11,22,13,14,15,16] :=
  terminal (l := factor283_21) (by decide +kernel)

theorem node283_38 : Proves bank283 ![0,18,2,3,4,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {2,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,3,4,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 22 = ![0,18,22,3,4,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_36
  · have he : Function.update (![0,18,2,3,4,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 22 = ![0,18,2,3,4,6,7,8,17,10,11,22,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_37

def factor283_22 : List (Row 7) :=
  [(1,![0,0,1,-1,0,0,0]),
    (1,![-4165,-1226,3383,1266,2209,-9432,2752]),
    (1,![-8486,-8136,-5092,7056,-1433,1675,-6563]),
    (1,![-3256,5680,-7911,-6970,9645,-2863,-7022])]

theorem node283_39 : Proves bank283 ![0,1,19,3,4,6,7,8,17,18,11,12,13,14,15,16] :=
  terminal (l := factor283_22) (by decide +kernel)

def factor283_23 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,0]),
    (1,![-4877,-1393,2383,809,2300,-9245,1183]),
    (1,![-8221,-4358,-8267,1847,1802,2262,-9459]),
    (1,![-2931,-8890,5092,9793,-9561,3062,3015])]

theorem node283_40 : Proves bank283 ![0,1,2,3,4,6,7,8,17,18,11,12,13,14,19,16] :=
  terminal (l := factor283_23) (by decide +kernel)

theorem node283_41 : Proves bank283 ![0,1,2,3,4,6,7,8,17,18,11,12,13,14,15,16] := by
  refine divide (g := {2,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 19 = ![0,1,19,3,4,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_39
  · have he : Function.update (![0,1,2,3,4,6,7,8,17,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![0,1,2,3,4,6,7,8,17,18,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_40

theorem node283_42 : Proves bank283 ![0,1,2,3,4,6,7,8,17,10,11,12,13,14,15,16] := by
  refine divide (g := {1,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,2,3,4,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_38
  · have he : Function.update (![0,1,2,3,4,6,7,8,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,2,3,4,6,7,8,17,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_41

theorem node283_43 : Proves bank283 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 17 = ![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_35
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 8 17 = ![0,1,2,3,4,6,7,8,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_42

def factor283_24 : List (Row 7) :=
  [(1,![-643,212,2456,210,768,-4220,2675]),
    (1,![-6099,-9995,130,9995,-5765,36,133]),
    (1,![-7896,-75,-9691,84,8132,-9064,-9633])]

theorem node283_44 : Proves bank283 ![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15,16] :=
  terminal (l := factor283_24) (by decide +kernel)

def factor283_25 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,-1]),
    (1,![-643,212,2456,210,768,-4220,2675]),
    (1,![-6099,-9995,130,9995,-5765,36,133]),
    (1,![-7896,-75,-9691,84,8132,-9064,-9633])]

theorem node283_45 : Proves bank283 ![0,1,19,3,4,5,6,7,17,10,11,12,13,14,15,16] :=
  terminal (l := factor283_25) (by decide +kernel)

def factor283_26 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![-643,212,2456,210,768,-4220,2675]),
    (1,![-6099,-9995,130,9995,-5765,36,133]),
    (1,![-7896,-75,-9691,84,8132,-9064,-9633])]

theorem node283_46 : Proves bank283 ![0,1,22,3,4,5,6,7,17,10,11,12,13,14,19,16] :=
  terminal (l := factor283_26) (by decide +kernel)

def factor283_27 : List (Row 7) :=
  [(1,![-653,0,2426,0,653,-4149,2425]),
    (1,![-6986,-9998,0,9998,-6986,0,0]),
    (1,![-7122,0,-9699,0,7122,-9096,-9699])]

theorem node283_47 : Proves bank283 ![0,1,2,3,4,5,6,7,17,10,11,22,13,14,19,16] :=
  terminal (l := factor283_27) (by decide +kernel)

theorem node283_48 : Proves bank283 ![0,1,2,3,4,5,6,7,17,10,11,12,13,14,19,16] := by
  refine divide (g := {2,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,17,10,11,12,13,14,19,16] : Fin 16 → Fin 23) 2 22 = ![0,1,22,3,4,5,6,7,17,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_46
  · have he : Function.update (![0,1,2,3,4,5,6,7,17,10,11,12,13,14,19,16] : Fin 16 → Fin 23) 11 22 = ![0,1,2,3,4,5,6,7,17,10,11,22,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_47

theorem node283_49 : Proves bank283 ![0,1,2,3,4,5,6,7,17,10,11,12,13,14,15,16] := by
  refine divide (g := {2,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 19 = ![0,1,19,3,4,5,6,7,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_45
  · have he : Function.update (![0,1,2,3,4,5,6,7,17,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![0,1,2,3,4,5,6,7,17,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_48

theorem node283_50 : Proves bank283 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 17 = ![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_44
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 8 17 = ![0,1,2,3,4,5,6,7,17,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_49

def factor283_28 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,-1]),
    (1,![2283,0,-1226,0,-2283,9986,-1226]),
    (1,![-6383,0,-9923,0,6383,482,-9923]),
    (1,![-7349,-9998,0,9998,-7349,0,0])]

theorem node283_51 : Proves bank283 ![0,20,19,3,4,5,6,7,8,18,11,12,13,14,15,16] :=
  terminal (l := factor283_28) (by decide +kernel)

def factor283_29 : List (Row 7) :=
  [(1,![3051,607,-1142,-1418,-1533,9557,-1693]),
    (1,![-6641,335,-9919,-487,6594,157,-9837]),
    (1,![-6822,-9974,-525,9885,-7357,2932,-579])]

theorem node283_52 : Proves bank283 ![0,1,19,3,4,5,6,7,8,18,11,12,13,14,20,16] :=
  terminal (l := factor283_29) (by decide +kernel)

theorem node283_53 : Proves bank283 ![0,1,19,3,4,5,6,7,8,18,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,19,3,4,5,6,7,8,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 20 = ![0,20,19,3,4,5,6,7,8,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_51
  · have he : Function.update (![0,1,19,3,4,5,6,7,8,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 20 = ![0,1,19,3,4,5,6,7,8,18,11,12,13,14,20,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_52

def factor283_30 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,-1]),
    (1,![2968,573,-842,-1331,-1488,9552,-1405]),
    (1,![-6194,423,-9947,-577,6342,477,-9880]),
    (1,![-7266,-9973,-561,9892,-7585,2913,-612])]

theorem node283_54 : Proves bank283 ![0,1,2,3,4,5,6,7,8,18,11,12,13,14,19,16] :=
  terminal (l := factor283_30) (by decide +kernel)

theorem node283_55 : Proves bank283 ![0,1,2,3,4,5,6,7,8,18,11,12,13,14,15,16] := by
  refine divide (g := {2,14}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 19 = ![0,1,19,3,4,5,6,7,8,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_53
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,18,11,12,13,14,15,16] : Fin 16 → Fin 23) 14 19 = ![0,1,2,3,4,5,6,7,8,18,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_54

def factor283_31 : List (Row 7) :=
  [(1,![0,2,-2,3,0,0,2]),
    (1,![2283,0,-1226,0,-2283,9986,-1226]),
    (1,![-6383,0,-9923,0,6383,482,-9923]),
    (1,![-7349,-9998,0,9998,-7349,0,0])]

theorem node283_56 : Proves bank283 ![0,18,22,3,4,5,6,7,8,21,11,12,13,14,15,16] :=
  terminal (l := factor283_31) (by decide +kernel)

def factor283_32 : List (Row 7) :=
  [(1,![0,0,1,-1,0,0,-1]),
    (1,![1533,-607,-1693,1418,-3051,9557,-1142]),
    (1,![-6594,-335,-9837,487,6641,157,-9919]),
    (1,![-7357,-9974,579,9885,-6822,-2932,525])]

theorem node283_57 : Proves bank283 ![0,18,22,3,4,5,6,7,8,10,11,21,13,14,15,16] :=
  terminal (l := factor283_32) (by decide +kernel)

theorem node283_58 : Proves bank283 ![0,18,22,3,4,5,6,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {9,11}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,22,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 21 = ![0,18,22,3,4,5,6,7,8,21,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_56
  · have he : Function.update (![0,18,22,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 21 = ![0,18,22,3,4,5,6,7,8,10,11,21,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_57

def factor283_33 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,-1]),
    (1,![1488,-572,-1405,1332,-2968,9552,-842]),
    (1,![-6342,-423,-9880,577,6194,477,-9947]),
    (1,![-7585,-9973,612,9892,-7266,-2913,561])]

theorem node283_59 : Proves bank283 ![0,18,2,3,4,5,6,7,8,10,11,22,13,14,15,16] :=
  terminal (l := factor283_33) (by decide +kernel)

theorem node283_60 : Proves bank283 ![0,18,2,3,4,5,6,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {2,11}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 2 22 = ![0,18,22,3,4,5,6,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_58
  · have he : Function.update (![0,18,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 11 22 = ![0,18,2,3,4,5,6,7,8,10,11,22,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_59

theorem node283_61 : Proves bank283 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {9,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 9 18 = ![0,1,2,3,4,5,6,7,8,18,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_55
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 23) 1 18 = ![0,18,2,3,4,5,6,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node283_60

end

end QubitSettings.Seven.Census.Thirteen.Loss
