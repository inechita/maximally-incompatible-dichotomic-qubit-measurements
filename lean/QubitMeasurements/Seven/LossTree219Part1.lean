import QubitMeasurements.Seven.LossTree219Part0

/-! Coefficient subdivision for 219, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node219_38 : Proves bank219 ![0,1,2,13,4,5,7,8,9,10,11,12] := by
  refine divide (g := {2,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,4,5,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 15 = ![0,1,15,13,4,5,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_34
  · have he : Function.update (![0,1,2,13,4,5,7,8,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![0,1,2,13,4,5,7,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_37

theorem node219_39 : Proves bank219 ![0,1,2,3,4,5,7,8,9,10,11,12] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![0,1,13,3,4,5,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_33
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12] : Fin 12 → Fin 19) 3 13 = ![0,1,2,13,4,5,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_38

def factor219_22 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![-2245,1447,3020,-1342,4333,-9319,3912]),
    (1,![-1747,-8499,6299,7244,-7898,-1766,4306]),
    (1,![-9586,-5065,-7155,6761,4340,-3166,-8132])]

theorem node219_40 : Proves bank219 ![0,1,13,3,14,5,6,8,9,10,11,12] :=
  terminal (l := factor219_22) (by decide +kernel)

def factor219_23 : List (Row 7) :=
  [(1,![-2209,1226,2751,-1266,4165,-9432,3383]),
    (1,![1433,8136,-6563,-7055,8486,1675,-5092]),
    (1,![-9645,-5680,-7022,6970,3256,-2863,-7911])]

theorem node219_41 : Proves bank219 ![0,1,15,13,14,5,6,8,9,10,11,12] :=
  terminal (l := factor219_23) (by decide +kernel)

def factor219_24 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![2300,-1393,-1183,809,-4876,9245,-2383]),
    (1,![-1802,4358,-9459,-1847,8221,2262,-8267]),
    (1,![-9561,-8890,-3015,9793,-2931,-3062,-5092])]

theorem node219_42 : Proves bank219 ![0,1,2,13,14,5,6,8,9,10,11,15] :=
  terminal (l := factor219_24) (by decide +kernel)

theorem node219_43 : Proves bank219 ![0,1,2,13,14,5,6,8,9,10,11,12] := by
  refine divide (g := {2,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,14,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 2 15 = ![0,1,15,13,14,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_41
  · have he : Function.update (![0,1,2,13,14,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![0,1,2,13,14,5,6,8,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_42

theorem node219_44 : Proves bank219 ![0,1,2,3,14,5,6,8,9,10,11,12] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,14,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![0,1,13,3,14,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_40
  · have he : Function.update (![0,1,2,3,14,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 3 13 = ![0,1,2,13,14,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_43

def factor219_25 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![-3555,-670,3665,2310,2254,-9415,4372]),
    (1,![568,8955,-4586,-7646,8954,-3209,-1807]),
    (1,![-9327,-4394,-8093,6013,3836,-1012,-8808])]

theorem node219_45 : Proves bank219 ![0,14,13,3,4,5,6,8,9,10,11,12] :=
  terminal (l := factor219_25) (by decide +kernel)

def factor219_26 : List (Row 7) :=
  [(1,![-3595,-550,3074,2105,2305,-9550,3875]),
    (1,![204,8486,-5382,-7351,9410,-2953,-3220]),
    (1,![-9327,-5258,-7845,6441,2471,-200,-8636])]

theorem node219_46 : Proves bank219 ![0,14,18,13,4,5,6,8,9,10,11,12] :=
  terminal (l := factor219_26) (by decide +kernel)

def factor219_27 : List (Row 7) :=
  [(1,![4048,276,-1577,-2488,-2638,9631,-3023]),
    (1,![-2824,4748,-9152,-2235,8530,-928,-7134]),
    (1,![-8695,-8794,-3704,9422,-4500,2518,-6319])]

theorem node219_47 : Proves bank219 ![0,14,2,13,4,5,6,8,9,18,11,12] :=
  terminal (l := factor219_27) (by decide +kernel)

theorem node219_48 : Proves bank219 ![0,14,2,13,4,5,6,8,9,10,11,12] := by
  refine divide (g := {2,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,13,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 2 18 = ![0,14,18,13,4,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_46
  · have he : Function.update (![0,14,2,13,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 9 18 = ![0,14,2,13,4,5,6,8,9,18,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_47

theorem node219_49 : Proves bank219 ![0,14,2,3,4,5,6,8,9,10,11,12] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,3,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![0,14,13,3,4,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_45
  · have he : Function.update (![0,14,2,3,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 3 13 = ![0,14,2,13,4,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_48

theorem node219_50 : Proves bank219 ![0,1,2,3,4,5,6,8,9,10,11,12] := by
  refine divide (g := {4,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 4 14 = ![0,1,2,3,14,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_44
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,2,3,4,5,6,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_49

def factor219_28 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,0]),
    (1,![-4333,-1447,3912,1342,2245,-9319,3020]),
    (1,![-7898,-8499,-4306,7244,-1747,1766,-6299]),
    (1,![-4340,5065,-8132,-6761,9586,-3166,-7155])]

theorem node219_51 : Proves bank219 ![0,14,13,3,4,5,6,7,9,10,11,12] :=
  terminal (l := factor219_28) (by decide +kernel)

def factor219_29 : List (Row 7) :=
  [(1,![0,-2,1,-2,-1,0,-1]),
    (1,![-2254,670,4373,-2310,3554,-9415,3665]),
    (1,![-8953,-8955,-1807,7646,-568,-3209,-4587]),
    (1,![-3836,4394,-8808,-6013,9328,-1013,-8093])]

theorem node219_52 : Proves bank219 ![0,1,13,3,14,5,6,7,9,10,11,12] :=
  terminal (l := factor219_29) (by decide +kernel)

theorem node219_53 : Proves bank219 ![0,1,13,3,4,5,6,7,9,10,11,12] := by
  refine divide (g := {1,4}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,13,3,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,13,3,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_51
  · have he : Function.update (![0,1,13,3,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 4 14 = ![0,1,13,3,14,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_52

def factor219_30 : List (Row 7) :=
  [(1,![-4165,-1226,3383,1266,2209,-9432,2751]),
    (1,![-8486,-8136,-5092,7055,-1433,1675,-6563]),
    (1,![-3256,5680,-7911,-6970,9645,-2863,-7022])]

theorem node219_54 : Proves bank219 ![0,14,18,13,4,5,6,7,9,10,11,12] :=
  terminal (l := factor219_30) (by decide +kernel)

def factor219_31 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-4877,-1393,2383,809,2300,-9245,1183]),
    (1,![-8221,-4358,-8267,1847,1802,2262,-9459]),
    (1,![-2931,-8890,5092,9793,-9561,3062,3015])]

theorem node219_55 : Proves bank219 ![0,14,2,13,4,5,6,7,9,18,11,12] :=
  terminal (l := factor219_31) (by decide +kernel)

theorem node219_56 : Proves bank219 ![0,14,2,13,4,5,6,7,9,10,11,12] := by
  refine divide (g := {2,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,13,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 2 18 = ![0,14,18,13,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_54
  · have he : Function.update (![0,14,2,13,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 9 18 = ![0,14,2,13,4,5,6,7,9,18,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_55

def factor219_32 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2305,550,3875,-2105,3595,-9550,3074]),
    (1,![-9410,-8486,-3220,7351,-204,-2954,-5382]),
    (1,![-2471,5258,-8636,-6441,9327,-200,-7845])]

theorem node219_57 : Proves bank219 ![0,1,15,13,14,5,6,7,9,10,11,12] :=
  terminal (l := factor219_32) (by decide +kernel)

def factor219_33 : List (Row 7) :=
  [(1,![2638,-276,-3023,2488,-4048,9631,-1577]),
    (1,![-8530,-4748,-7134,2235,2824,-928,-9152]),
    (1,![-4500,-8794,6319,9422,-8695,-2518,3704])]

theorem node219_58 : Proves bank219 ![0,1,2,13,14,5,6,7,9,10,11,15] :=
  terminal (l := factor219_33) (by decide +kernel)

theorem node219_59 : Proves bank219 ![0,1,2,13,14,5,6,7,9,10,11,12] := by
  refine divide (g := {2,11}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,14,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 2 15 = ![0,1,15,13,14,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_57
  · have he : Function.update (![0,1,2,13,14,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 11 15 = ![0,1,2,13,14,5,6,7,9,10,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_58

theorem node219_60 : Proves bank219 ![0,1,2,13,4,5,6,7,9,10,11,12] := by
  refine divide (g := {1,4}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,13,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 1 14 = ![0,14,2,13,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_56
  · have he : Function.update (![0,1,2,13,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 4 14 = ![0,1,2,13,14,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_59

theorem node219_61 : Proves bank219 ![0,1,2,3,4,5,6,7,9,10,11,12] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 2 13 = ![0,1,13,3,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_53
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12] : Fin 12 → Fin 19) 3 13 = ![0,1,2,13,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node219_60

end

end QubitSettings.Seven.Census.Thirteen.Loss
