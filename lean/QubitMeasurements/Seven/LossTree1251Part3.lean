import QubitMeasurements.Seven.LossTree1251Part2

/-! Coefficient subdivision for 1251, part 3. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node1251_69 : Proves book1251 ![0,20,11,14,18,5,6,7,8,9,10] := by
  refine divide (g := {8,9,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,20,11,14,18,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_63
  · have he : Function.update (![0,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,20,11,14,18,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_64
  · have he : Function.update (![0,20,11,14,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,20,11,14,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_68

theorem node1251_70 : Proves book1251 ![0,20,11,3,18,5,6,7,8,9,10] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,20,11,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 14 = ![0,20,14,3,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_62
  · have he : Function.update (![0,20,11,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 14 = ![0,20,11,14,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_69

def factor1251_46 : List (Row 7) :=
  [(1,![1407,-3553,2092,-874,-4418,5020,-3260]),
    (1,![-617,-7561,6178,7286,-4877,-7615,4867]),
    (1,![-9879,-5492,7577,-6790,7527,-4095,-8102])]

theorem node1251_71 : Proves book1251 ![0,16,11,20,18,5,6,7,21,9,10] :=
  terminal (l := factor1251_46) (by decide +kernel)

def factor1251_47 : List (Row 7) :=
  [(1,![0,-1,-1,0,0,0,0]),
    (1,![-3260,2092,-3553,4418,874,-5020,1407]),
    (1,![4867,6178,-7561,4877,-7286,7615,-617]),
    (1,![-8102,7577,-5492,-7527,6790,4095,-9879])]

theorem node1251_72 : Proves book1251 ![0,16,11,20,18,5,6,7,8,21,10] :=
  terminal (l := factor1251_47) (by decide +kernel)

def factor1251_48 : List (Row 7) :=
  [(1,![-2287,-281,-2797,1453,-129,-1545,-922]),
    (1,![270,5479,-174,-606,4171,-3983,3322]),
    (1,![-90,7126,-5987,-4369,2225,8579,-5364]),
    (1,![-9729,-4368,7501,-8854,8809,-2847,-7701])]

theorem node1251_73 : Proves book1251 ![21,16,11,20,18,5,6,7,19,9,10] :=
  terminal (l := factor1251_48) (by decide +kernel)

def factor1251_49 : List (Row 7) :=
  [(1,![3265,5744,3445,-3025,3743,-352,3616]),
    (1,![3324,-2691,3790,-4256,-2563,8270,-2441]),
    (1,![-1227,-7620,8472,-1435,1728,-5597,1608]),
    (1,![-8760,1291,-1400,-8404,8741,353,-8851])]

theorem node1251_74 : Proves book1251 ![21,16,11,20,18,5,6,7,8,19,10] :=
  terminal (l := factor1251_49) (by decide +kernel)

def factor1251_50 : List (Row 7) :=
  [(1,![-2015,-2496,-5695,3270,-4204,2795,-3549]),
    (1,![-4013,-5501,1535,3785,40,-8443,477]),
    (1,![631,-7966,7742,-3477,-3292,4561,-2891]),
    (1,![-8911,107,-2287,-7928,8453,-267,-8876])]

theorem node1251_75 : Proves book1251 ![21,16,11,20,19,5,6,7,8,9,10] :=
  terminal (l := factor1251_50) (by decide +kernel)

theorem node1251_76 : Proves book1251 ![21,16,11,20,18,5,6,7,8,9,10] := by
  refine divide (g := {8,9,4}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 19 = ![21,16,11,20,18,5,6,7,19,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_73
  · have he : Function.update (![21,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 19 = ![21,16,11,20,18,5,6,7,8,19,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_74
  · have he : Function.update (![21,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 19 = ![21,16,11,20,19,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_75

theorem node1251_77 : Proves book1251 ![0,16,11,20,18,5,6,7,8,9,10] := by
  refine divide (g := {8,9,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 21 = ![0,16,11,20,18,5,6,7,21,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_71
  · have he : Function.update (![0,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 21 = ![0,16,11,20,18,5,6,7,8,21,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_72
  · have he : Function.update (![0,16,11,20,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 0 21 = ![21,16,11,20,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_76

theorem node1251_78 : Proves book1251 ![0,16,11,3,18,5,6,7,8,9,10] := by
  refine divide (g := {1,3}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,16,11,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 20 = ![0,20,11,3,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_70
  · have he : Function.update (![0,16,11,3,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 20 = ![0,16,11,20,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_77

theorem node1251_79 : Proves book1251 ![0,16,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {1,4}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,16,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 18 = ![0,18,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_55
  · have he : Function.update (![0,16,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 18 = ![0,16,11,3,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_78

theorem node1251_80 : Proves book1251 ![0,1,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {4,1}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 16 = ![0,1,11,3,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_29
  · have he : Function.update (![0,1,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 16 = ![0,16,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_79

theorem node1251_81 : Proves book1251 ![0,1,2,3,4,5,6,7,8,9,10] := by
  refine divide (g := {3,2}) (t := 11) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 11 = ![0,1,2,11,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_15
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 11 = ![0,1,11,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_80

end

end QubitSettings.Seven.Census.Thirteen.Loss
