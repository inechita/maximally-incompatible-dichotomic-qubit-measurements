import QubitMeasurements.Seven.LossData67

/-! Coefficient subdivision for 67, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor67_0 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![2425,-431,-2962,8676,-3271,-2991,6884]),
    (1,![-8859,-9448,3309,4943,-1810,-778,-3475]),
    (1,![-3950,3241,8958,-507,9273,-9508,6364])]

theorem node67_0 : Proves book67 ![17,1,2,3,4,5,6,7,13,9] :=
  terminal (l := factor67_0) (by decide +kernel)

def factor67_1 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,-1,0]),
    (1,![-3677,125,2320,-8999,4219,1850,-5057]),
    (1,![-8977,-8729,5684,4112,-100,-2035,774]),
    (1,![-2418,-4874,-7891,1438,-9063,9612,-8590])]

theorem node67_1 : Proves book67 ![17,1,2,3,4,13,6,7,11,9] :=
  terminal (l := factor67_1) (by decide +kernel)

def factor67_2 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![5386,698,-559,7908,-4361,-2122,7550]),
    (1,![-6660,-9700,-82,6085,-4607,593,-3227]),
    (1,![-5157,-2319,9982,621,7728,-9752,5705])]

theorem node67_2 : Proves book67 ![17,1,2,3,4,5,6,13,11,9] :=
  terminal (l := factor67_2) (by decide +kernel)

theorem node67_3 : Proves book67 ![17,1,2,3,4,5,6,7,11,9] := by
  refine divide (g := {8,5,7}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![17,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 8 13 = ![17,1,2,3,4,5,6,7,13,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_0
  · have he : Function.update (![17,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 5 13 = ![17,1,2,3,4,13,6,7,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_1
  · have he : Function.update (![17,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 7 13 = ![17,1,2,3,4,5,6,13,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_2

def factor67_3 : List (Row 7) :=
  [(1,![0,0,1,0,0,1,0]),
    (1,![-3677,125,2320,-8999,4219,1850,-5057]),
    (1,![-8977,-8729,5684,4112,-100,-2035,774]),
    (1,![-2418,-4874,-7891,1438,-9063,9612,-8590])]

theorem node67_4 : Proves book67 ![15,1,2,3,4,17,6,7,11,9] :=
  terminal (l := factor67_3) (by decide +kernel)

def factor67_4 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![5386,698,-559,7908,-4361,-2122,7550]),
    (1,![-6660,-9700,-82,6085,-4607,593,-3227]),
    (1,![-5157,-2319,9982,621,7728,-9752,5704])]

theorem node67_5 : Proves book67 ![15,1,2,3,4,5,6,17,11,9] :=
  terminal (l := factor67_4) (by decide +kernel)

theorem node67_6 : Proves book67 ![15,1,2,3,4,5,6,7,11,9] := by
  refine divide (g := {0,5,7}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![15,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 0 17 = ![17,1,2,3,4,5,6,7,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_3
  · have he : Function.update (![15,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 5 17 = ![15,1,2,3,4,17,6,7,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_4
  · have he : Function.update (![15,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 7 17 = ![15,1,2,3,4,5,6,17,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_5

end

end QubitSettings.Seven.Census.Thirteen.Loss
