import QubitMeasurements.Seven.LossData570

/-! Coefficient subdivision for 570, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor570_0 : List (Row 7) :=
  [(1,![0,-1,0,1,0,-1,0]),
    (1,![501,3698,-8858,7281,-4678,-3021,57]),
    (1,![-8829,-367,-4591,-6184,2545,-7388,-4889]),
    (1,![-4665,-9282,646,2951,-8461,6021,-8721])]

theorem node570_0 : Proves book570 ![0,20,11,3,4,5,6,7,8,9,28] :=
  terminal (l := factor570_0) (by decide +kernel)

def factor570_1 : List (Row 7) :=
  [(1,![0,1,0,0,0,1,0]),
    (1,![4786,7325,-3723,3799,-188,-1357,3615]),
    (1,![4909,-1760,8604,-3229,7391,-1342,9202]),
    (1,![-7277,6573,-3474,-8666,6730,-9814,-1490])]

theorem node570_1 : Proves book570 ![0,1,19,3,4,5,6,7,20,9,34] :=
  terminal (l := factor570_1) (by decide +kernel)

def factor570_2 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-6241,-6586,5635,-3363,1339,-508,-912]),
    (1,![4690,129,4811,-978,5842,-1762,9874]),
    (1,![-6246,7521,-6712,-9364,8002,-9828,-1278])]

theorem node570_2 : Proves book570 ![0,1,19,3,34,5,6,7,20,9,28] :=
  terminal (l := factor570_2) (by decide +kernel)

def factor570_3 : List (Row 7) :=
  [(1,![0,-1,0,0,0,-1,0]),
    (1,![5465,6603,-2033,2578,2531,-2354,7300]),
    (1,![-2074,6678,-9532,3476,-5713,-1356,-6825]),
    (1,![-8111,3431,-2228,-9013,7805,-9622,-277])]

theorem node570_3 : Proves book570 ![0,1,19,34,4,5,6,7,20,9,28] :=
  terminal (l := factor570_3) (by decide +kernel)

theorem node570_4 : Proves book570 ![0,1,19,3,4,5,6,7,20,9,28] := by
  refine divide (g := {10,4,3}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,1,19,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 10 34 = ![0,1,19,3,4,5,6,7,20,9,34] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_1
  · have he : Function.update (![0,1,19,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 4 34 = ![0,1,19,3,34,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_2
  · have he : Function.update (![0,1,19,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 3 34 = ![0,1,19,34,4,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_3

def factor570_4 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,0]),
    (1,![-6241,-6586,5635,-3363,1340,-508,-912]),
    (1,![4690,129,4812,-979,5842,-1762,9874]),
    (1,![-6246,7521,-6712,-9364,8002,-9828,-1278])]

theorem node570_5 : Proves book570 ![0,1,11,3,19,5,6,7,20,9,28] :=
  terminal (l := factor570_4) (by decide +kernel)

def factor570_5 : List (Row 7) :=
  [(1,![5465,6603,-2033,2578,2531,-2354,7300]),
    (1,![-2074,6678,-9532,3476,-5713,-1356,-6825]),
    (1,![-8111,3431,-2228,-9013,7805,-9622,-277])]

theorem node570_6 : Proves book570 ![0,1,11,19,4,5,6,7,20,9,28] :=
  terminal (l := factor570_5) (by decide +kernel)

theorem node570_7 : Proves book570 ![0,1,11,3,4,5,6,7,20,9,28] := by
  refine divide (g := {2,4,3}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,1,11,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 2 19 = ![0,1,19,3,4,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_4
  · have he : Function.update (![0,1,11,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 4 19 = ![0,1,11,3,19,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_5
  · have he : Function.update (![0,1,11,3,4,5,6,7,20,9,28] : Fin 11 → Fin 39) 3 19 = ![0,1,11,19,4,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_6

end

end QubitSettings.Seven.Census.Thirteen.Loss
