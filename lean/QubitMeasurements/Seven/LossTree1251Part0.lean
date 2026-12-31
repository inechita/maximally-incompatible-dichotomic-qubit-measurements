import QubitMeasurements.Seven.LossData1251

/-! Coefficient subdivision for 1251, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor1251_0 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![0,0,0,0,1,0,0]),
    (1,![-1907,-119,119,2798,2798,-9809,1907]),
    (1,![-257,9792,-9792,3633,3633,1934,257]),
    (1,![-9811,-2014,-2014,-8885,8885,0,-9811])]

theorem node1251_0 : Proves book1251 ![0,1,2,11,16,5,6,7,8,9,10] :=
  terminal (l := factor1251_0) (by decide +kernel)

def factor1251_1 : List (Row 7) :=
  [(1,![1,1,1,-1,1,1,0]),
    (1,![3511,-4666,2805,-2112,-4018,7202,-952]),
    (1,![-4006,5061,-8948,-312,-1504,6897,-6720]),
    (1,![-8461,-7251,3467,-9767,9031,-720,-7341])]

theorem node1251_1 : Proves book1251 ![0,18,2,13,4,5,6,7,8,9,10] :=
  terminal (l := factor1251_1) (by decide +kernel)

def factor1251_2 : List (Row 7) :=
  [(1,![2330,-1837,835,-2436,-4639,9161,-2806]),
    (1,![-2806,7387,-8755,-303,4120,3939,-3460]),
    (1,![-9309,-6482,4754,-9692,7840,-714,-8951])]

theorem node1251_2 : Proves book1251 ![0,18,2,11,13,5,6,7,12,9,10] :=
  terminal (l := factor1251_2) (by decide +kernel)

def factor1251_3 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![6,14,6,-9,8,6,3]),
    (1,![3510,-4665,2804,-2113,-4018,7203,-952]),
    (1,![-4006,5062,-8948,-312,-1504,6896,-6720]),
    (1,![-8461,-7251,3467,-9767,9031,-720,-7342])]

theorem node1251_3 : Proves book1251 ![0,18,2,12,13,5,6,7,8,9,10] :=
  terminal (l := factor1251_3) (by decide +kernel)

def factor1251_4 : List (Row 7) :=
  [(1,![1,1,0,-1,0,0,0]),
    (1,![2390,-1775,581,-2750,-3815,9441,-2843]),
    (1,![2022,-9746,9971,-3773,177,-3246,2457]),
    (1,![-9495,-1350,-444,-8841,9240,546,-9265])]

theorem node1251_4 : Proves book1251 ![0,18,2,11,13,5,6,7,8,12,10] :=
  terminal (l := factor1251_4) (by decide +kernel)

theorem node1251_5 : Proves book1251 ![0,18,2,11,13,5,6,7,8,9,10] := by
  refine divide (g := {8,3,9}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,18,2,11,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 12 = ![0,18,2,11,13,5,6,7,12,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_2
  · have he : Function.update (![0,18,2,11,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 12 = ![0,18,2,12,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_3
  · have he : Function.update (![0,18,2,11,13,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 12 = ![0,18,2,11,13,5,6,7,8,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_4

end

end QubitSettings.Seven.Census.Thirteen.Loss
