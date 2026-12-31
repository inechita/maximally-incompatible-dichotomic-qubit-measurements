import QubitMeasurements.Seven.LossTree1251Part0

/-! Coefficient subdivision for 1251, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node1251_6 : Proves book1251 ![0,18,2,11,4,5,6,7,8,9,10] := by
  refine divide (g := {3,4}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 13 = ![0,18,2,13,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_1
  · have he : Function.update (![0,18,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 13 = ![0,18,2,11,13,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_5

def factor1251_5 : List (Row 7) :=
  [(1,![2330,-1837,835,-2436,-4639,9161,-2806]),
    (1,![-2806,7387,-8755,-303,4120,3939,-3460]),
    (1,![-9309,-6482,4754,-9692,7840,-714,-8951])]

theorem node1251_7 : Proves book1251 ![0,16,2,11,18,5,6,7,12,9,10] :=
  terminal (l := factor1251_5) (by decide +kernel)

def factor1251_6 : List (Row 7) :=
  [(1,![2330,-1837,835,-2436,-4639,9161,-2806]),
    (1,![-2806,7387,-8755,-303,4120,3939,-3460]),
    (1,![-9309,-6482,4754,-9692,7840,-714,-8951])]

theorem node1251_8 : Proves book1251 ![0,16,2,12,18,5,6,7,17,9,10] :=
  terminal (l := factor1251_6) (by decide +kernel)

def factor1251_7 : List (Row 7) :=
  [(1,![1,2,1,-1,1,1,1]),
    (1,![3511,-4666,2805,-2112,-4018,7202,-952]),
    (1,![-4006,5061,-8948,-312,-1504,6897,-6720]),
    (1,![-8461,-7251,3467,-9767,9031,-720,-7342])]

theorem node1251_9 : Proves book1251 ![0,17,2,12,18,5,6,7,8,9,10] :=
  terminal (l := factor1251_7) (by decide +kernel)

def factor1251_8 : List (Row 7) :=
  [(1,![2390,-1776,581,-2750,-3815,9441,-2843]),
    (1,![2022,-9746,9971,-3773,177,-3246,2457]),
    (1,![-9495,-1350,-444,-8841,9240,546,-9265])]

theorem node1251_10 : Proves book1251 ![0,16,2,12,18,5,6,7,8,17,10] :=
  terminal (l := factor1251_8) (by decide +kernel)

theorem node1251_11 : Proves book1251 ![0,16,2,12,18,5,6,7,8,9,10] := by
  refine divide (g := {8,1,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,16,2,12,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 17 = ![0,16,2,12,18,5,6,7,17,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_8
  · have he : Function.update (![0,16,2,12,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 17 = ![0,17,2,12,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_9
  · have he : Function.update (![0,16,2,12,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 17 = ![0,16,2,12,18,5,6,7,8,17,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_10

def factor1251_9 : List (Row 7) :=
  [(1,![-1,-1,0,1,-1,0,0]),
    (1,![2390,-1776,581,-2750,-3815,9441,-2843]),
    (1,![2022,-9746,9971,-3773,177,-3246,2457]),
    (1,![-9495,-1350,-444,-8841,9240,546,-9265])]

theorem node1251_12 : Proves book1251 ![0,16,2,11,18,5,6,7,8,12,10] :=
  terminal (l := factor1251_9) (by decide +kernel)

theorem node1251_13 : Proves book1251 ![0,16,2,11,18,5,6,7,8,9,10] := by
  refine divide (g := {8,3,9}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,16,2,11,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 12 = ![0,16,2,11,18,5,6,7,12,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_7
  · have he : Function.update (![0,16,2,11,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 12 = ![0,16,2,12,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_11
  · have he : Function.update (![0,16,2,11,18,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 12 = ![0,16,2,11,18,5,6,7,8,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_12

theorem node1251_14 : Proves book1251 ![0,16,2,11,4,5,6,7,8,9,10] := by
  refine divide (g := {1,4}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,16,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 18 = ![0,18,2,11,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_6
  · have he : Function.update (![0,16,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 18 = ![0,16,2,11,18,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_13

theorem node1251_15 : Proves book1251 ![0,1,2,11,4,5,6,7,8,9,10] := by
  refine divide (g := {4,1}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 16 = ![0,1,2,11,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_0
  · have he : Function.update (![0,1,2,11,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 16 = ![0,16,2,11,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_14

def factor1251_10 : List (Row 7) :=
  [(1,![0,0,-1,1,0,0,0]),
    (1,![-563,3226,-3131,3525,3197,-7367,4639]),
    (1,![-7848,-8140,3928,1450,1103,-6628,-5028]),
    (1,![-6168,4826,-8645,-9243,9409,1328,-7291])]

theorem node1251_16 : Proves book1251 ![0,1,14,3,20,5,6,7,8,9,10] :=
  terminal (l := factor1251_10) (by decide +kernel)

def factor1251_11 : List (Row 7) :=
  [(1,![0,0,0,-1,1,0,1]),
    (1,![-2806,835,-1837,4639,2436,-9161,2330]),
    (1,![3460,8755,-7387,4120,-303,3939,2806]),
    (1,![-8951,4754,-6482,-7840,9692,714,-9309])]

theorem node1251_17 : Proves book1251 ![0,1,14,20,16,5,6,7,8,17,10] :=
  terminal (l := factor1251_11) (by decide +kernel)

def factor1251_12 : List (Row 7) :=
  [(1,![-592,3198,-3198,3585,3160,-7374,4573]),
    (1,![-7779,-8191,4015,1434,1036,-6629,-5000]),
    (1,![-6252,4758,-8580,-9223,9429,1285,-7352])]

theorem node1251_18 : Proves book1251 ![0,1,14,20,17,5,6,7,8,9,10] :=
  terminal (l := factor1251_12) (by decide +kernel)

def factor1251_13 : List (Row 7) :=
  [(1,![-2843,581,-1775,3815,2750,-9441,2390]),
    (1,![-2457,-9971,9746,177,-3773,-3246,-2022]),
    (1,![-9265,-444,-1350,-9240,8841,-546,-9495])]

theorem node1251_19 : Proves book1251 ![0,1,14,20,16,5,6,7,17,9,10] :=
  terminal (l := factor1251_13) (by decide +kernel)

theorem node1251_20 : Proves book1251 ![0,1,14,20,16,5,6,7,8,9,10] := by
  refine divide (g := {9,4,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,1,14,20,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 17 = ![0,1,14,20,16,5,6,7,8,17,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_17
  · have he : Function.update (![0,1,14,20,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 17 = ![0,1,14,20,17,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_18
  · have he : Function.update (![0,1,14,20,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 17 = ![0,1,14,20,16,5,6,7,17,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_19

theorem node1251_21 : Proves book1251 ![0,1,14,3,16,5,6,7,8,9,10] := by
  refine divide (g := {4,3}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,14,3,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 20 = ![0,1,14,3,20,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_16
  · have he : Function.update (![0,1,14,3,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 20 = ![0,1,14,20,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_20

def factor1251_14 : List (Row 7) :=
  [(1,![-2806,835,-1837,4639,2436,-9161,2330]),
    (1,![3460,8755,-7387,4120,-303,3939,2806]),
    (1,![-8951,4754,-6482,-7840,9692,714,-9309])]

theorem node1251_22 : Proves book1251 ![0,1,11,14,16,5,6,7,8,12,10] :=
  terminal (l := factor1251_14) (by decide +kernel)

def factor1251_15 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,-1]),
    (1,![-2806,835,-1837,4639,2436,-9161,2330]),
    (1,![3460,8755,-7387,4120,-303,3939,2806]),
    (1,![-8951,4754,-6482,-7840,9692,714,-9309])]

theorem node1251_23 : Proves book1251 ![0,1,12,14,16,5,6,7,8,17,10] :=
  terminal (l := factor1251_15) (by decide +kernel)

def factor1251_16 : List (Row 7) :=
  [(1,![-592,3198,-3198,3585,3160,-7374,4573]),
    (1,![-7779,-8191,4015,1434,1036,-6629,-5000]),
    (1,![-6252,4758,-8580,-9223,9429,1285,-7352])]

theorem node1251_24 : Proves book1251 ![0,1,12,14,17,5,6,7,8,9,10] :=
  terminal (l := factor1251_16) (by decide +kernel)

def factor1251_17 : List (Row 7) :=
  [(1,![-2843,581,-1775,3815,2750,-9441,2390]),
    (1,![-2457,-9971,9746,177,-3773,-3246,-2022]),
    (1,![-9265,-444,-1350,-9240,8841,-546,-9495])]

theorem node1251_25 : Proves book1251 ![0,1,12,14,16,5,6,7,17,9,10] :=
  terminal (l := factor1251_17) (by decide +kernel)

theorem node1251_26 : Proves book1251 ![0,1,12,14,16,5,6,7,8,9,10] := by
  refine divide (g := {9,4,8}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,1,12,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 17 = ![0,1,12,14,16,5,6,7,8,17,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_23
  · have he : Function.update (![0,1,12,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 4 17 = ![0,1,12,14,17,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_24
  · have he : Function.update (![0,1,12,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 17 = ![0,1,12,14,16,5,6,7,17,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_25

def factor1251_18 : List (Row 7) :=
  [(1,![0,-1,-1,0,0,0,0]),
    (1,![-2843,581,-1775,3815,2750,-9441,2390]),
    (1,![-2457,-9971,9746,177,-3773,-3246,-2022]),
    (1,![-9265,-444,-1351,-9240,8841,-546,-9495])]

theorem node1251_27 : Proves book1251 ![0,1,11,14,16,5,6,7,12,9,10] :=
  terminal (l := factor1251_18) (by decide +kernel)

theorem node1251_28 : Proves book1251 ![0,1,11,14,16,5,6,7,8,9,10] := by
  refine divide (g := {9,2,8}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,1,11,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 12 = ![0,1,11,14,16,5,6,7,8,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_22
  · have he : Function.update (![0,1,11,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 12 = ![0,1,12,14,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_26
  · have he : Function.update (![0,1,11,14,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 12 = ![0,1,11,14,16,5,6,7,12,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_27

theorem node1251_29 : Proves book1251 ![0,1,11,3,16,5,6,7,8,9,10] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,11,3,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 2 14 = ![0,1,14,3,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_21
  · have he : Function.update (![0,1,11,3,16,5,6,7,8,9,10] : Fin 11 → Fin 22) 3 14 = ![0,1,11,14,16,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_28

def factor1251_19 : List (Row 7) :=
  [(1,![-1628,-4852,-2373,851,-3766,3015,-4796]),
    (1,![-37,6917,-3757,-9143,5279,7375,-6258]),
    (1,![-9864,-5346,8956,-3954,7610,-6040,-6147])]

theorem node1251_30 : Proves book1251 ![0,18,14,3,4,5,6,7,21,9,10] :=
  terminal (l := factor1251_19) (by decide +kernel)

def factor1251_20 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![4797,2373,4852,-3766,851,3015,1628]),
    (1,![6258,3757,-6916,5279,-9143,7375,37]),
    (1,![-6147,8956,-5346,-7610,3954,6040,-9864])]

theorem node1251_31 : Proves book1251 ![0,18,14,3,4,5,6,7,8,21,10] :=
  terminal (l := factor1251_20) (by decide +kernel)

def factor1251_21 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![957,-6327,3537,-2171,-2592,4190,-2721]),
    (1,![5088,4820,6693,-4530,2723,2037,3442]),
    (1,![-2956,-5724,6511,772,3516,-8822,3181]),
    (1,![-8026,1984,-519,-8610,8571,651,-8402])]

theorem node1251_32 : Proves book1251 ![21,18,14,3,4,5,6,7,8,19,10] :=
  terminal (l := factor1251_21) (by decide +kernel)

def factor1251_22 : List (Row 7) :=
  [(1,![2237,-2477,4179,-1460,-1736,2963,-539]),
    (1,![3982,6887,4521,-2282,3836,-1547,5270]),
    (1,![-1797,-6605,5665,5024,-542,-9081,5035]),
    (1,![-8710,-1663,5473,-8209,9052,-2516,-6823])]

theorem node1251_33 : Proves book1251 ![21,18,14,3,4,5,6,7,19,9,10] :=
  terminal (l := factor1251_22) (by decide +kernel)

def factor1251_23 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![882,-4125,5310,-1755,-1626,2443,-1580]),
    (1,![3883,3067,-5759,-2338,-3921,9615,-3696]),
    (1,![-6071,-8227,-6209,3745,-3138,-1077,-5372]),
    (1,![-6874,2419,226,-8797,8491,614,-7413])]

theorem node1251_34 : Proves book1251 ![21,19,14,3,4,5,6,7,8,9,10] :=
  terminal (l := factor1251_23) (by decide +kernel)

theorem node1251_35 : Proves book1251 ![21,18,14,3,4,5,6,7,8,9,10] := by
  refine divide (g := {9,8,1}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 9 19 = ![21,18,14,3,4,5,6,7,8,19,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_32
  · have he : Function.update (![21,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 8 19 = ![21,18,14,3,4,5,6,7,19,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_33
  · have he : Function.update (![21,18,14,3,4,5,6,7,8,9,10] : Fin 11 → Fin 22) 1 19 = ![21,19,14,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node1251_34

end

end QubitSettings.Seven.Census.Thirteen.Loss
