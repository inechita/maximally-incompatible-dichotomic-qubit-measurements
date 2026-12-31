import QubitMeasurements.Seven.LossData611A

/-! Coefficient subdivision for 611A, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor611A_0 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-6167,2995,-8439,4170,4820,-5127,506]),
    (1,![-5529,-5933,2705,8999,-8752,-1829,3515]),
    (1,![-5600,-7469,-4629,-1263,366,8386,-9346])]

theorem node611A_0 : Proves bank611A ![15,3,4,5,6,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_0) (by decide +kernel)

def factor611A_1 : List (Row 7) :=
  [(1,![-6972,-624,-9815,1878,4525,-930,-4128]),
    (1,![-604,-9048,-46,359,-6209,8461,-6050]),
    (1,![-7141,-4208,1903,9813,-6398,-5245,6805])]

theorem node611A_1 : Proves bank611A ![2,15,4,5,6,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_1) (by decide +kernel)

theorem node611A_2 : Proves bank611A ![2,3,4,5,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {0,1}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 15 = ![15,3,4,5,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_0
  · have he : Function.update (![2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![2,15,4,5,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_1

def factor611A_2 : List (Row 7) :=
  [(1,![-6167,-5127,-8439,4170,-506,2995,-4820]),
    (1,![-5529,-1829,2705,8999,-3516,-5933,8752]),
    (1,![5600,-8386,4629,1263,-9346,7469,366])]

theorem node611A_3 : Proves bank611A ![0,2,4,5,6,7,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_2) (by decide +kernel)

def factor611A_3 : List (Row 7) :=
  [(1,![-6972,-930,-9815,1878,4128,-624,-4525]),
    (1,![-604,8461,-46,359,6050,-9048,6209]),
    (1,![-7141,-5245,1903,9813,-6805,-4208,6398])]

theorem node611A_4 : Proves bank611A ![16,2,4,5,6,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_3) (by decide +kernel)

theorem node611A_5 : Proves bank611A ![0,2,4,5,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,2,4,5,6,7,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_3
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,2,4,5,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_4

def factor611A_4 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-5578,-6999,149,6389,-5890,-127,86]),
    (1,![-4991,-5854,-1991,-6110,4829,1516,-9858]),
    (1,![-6629,4086,-9797,4670,6476,-9882,1667])]

theorem node611A_6 : Proves bank611A ![0,15,3,4,6,7,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_4) (by decide +kernel)

def factor611A_5 : List (Row 7) :=
  [(1,![0,0,-1,0,0,1,0]),
    (1,![1580,4661,2277,5580,-1745,-7478,9707]),
    (1,![-6778,1309,-9733,2074,6274,-6600,-2390]),
    (1,![-7178,-8748,201,8032,-7586,697,-123])]

theorem node611A_7 : Proves bank611A ![16,15,3,4,6,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_5) (by decide +kernel)

theorem node611A_8 : Proves bank611A ![0,15,3,4,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,15,3,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,15,3,4,6,7,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_6
  · have he : Function.update (![0,15,3,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,15,3,4,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_7

def factor611A_6 : List (Row 7) :=
  [(1,![0,0,-1,0,0,1,0]),
    (1,![-5786,-8984,-3039,1761,-2085,1540,-4764]),
    (1,![353,2381,-5525,-7988,8213,1257,-7533]),
    (1,![-8146,3685,-7759,5749,5306,-9798,4528])]

theorem node611A_9 : Proves bank611A ![0,2,15,4,6,7,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_6) (by decide +kernel)

def factor611A_7 : List (Row 7) :=
  [(1,![-6714,-1835,-9787,1281,3776,21,-5151]),
    (1,![-541,8772,-1556,64,6828,-8705,5524]),
    (1,![-7388,-4432,1327,9915,-6251,-4918,6551])]

theorem node611A_10 : Proves bank611A ![16,2,15,4,6,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_7) (by decide +kernel)

theorem node611A_11 : Proves bank611A ![0,2,15,4,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,15,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,2,15,4,6,7,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_9
  · have he : Function.update (![0,2,15,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,2,15,4,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_10

theorem node611A_12 : Proves bank611A ![0,2,3,4,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {1,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![0,15,3,4,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_8
  · have he : Function.update (![0,2,3,4,6,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 2 15 = ![0,2,15,4,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_11

def factor611A_8 : List (Row 7) :=
  [(1,![-5578,-127,149,6388,-86,-6999,5890]),
    (1,![-4991,1516,-1991,-6110,9858,-5854,-4829]),
    (1,![-6628,-9882,-9797,4671,-1667,4086,-6476])]

theorem node611A_13 : Proves bank611A ![0,15,3,4,5,7,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_8) (by decide +kernel)

def factor611A_9 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![-5786,1540,-3039,1761,4764,-8984,2085]),
    (1,![-353,-1257,5525,7988,-7533,-2381,8213]),
    (1,![-8146,-9798,-7759,5749,-4528,3685,-5306])]

theorem node611A_14 : Proves bank611A ![16,15,3,4,5,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_9) (by decide +kernel)

theorem node611A_15 : Proves bank611A ![0,15,3,4,5,7,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,15,3,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,15,3,4,5,7,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_13
  · have he : Function.update (![0,15,3,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,15,3,4,5,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_14

def factor611A_10 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,0]),
    (1,![1580,-7478,2277,5580,-9707,4661,1745]),
    (1,![-6778,-6600,-9733,2074,2390,1309,-6274]),
    (1,![-7178,697,201,8032,123,-8748,7586])]

theorem node611A_16 : Proves bank611A ![0,2,15,4,5,7,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_10) (by decide +kernel)

def factor611A_11 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-6714,21,-9787,1281,5151,-1835,-3776]),
    (1,![-541,-8705,-1556,64,-5524,8772,-6828]),
    (1,![-7388,-4918,1327,9915,-6551,-4432,6251])]

theorem node611A_17 : Proves bank611A ![16,2,15,4,5,7,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_11) (by decide +kernel)

theorem node611A_18 : Proves bank611A ![0,2,15,4,5,7,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,15,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,2,15,4,5,7,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_16
  · have he : Function.update (![0,2,15,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,2,15,4,5,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_17

theorem node611A_19 : Proves bank611A ![0,2,3,4,5,7,8,9,10,11,12,13,14] := by
  refine divide (g := {1,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![0,15,3,4,5,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_15
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 2 15 = ![0,2,15,4,5,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_18

def factor611A_12 : List (Row 7) :=
  [(1,![-1,0,0,-1,0,0,0]),
    (1,![-2882,-5264,7881,3274,-3148,-5264,3149]),
    (1,![0,8083,0,0,7360,-8083,7360]),
    (1,![-9574,-2630,-6152,9447,5990,-2629,-5990])]

theorem node611A_20 : Proves bank611A ![0,15,3,4,5,6,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_12) (by decide +kernel)

def factor611A_13 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![2996,1950,-6351,-4516,2486,7783,-6745]),
    (1,![-4924,3544,-7280,4088,8039,-5358,-264]),
    (1,![-8170,-9143,-2575,7928,-5399,3268,-7375])]

theorem node611A_21 : Proves bank611A ![16,15,3,4,5,6,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_13) (by decide +kernel)

theorem node611A_22 : Proves bank611A ![0,15,3,4,5,6,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,15,3,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,15,3,4,5,6,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_20
  · have he : Function.update (![0,15,3,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,15,3,4,5,6,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_21

def factor611A_14 : List (Row 7) :=
  [(1,![1,0,0,1,-1,0,0]),
    (1,![-2996,-7783,6351,4516,-6745,-1950,2486]),
    (1,![-4923,-5358,-7280,4088,264,3544,-8039]),
    (1,![-8170,3268,-2575,7928,7375,-9143,5399])]

theorem node611A_23 : Proves bank611A ![0,2,15,4,5,6,8,16,10,11,12,13,14] :=
  terminal (l := factor611A_14) (by decide +kernel)

def factor611A_15 : List (Row 7) :=
  [(1,![1,0,0,1,0,0,0]),
    (1,![-3044,1786,-9977,1905,4715,1786,-4715]),
    (1,![-9523,-4158,-646,9815,-4165,-4158,4165]),
    (1,![0,-8915,0,0,-7770,8915,-7771])]

theorem node611A_24 : Proves bank611A ![16,2,15,4,5,6,8,9,10,11,12,13,14] :=
  terminal (l := factor611A_15) (by decide +kernel)

theorem node611A_25 : Proves bank611A ![0,2,15,4,5,6,8,9,10,11,12,13,14] := by
  refine divide (g := {7,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,15,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 7 16 = ![0,2,15,4,5,6,8,16,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_23
  · have he : Function.update (![0,2,15,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,2,15,4,5,6,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_24

theorem node611A_26 : Proves bank611A ![0,2,3,4,5,6,8,9,10,11,12,13,14] := by
  refine divide (g := {1,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![0,15,3,4,5,6,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_22
  · have he : Function.update (![0,2,3,4,5,6,8,9,10,11,12,13,14] : Fin 13 → Fin 17) 2 15 = ![0,2,15,4,5,6,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_25

def factor611A_16 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,1]),
    (1,![-8987,-5292,882,4566,1299,-5292,-1299]),
    (1,![0,-8433,0,0,-6369,8433,-6369]),
    (1,![-4381,917,-9959,-8894,7597,917,-7597])]

theorem node611A_27 : Proves bank611A ![0,15,3,4,5,6,7,8,16,11,12,13,14] :=
  terminal (l := factor611A_16) (by decide +kernel)

def factor611A_17 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-1,-1,2,-1,0,-1,0]),
    (1,![-7300,-8201,-3507,3446,-1249,4,-3593]),
    (1,![-6509,5661,-4670,660,8352,-8546,2581]),
    (1,![2074,806,-8115,-9362,5352,5189,-8966])]

theorem node611A_28 : Proves bank611A ![0,2,15,4,5,6,7,8,16,11,12,13,14] :=
  terminal (l := factor611A_17) (by decide +kernel)

theorem node611A_29 : Proves bank611A ![0,2,3,4,5,6,7,8,16,11,12,13,14] := by
  refine divide (g := {1,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,16,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![0,15,3,4,5,6,7,8,16,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_27
  · have he : Function.update (![0,2,3,4,5,6,7,8,16,11,12,13,14] : Fin 13 → Fin 17) 2 15 = ![0,2,15,4,5,6,7,8,16,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_28

def factor611A_18 : List (Row 7) :=
  [(1,![-7300,4,-3507,3446,3593,-8201,1249]),
    (1,![-6509,-8546,-4670,660,-2581,5661,-8352]),
    (1,![2074,5189,-8115,-9362,8966,805,-5352])]

theorem node611A_30 : Proves bank611A ![16,15,3,4,5,6,7,8,9,11,12,13,14] :=
  terminal (l := factor611A_18) (by decide +kernel)

def factor611A_19 : List (Row 7) :=
  [(1,![-7925,-1649,-8776,2652,3353,-1649,-3353]),
    (1,![0,-8697,0,0,-6263,8697,-6263]),
    (1,![-6096,-4648,4789,9640,-7035,-4648,7035])]

theorem node611A_31 : Proves bank611A ![16,2,15,4,5,6,7,8,9,11,12,13,14] :=
  terminal (l := factor611A_19) (by decide +kernel)

theorem node611A_32 : Proves bank611A ![16,2,3,4,5,6,7,8,9,11,12,13,14] := by
  refine divide (g := {1,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![16,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 13 → Fin 17) 1 15 = ![16,15,3,4,5,6,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_30
  · have he : Function.update (![16,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 13 → Fin 17) 2 15 = ![16,2,15,4,5,6,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_31

end

end QubitSettings.Seven.Census.Thirteen.Loss
