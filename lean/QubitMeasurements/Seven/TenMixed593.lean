import QubitMeasurements.Seven.TenMixedData593

/-! All six minima for (12,593). Each further pivot compares the full closed pair of cones, allowing equal coefficients. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Mixed

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def factor593_0 : List (Row 7) := [(1,![1,2,0,3,0,-1,0]), (1,![5,-3,0,0,-1,-2,-4]), (1,![-2560,-239,3275,-2056,3488,-9732,2491]), (1,![-9655,-6271,-6806,7058,1161,-2265,-6223]), (1,![-425,-7783,6550,6776,-9298,-357,7418])]

theorem node593_0 : Proves book593 ![0,19,3,4,5,6,17,18,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_0) (by decide +kernel)

def factor593_1 : List (Row 7) := [(1,![2,1,2,2,0,-1,-2]), (1,![1,4,-3,5,2,-1,5]), (1,![-3266,-1414,3066,-2559,3475,-9934,1675]), (1,![-8731,-3414,-8551,5139,2797,-1005,-8161]), (1,![-3615,-9290,4177,8185,-8948,-507,5528])]

theorem node593_1 : Proves book593 ![0,1,3,4,5,6,17,18,21,10,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_1) (by decide +kernel)

theorem node593_2 : Proves book593 ![0,1,3,4,5,6,17,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,17,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,3,4,5,6,17,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_0
  · have he : Function.update (![0,1,3,4,5,6,17,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,3,4,5,6,17,18,21,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_1

def factor593_3 : List (Row 7) := [(1,![1,0,2,1,0,0,-1]), (1,![-1,13,-3,11,0,-5,8]), (1,![-3900,-2295,3065,-2842,3497,-9986,1453]), (1,![-8722,-3622,-8348,5869,1830,-471,-7688]), (1,![-2945,-9032,4569,7579,-9186,160,6224])]

theorem node593_3 : Proves book593 ![0,1,3,4,5,6,7,18,21,10,11,12,13,14,17,16] :=
  Thirteen.Loss.terminal (l := factor593_3) (by decide +kernel)

theorem node593_4 : Proves book593 ![0,1,3,4,5,6,7,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {6,14}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,1,3,4,5,6,17,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_2
  · have he : Function.update (![0,1,3,4,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 17 = ![0,1,3,4,5,6,7,18,21,10,11,12,13,14,17,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_3

def factor593_5 : List (Row 7) := [(1,![-1,0,-1,-1,0,1,2]), (1,![-1,-4,2,-4,-1,0,-2]), (1,![-3956,-1419,3031,485,2289,-9574,3254]), (1,![-8385,-7793,-5719,8670,-1907,1285,-4438]), (1,![-3742,6100,-7620,-4955,9544,-2577,-8347])]

theorem node593_5 : Proves book593 ![21,24,3,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_5) (by decide +kernel)

def factor593_6 : List (Row 7) := [(1,![0,-2,-1,-1,1,1,2]), (1,![-2,-1,3,-1,1,1,-2]), (1,![-4089,-1022,2370,273,2557,-9744,2646]), (1,![-8424,-2708,-9214,4102,3016,141,-8629]), (1,![-3503,-9570,3072,9114,-9183,2234,4302])]

theorem node593_6 : Proves book593 ![21,1,3,4,5,6,7,18,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_6) (by decide +kernel)

theorem node593_7 : Proves book593 ![21,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,3,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_5
  · have he : Function.update (![21,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,3,4,5,6,7,18,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_6

theorem node593_8 : Proves book593 ![0,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {8,0}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,1,3,4,5,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_4
  · have he : Function.update (![0,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_7

def factor593_9 : List (Row 7) := [(1,![0,-1,-2,-1,0,0,2]), (1,![1,3,-2,3,0,-1,2]), (1,![-4079,-1626,3329,333,2428,-9537,3625]), (1,![-7869,-7889,-5415,8994,-2088,1239,-3589]), (1,![-4625,5923,-7717,-4354,9471,-2734,-8599])]

theorem node593_9 : Proves book593 ![21,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_9) (by decide +kernel)

def factor593_10 : List (Row 7) := [(1,![0,-1,-3,-2,0,1,2]), (1,![0,4,-2,3,0,-2,4]), (1,![-4642,-4278,3273,-716,2303,-9364,2363]), (1,![-6454,-7505,-4726,9593,-3328,2824,-2378]), (1,![-6062,5034,-8180,-2724,9142,-2073,-9419])]

theorem node593_10 : Proves book593 ![20,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_10) (by decide +kernel)

def factor593_11 : List (Row 7) := [(1,![0,0,-1,-1,0,0,1]), (1,![-1,-11,5,-10,-1,1,-8]), (1,![-1771,1185,3802,-2607,3901,-9051,3281]), (1,![-9018,-8416,-3484,8967,-619,-4214,-1553]), (1,![-3937,5265,-8565,-3573,9185,-527,-9316])]

theorem node593_11 : Proves book593 ![0,18,3,4,5,6,17,8,21,10,20,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_11) (by decide +kernel)

def factor593_12 : List (Row 7) := [(1,![-1,0,-2,-2,0,1,2]), (1,![0,-5,1,-4,-1,2,-4]), (1,![-3344,-2540,4122,-4382,4272,-9813,2264]), (1,![-8539,-7528,-4080,8580,-1631,-1744,-1510]), (1,![-3982,6070,-8144,-2674,8891,-790,-9620])]

theorem node593_12 : Proves book593 ![0,18,3,4,5,6,7,8,21,10,20,12,13,14,17,16] :=
  Thirteen.Loss.terminal (l := factor593_12) (by decide +kernel)

theorem node593_13 : Proves book593 ![0,18,3,4,5,6,7,8,21,10,20,12,13,14,15,16] := by
  refine divide (g := {6,14}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,3,4,5,6,7,8,21,10,20,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,18,3,4,5,6,17,8,21,10,20,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_11
  · have he : Function.update (![0,18,3,4,5,6,7,8,21,10,20,12,13,14,15,16] : Fin 16 → Fin 25) 14 17 = ![0,18,3,4,5,6,7,8,21,10,20,12,13,14,17,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_12

theorem node593_14 : Proves book593 ![0,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] := by
  refine divide (g := {0,10}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 20 = ![20,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_10
  · have he : Function.update (![0,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 10 20 = ![0,18,3,4,5,6,7,8,21,10,20,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_13

theorem node593_15 : Proves book593 ![0,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {0,8}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_9
  · have he : Function.update (![0,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,18,3,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_14

theorem node593_16 : Proves book593 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {7,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![0,1,3,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_8
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![0,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_15

theorem map593_2 :
    MapOK source593 core593 hot593 Finset.univ 2 (select book593 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,0,2,3,4,5,6,7,8,9,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_2 : Scarce source593 core593 hot593 Finset.univ 2 :=
  use_cone map593_2 payable593 node593_16

def factor593_18 : List (Row 7) := [(1,![0,0,-2,-1,-1,-1,1]), (1,![-1,-5,5,-7,-1,0,-4]), (1,![-4033,-1127,3482,1202,2245,-9467,2936]), (1,![-8392,-8379,-4789,7474,-1716,1445,-6153]), (1,![-3642,5337,-8056,-6531,9590,-2871,-7313])]

theorem node593_18 : Proves book593 ![21,24,2,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_18) (by decide +kernel)

def factor593_19 : List (Row 7) := [(1,![0,-1,-2,-1,-1,0,2]), (1,![-1,-3,3,-5,-1,0,-2]), (1,![-4191,-900,2922,743,2544,-9670,2299]), (1,![-8528,-4099,-8512,2691,2634,212,-9226]), (1,![-3110,-9074,4355,9600,-9303,2533,3091])]

theorem node593_19 : Proves book593 ![21,1,2,4,5,6,7,18,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_19) (by decide +kernel)

theorem node593_20 : Proves book593 ![21,1,2,4,5,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,2,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_18
  · have he : Function.update (![21,1,2,4,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,2,4,5,6,7,18,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_19

def factor593_21 : List (Row 7) := [(1,![-3,-3,-7,-4,-3,0,8]), (1,![3,20,-16,28,5,-2,11]), (1,![-4201,-1335,3884,1268,2258,-9363,3094]), (1,![-7947,-8580,-4256,7497,-1863,1586,-6062]), (1,![-4377,4956,-8171,-6492,9560,-3126,-7324])]

theorem node593_21 : Proves book593 ![21,18,2,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_21) (by decide +kernel)

theorem node593_22 : Proves book593 ![21,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {7,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![21,1,2,4,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_20
  · have he : Function.update (![21,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![21,18,2,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_21

def factor593_23 : List (Row 7) := [(1,![-2,-1,-2,-2,0,1,3]), (1,![-1,-7,4,-10,-3,3,-5]), (1,![-3069,-1094,4449,-2279,3003,-9775,2798]), (1,![-9113,-8446,-3734,7655,-1109,-1591,-5497]), (1,![-2738,5237,-8138,-6014,9472,-1371,-7869])]

theorem node593_23 : Proves book593 ![0,19,2,4,5,6,7,18,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_23) (by decide +kernel)

def factor593_24 : List (Row 7) := [(1,![-1,-1,-2,-1,-1,0,2]), (1,![0,-3,3,-5,-1,1,-3]), (1,![-3401,-874,3985,-2032,3310,-9893,2281]), (1,![-8556,-4160,-7769,2873,3178,-1442,-9084]), (1,![-3897,-9050,4870,9358,-8883,14,3499])]

theorem node593_24 : Proves book593 ![0,1,2,4,5,6,7,18,21,10,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_24) (by decide +kernel)

theorem node593_25 : Proves book593 ![0,1,2,4,5,6,7,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,2,4,5,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_23
  · have he : Function.update (![0,1,2,4,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,2,4,5,6,7,18,21,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_24

def factor593_26 : List (Row 7) := [(1,![-2,-2,-4,-3,-1,1,4]), (1,![1,-13,10,-19,-5,10,-13]), (1,![-3814,-2859,5596,-2643,2213,-9576,3110]), (1,![-8245,-8527,-3058,7657,-1961,-269,-5374]), (1,![-4176,4368,-7700,-5861,9551,-2861,-7837])]

theorem node593_26 : Proves book593 ![0,18,2,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_26) (by decide +kernel)

theorem node593_27 : Proves book593 ![0,1,2,4,5,6,7,8,21,10,11,12,13,14,15,16] := by
  refine divide (g := {7,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![0,1,2,4,5,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_25
  · have he : Function.update (![0,1,2,4,5,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![0,18,2,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_26

theorem node593_28 : Proves book593 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {0,8}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_22
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,1,2,4,5,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_27

theorem map593_3 :
    MapOK source593 core593 hot593 Finset.univ 3 (select book593 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,0,3,4,5,6,7,8,9,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_3 : Scarce source593 core593 hot593 Finset.univ 3 :=
  use_cone map593_3 payable593 node593_28

def factor593_30 : List (Row 7) := [(1,![-2,-1,-2,-2,1,1,3]), (1,![-1,3,-2,4,1,-3,5]), (1,![-1891,-4000,5456,-3068,265,-7882,1898]), (1,![-6634,-9126,-1480,9458,-5765,1060,-1091]), (1,![-7237,823,-8246,-1042,8165,-6059,-9755])]

theorem node593_30 : Proves book593 ![0,18,2,3,5,6,7,8,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_30) (by decide +kernel)

def factor593_31 : List (Row 7) := [(1,![1,1,0,1,-2,-1,-2]), (1,![0,-1,-6,-4,-5,-2,3]), (1,![-1,15,-6,20,4,-10,16]), (1,![-1641,-3378,4568,-1394,-123,-7147,1744]), (1,![-6372,-9262,-2338,9735,-4675,2028,-2052]), (1,![-7527,1661,-8581,-1800,8837,-6691,-9629])]

theorem node593_31 : Proves book593 ![21,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_31) (by decide +kernel)

theorem node593_32 : Proves book593 ![0,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {8,0}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,18,2,3,5,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_30
  · have he : Function.update (![0,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_31

def factor593_33 : List (Row 7) := [(1,![-1,-1,-1,-2,0,1,2]), (1,![0,-3,3,-4,0,3,-5]), (1,![-1624,-3322,4537,-1354,-101,-7169,1774]), (1,![-6376,-9284,-2313,9743,-4687,2003,-2042]), (1,![-7528,1654,-8604,-1790,8831,-6675,-9625])]

theorem node593_33 : Proves book593 ![21,24,2,3,5,6,7,18,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_33) (by decide +kernel)

def factor593_34 : List (Row 7) := [(1,![-1,4,3,2,-1,0,-2]), (1,![-3,-16,16,-20,-2,0,-16]), (1,![-1496,-502,3010,506,745,-8623,3030]), (1,![-9097,-9074,-4134,9072,-3586,-566,-4132]), (1,![-3869,4168,-8591,-4171,9303,-5029,-8585])]

theorem node593_34 : Proves book593 ![21,1,2,3,5,6,7,18,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_34) (by decide +kernel)

theorem node593_35 : Proves book593 ![21,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,2,3,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_33
  · have he : Function.update (![21,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,2,3,5,6,7,18,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_34

def factor593_36 : List (Row 7) := [(1,![-1,0,-1,-1,0,0,1]), (1,![0,1,-1,2,0,-1,2]), (1,![-1686,-2667,4873,-2501,803,-8561,2090]), (1,![-6453,-9630,-585,9674,-6145,436,-404]), (1,![-7448,343,-8710,-346,7845,-5147,-9769])]

theorem node593_36 : Proves book593 ![0,19,2,3,5,6,7,18,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_36) (by decide +kernel)

def factor593_37 : List (Row 7) := [(1,![0,-1,-1,-1,0,0,1]), (1,![0,-2,2,-2,0,2,-3]), (1,![-1448,-2020,4527,-2295,853,-8732,1874]), (1,![-6904,-9792,-118,9731,-6964,112,9]), (1,![-7086,6,-8914,34,7123,-4868,-9821])]

theorem node593_37 : Proves book593 ![0,1,2,3,5,6,7,18,21,10,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_37) (by decide +kernel)

theorem node593_38 : Proves book593 ![0,1,2,3,5,6,7,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,2,3,5,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_36
  · have he : Function.update (![0,1,2,3,5,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,2,3,5,6,7,18,21,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_37

theorem node593_39 : Proves book593 ![0,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {0,8}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_35
  · have he : Function.update (![0,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,1,2,3,5,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_38

theorem node593_40 : Proves book593 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,7}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![0,18,2,3,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_32
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![0,1,2,3,5,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_39

theorem map593_4 :
    MapOK source593 core593 hot593 Finset.univ 4 (select book593 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,0,4,5,6,7,8,9,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_4 : Scarce source593 core593 hot593 Finset.univ 4 :=
  use_cone map593_4 payable593 node593_40

def factor593_42 : List (Row 7) := [(1,![1,1,3,2,1,0,-3]), (1,![2,14,-8,18,2,-1,11]), (1,![-2657,236,3177,-1474,3785,-9674,3187]), (1,![-1401,-8300,6171,7216,-8773,-703,4920]), (1,![-9536,-5569,-7196,6761,2943,-2427,-8099])]

theorem node593_42 : Proves book593 ![0,19,2,3,4,6,17,18,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_42) (by decide +kernel)

def factor593_43 : List (Row 7) := [(1,![1,0,2,1,1,0,-1]), (1,![-1,10,-6,14,4,-3,12]), (1,![3758,1861,-3048,2326,-3308,9979,-1634]), (1,![1646,-5640,8281,3548,-9070,412,7839]), (1,![9118,8043,4701,-9053,2598,455,5986])]

theorem node593_43 : Proves book593 ![0,1,2,3,4,6,17,18,21,10,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_43) (by decide +kernel)

theorem node593_44 : Proves book593 ![0,1,2,3,4,6,17,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,17,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,2,3,4,6,17,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_42
  · have he : Function.update (![0,1,2,3,4,6,17,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,2,3,4,6,17,18,21,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_43

def factor593_45 : List (Row 7) := [(1,![2,-1,-3,-1,-2,-2,0]), (1,![0,-5,3,-6,0,3,-5]), (1,![-4308,-2675,3144,-2574,3159,-9965,1407]), (1,![1143,-6174,7860,3765,-9193,789,7312]), (1,![-8949,-7395,-5319,8897,-2341,194,-6672])]

theorem node593_45 : Proves book593 ![0,1,2,3,4,6,7,18,21,10,11,12,13,14,17,16] :=
  Thirteen.Loss.terminal (l := factor593_45) (by decide +kernel)

theorem node593_46 : Proves book593 ![0,1,2,3,4,6,7,18,21,10,11,12,13,14,15,16] := by
  refine divide (g := {6,14}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,1,2,3,4,6,17,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_44
  · have he : Function.update (![0,1,2,3,4,6,7,18,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 17 = ![0,1,2,3,4,6,7,18,21,10,11,12,13,14,17,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_45

def factor593_47 : List (Row 7) := [(1,![-1,0,-2,-1,-1,0,2]), (1,![0,4,-2,6,1,-1,4]), (1,![-3302,-794,3771,-1814,3630,-9746,3436]), (1,![-1610,-8774,5467,7330,-8520,110,3609]), (1,![-9299,-4728,-7473,6553,3767,-2228,-8668])]

theorem node593_47 : Proves book593 ![0,18,2,3,4,6,17,8,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_47) (by decide +kernel)

def factor593_48 : List (Row 7) := [(1,![1,1,3,1,1,0,-2]), (1,![-1,3,0,5,1,-2,4]), (1,![-5123,-4990,4256,-2497,2267,-9604,1897]), (1,![1453,8324,-3188,-7521,8667,-2743,-1171]), (1,![-8462,-2400,-8466,6096,4438,-454,-9746])]

theorem node593_48 : Proves book593 ![0,18,2,3,4,6,7,8,21,10,11,12,13,14,17,16] :=
  Thirteen.Loss.terminal (l := factor593_48) (by decide +kernel)

theorem node593_49 : Proves book593 ![0,18,2,3,4,6,7,8,21,10,11,12,13,14,15,16] := by
  refine divide (g := {6,14}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,2,3,4,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,18,2,3,4,6,17,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_47
  · have he : Function.update (![0,18,2,3,4,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 17 = ![0,18,2,3,4,6,7,8,21,10,11,12,13,14,17,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_48

theorem node593_50 : Proves book593 ![0,1,2,3,4,6,7,8,21,10,11,12,13,14,15,16] := by
  refine divide (g := {7,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![0,1,2,3,4,6,7,18,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_46
  · have he : Function.update (![0,1,2,3,4,6,7,8,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![0,18,2,3,4,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_49

def factor593_51 : List (Row 7) := [(1,![-1,-2,-3,-2,0,1,4]), (1,![-1,-7,4,-10,-2,0,-6]), (1,![-4006,-2152,3507,1012,1735,-9199,3148]), (1,![466,8725,-4221,-8112,9352,-3917,-2732]), (1,![-9148,-4382,-8357,5756,3080,-72,-9088])]

theorem node593_51 : Proves book593 ![21,24,2,3,4,6,7,18,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_51) (by decide +kernel)

def factor593_52 : List (Row 7) := [(1,![0,-1,-2,-1,-1,0,1]), (1,![-1,-2,3,-4,0,0,-3]), (1,![-4150,-1537,2773,605,2212,-9564,2651]), (1,![-4028,3910,-8956,-2461,8470,-1981,-8326]), (1,![-8155,-9073,-3473,9672,-4830,2139,-4859])]

theorem node593_52 : Proves book593 ![21,1,2,3,4,6,7,18,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_52) (by decide +kernel)

theorem node593_53 : Proves book593 ![21,1,2,3,4,6,7,18,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,3,4,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,2,3,4,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_51
  · have he : Function.update (![21,1,2,3,4,6,7,18,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,2,3,4,6,7,18,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_52

def factor593_54 : List (Row 7) := [(1,![-1,-1,-3,-2,0,1,3]), (1,![-3,-23,12,-31,-3,2,-18]), (1,![4110,2560,-3838,-1097,-1588,9002,-3293]), (1,![424,8855,-3679,-8230,9120,-4332,-1797]), (1,![9105,3871,8467,-5570,-3778,398,9267])]

theorem node593_54 : Proves book593 ![21,18,2,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_54) (by decide +kernel)

theorem node593_55 : Proves book593 ![21,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {7,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 18 = ![21,1,2,3,4,6,7,18,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_53
  · have he : Function.update (![21,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![21,18,2,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_54

theorem node593_56 : Proves book593 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {8,0}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,1,2,3,4,6,7,8,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_50
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_55

theorem map593_5 :
    MapOK source593 core593 hot593 Finset.univ 5 (select book593 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,4,0,5,6,7,8,9,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_5 : Scarce source593 core593 hot593 Finset.univ 5 :=
  use_cone map593_5 payable593 node593_56

def factor593_58 : List (Row 7) := [(1,![-1,0,-1,-2,0,0,2]), (1,![-1,-5,4,-6,-1,0,-4]), (1,![-2379,-1,1659,0,2379,-9998,1659]), (1,![-6798,0,-9859,0,6799,-37,-9859]), (1,![-6934,-9998,0,9998,-6934,1,0])]

theorem node593_58 : Proves book593 ![22,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_58) (by decide +kernel)

def factor593_59 : List (Row 7) := [(1,![0,0,0,1,1,0,1]), (1,![2,0,0,1,0,-1,-1]), (1,![2110,910,-2703,2451,-2844,9840,-716]), (1,![6135,-925,9614,309,-7492,-106,9955]), (1,![7607,9913,474,-9688,5978,1766,594])]

theorem node593_59 : Proves book593 ![0,19,2,3,4,5,6,17,21,10,11,12,13,14,22,16] :=
  Thirteen.Loss.terminal (l := factor593_59) (by decide +kernel)

theorem node593_60 : Proves book593 ![0,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] := by
  refine divide (g := {0,14}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 22 = ![22,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_58
  · have he : Function.update (![0,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 22 = ![0,19,2,3,4,5,6,17,21,10,11,12,13,14,22,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_59

def factor593_61 : List (Row 7) := [(1,![0,1,-2,-1,-3,-1,0]), (1,![0,-2,1,-3,-1,1,-2]), (1,![-2253,-1224,2803,-2596,2796,-9886,551]), (1,![-6367,576,-9596,133,7147,89,-9980]), (1,![-7372,-9906,-131,9654,-6408,-1491,-216])]

theorem node593_61 : Proves book593 ![0,1,2,3,4,5,6,17,21,10,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_61) (by decide +kernel)

theorem node593_62 : Proves book593 ![0,1,2,3,4,5,6,17,21,10,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,17,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,2,3,4,5,6,17,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_60
  · have he : Function.update (![0,1,2,3,4,5,6,17,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,2,3,4,5,6,17,21,10,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_61

def factor593_63 : List (Row 7) := [(1,![1,0,0,0,-1,0,-1]), (1,![-1,1,2,0,0,1,-1]), (1,![3201,3410,-3332,3617,-2560,9977,608]), (1,![3626,-3856,8812,2333,-8549,-516,9413]), (1,![8750,8571,3349,-9024,4508,-392,3315])]

theorem node593_63 : Proves book593 ![0,1,2,3,4,5,6,7,21,10,11,12,13,14,17,16] :=
  Thirteen.Loss.terminal (l := factor593_63) (by decide +kernel)

theorem node593_64 : Proves book593 ![0,1,2,3,4,5,6,7,21,10,11,12,13,14,15,16] := by
  refine divide (g := {7,14}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 17 = ![0,1,2,3,4,5,6,17,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_62
  · have he : Function.update (![0,1,2,3,4,5,6,7,21,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 17 = ![0,1,2,3,4,5,6,7,21,10,11,12,13,14,17,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_63

def factor593_65 : List (Row 7) := [(1,![-1,-1,-1,-1,0,0,2]), (1,![0,-4,3,-5,-1,2,-4]), (1,![-3177,-2349,2669,-1222,1772,-9832,551]), (1,![-6434,912,-9595,-272,7044,1,-9960]), (1,![-6962,-9675,-875,9919,-6871,1815,-674])]

theorem node593_65 : Proves book593 ![21,24,2,3,4,5,6,7,23,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_65) (by decide +kernel)

def factor593_66 : List (Row 7) := [(1,![1,-3,-4,-2,-1,-1,3]), (1,![-1,-8,6,-9,0,0,-6]), (1,![-3220,-1139,1698,1142,1431,-9451,1723]), (1,![-7302,-82,-9852,77,6500,-73,-9847]), (1,![-6023,-9933,-160,9932,-7461,3261,-163])]

theorem node593_66 : Proves book593 ![21,24,2,3,4,5,6,7,9,10,11,23,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_66) (by decide +kernel)

theorem node593_67 : Proves book593 ![21,24,2,3,4,5,6,7,9,10,11,12,13,14,15,16] := by
  refine divide (g := {8,11}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,24,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 23 = ![21,24,2,3,4,5,6,7,23,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_65
  · have he : Function.update (![21,24,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 23 = ![21,24,2,3,4,5,6,7,9,10,11,23,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_66

def factor593_68 : List (Row 7) := [(1,![-1,0,-1,-1,-1,0,1]), (1,![1,6,-5,7,1,0,5]), (1,![-3202,-1093,1582,1096,1440,-9469,1608]), (1,![-6920,253,-9861,-258,6598,-37,-9857]), (1,![-6467,-9935,-459,9934,-7373,3208,-462])]

theorem node593_68 : Proves book593 ![21,1,2,3,4,5,6,7,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_68) (by decide +kernel)

theorem node593_69 : Proves book593 ![21,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,2,3,4,5,6,7,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_67
  · have he : Function.update (![21,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,2,3,4,5,6,7,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_68

theorem node593_70 : Proves book593 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] := by
  refine divide (g := {8,0}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 21 = ![0,1,2,3,4,5,6,7,21,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_64
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_69

theorem map593_8 :
    MapOK source593 core593 hot593 Finset.univ 8 (select book593 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,0,8,9,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_8 : Scarce source593 core593 hot593 Finset.univ 8 :=
  use_cone map593_8 payable593 node593_70

def factor593_72 : List (Row 7) := [(1,![-1,-1,-2,-2,0,0,2]), (1,![0,-8,6,-8,0,1,-5]), (1,![-3994,-2114,3421,1764,1529,-8910,3307]), (1,![623,-7539,3108,8401,-9664,4504,4841]), (1,![-9144,-6217,-8866,5126,2057,532,-8099])]

theorem node593_72 : Proves book593 ![21,24,2,3,4,5,6,7,18,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_72) (by decide +kernel)

def factor593_73 : List (Row 7) := [(1,![0,-1,-2,-2,-1,0,2]), (1,![-1,-5,4,-5,-1,1,-3]), (1,![-4193,-1699,3039,1136,1977,-9345,2604]), (1,![-4671,2226,-8247,-3571,8153,-2236,-9099]), (1,![-7782,-9598,-4766,9269,-5439,2764,-3224])]

theorem node593_73 : Proves book593 ![21,1,2,3,4,5,6,7,18,9,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_73) (by decide +kernel)

theorem node593_74 : Proves book593 ![21,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] := by
  refine divide (g := {1,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![21,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 24 = ![21,24,2,3,4,5,6,7,18,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_72
  · have he : Function.update (![21,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![21,1,2,3,4,5,6,7,18,9,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_73

def factor593_75 : List (Row 7) := [(1,![0,0,-2,-1,-1,-1,1]), (1,![0,3,-2,3,1,-1,2]), (1,![-3420,-2240,4575,-891,2562,-9690,3136]), (1,![1006,7750,-2921,-8671,9103,-1958,-5057]), (1,![-9341,-5906,-8396,4896,3246,-1495,-8035])]

theorem node593_75 : Proves book593 ![0,19,2,3,4,5,6,7,18,21,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_75) (by decide +kernel)

def factor593_76 : List (Row 7) := [(1,![0,2,-2,2,1,-1,2]), (1,![-3740,-1867,3918,-1031,2955,-9894,2276]), (1,![-3371,2835,-7736,-4003,8556,-1441,-9081]), (1,![-8637,-9404,-4977,9104,-4245,46,-3509])]

theorem node593_76 : Proves book593 ![0,1,2,3,4,5,6,7,18,21,11,12,13,14,19,16] :=
  Thirteen.Loss.terminal (l := factor593_76) (by decide +kernel)

theorem node593_77 : Proves book593 ![0,1,2,3,4,5,6,7,18,21,11,12,13,14,15,16] := by
  refine divide (g := {1,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,18,21,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 19 = ![0,19,2,3,4,5,6,7,18,21,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_75
  · have he : Function.update (![0,1,2,3,4,5,6,7,18,21,11,12,13,14,15,16] : Fin 16 → Fin 25) 14 19 = ![0,1,2,3,4,5,6,7,18,21,11,12,13,14,19,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_76

theorem node593_78 : Proves book593 ![0,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] := by
  refine divide (g := {0,9}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_74
  · have he : Function.update (![0,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 9 21 = ![0,1,2,3,4,5,6,7,18,21,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_77

def factor593_79 : List (Row 7) := [(1,![0,0,-2,-1,-1,-1,2]), (1,![-1,4,-1,4,1,-1,2]), (1,![-3422,-2294,4736,-617,2480,-9606,3439]), (1,![1098,7870,-2239,-8925,8881,-2179,-4663]), (1,![-9330,-5723,-8516,4463,3866,-1713,-8148])]

theorem node593_79 : Proves book593 ![0,18,2,3,4,5,6,7,8,21,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_79) (by decide +kernel)

def factor593_80 : List (Row 7) := [(1,![-2,-4,-8,-8,-4,-1,8]), (1,![-2,15,-10,12,1,0,10]), (1,![-4037,-2418,3580,2029,1355,-8640,3573]), (1,![666,-7640,2143,8616,-9528,5023,4308]), (1,![-9123,-5979,-9086,4649,2709,262,-8285])]

theorem node593_80 : Proves book593 ![21,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor593_80) (by decide +kernel)

theorem node593_81 : Proves book593 ![0,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] := by
  refine divide (g := {9,0}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 9 21 = ![0,18,2,3,4,5,6,7,8,21,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_79
  · have he : Function.update (![0,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 0 21 = ![21,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_80

theorem node593_82 : Proves book593 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] := by
  refine divide (g := {8,1}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 18 = ![0,1,2,3,4,5,6,7,18,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_78
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 1 18 = ![0,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node593_81

theorem map593_10 :
    MapOK source593 core593 hot593 Finset.univ 10 (select book593 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,8,9,0,10] ![11,12,0,0,0,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch593_10 : Scarce source593 core593 hot593 Finset.univ 10 :=
  use_cone map593_10 payable593 node593_82

theorem ready593 : Ready source593 Finset.univ := by
  refine solve body593 (by decide +kernel) (Finset.subset_univ _) paid593 ?_
  intro j hj
  simp only [core593, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch593_2
  · exact branch593_3
  · exact branch593_4
  · exact branch593_5
  · exact branch593_8
  · exact branch593_10

theorem strict593 : Nine.Canonical (· < benchmark) 1116727280103 :=
  Weighted.marked_canonical signs593 body593 ready593 key593 binding593

end

end QubitSettings.Seven.Census.Deletion.Ten.Mixed
