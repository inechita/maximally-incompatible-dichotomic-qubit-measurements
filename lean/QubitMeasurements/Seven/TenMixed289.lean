import QubitMeasurements.Seven.TenMixedData289

/-! All six minima for (12,289). Each further pivot compares the full closed pair of cones, allowing equal coefficients. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Mixed

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def factor289_0 : List (Row 7) := [(1,![-3,4,3,-1,-2,1,-1]), (1,![-3,-4,2,7,-2,0,-3]), (1,![-3482,-1128,4033,-1202,2936,-9467,2244]), (1,![-4790,8378,-8392,7474,6153,-1446,1717]), (1,![-8056,-5338,-3642,-6531,7313,2871,-9590])]

theorem node289_0 : Proves book289 ![0,2,19,4,24,17,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_0) (by decide +kernel)

def factor289_1 : List (Row 7) := [(1,![-2,1,-1,-1,-2,0,0]), (1,![-3,-3,1,4,-2,0,-1]), (1,![-2922,-899,4191,-743,2299,-9670,2545]), (1,![-8512,4100,-8528,2691,9226,-212,-2633]), (1,![-4356,-9074,3110,-9600,3091,2532,-9303])]

theorem node289_1 : Proves book289 ![0,2,19,4,5,17,7,8,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_1) (by decide +kernel)

theorem node289_2 : Proves book289 ![0,2,19,4,5,17,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,19,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 24 = ![0,2,19,4,24,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_0
  · have he : Function.update (![0,2,19,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,2,19,4,5,17,7,8,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_1

def factor289_3 : List (Row 7) := [(1,![-1,0,-1,-1,-1,-1,0]), (1,![0,-2,-1,3,-2,0,-1]), (1,![-4449,-1094,3069,2279,2798,-9775,3003]), (1,![-3733,8447,-9113,7655,5496,1591,1109]), (1,![-8138,-5236,-2738,-6014,7869,1371,-9472])]

theorem node289_3 : Proves book289 ![0,2,3,4,21,17,19,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_3) (by decide +kernel)

def factor289_4 : List (Row 7) := [(1,![2,-1,1,2,3,0,0]), (1,![-2,-2,1,3,-1,1,-1]), (1,![3986,874,-3401,-2032,-2281,9893,-3310]), (1,![-7769,4160,-8556,2873,9084,1442,-3178]), (1,![-4870,-9049,3897,-9358,3499,14,-8883])]

theorem node289_4 : Proves book289 ![0,2,3,4,5,17,19,8,9,10,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_4) (by decide +kernel)

theorem node289_5 : Proves book289 ![0,2,3,4,5,17,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 21 = ![0,2,3,4,21,17,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_3
  · have he : Function.update (![0,2,3,4,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,2,3,4,5,17,19,8,9,10,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_4

theorem node289_6 : Proves book289 ![0,2,3,4,5,17,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,6}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 2 19 = ![0,2,19,4,5,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_2
  · have he : Function.update (![0,2,3,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,2,3,4,5,17,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_5

def factor289_7 : List (Row 7) := [(1,![2,-2,-3,0,0,-1,0]), (1,![-3,1,-2,-2,-4,-1,1]), (1,![-7,-14,-1,21,-10,9,-7]), (1,![-5597,-2858,3814,2643,3110,-9576,2213]), (1,![3059,-8527,8245,-7656,-5375,-270,-1960]), (1,![-7700,-4369,-4174,-5862,7836,2861,-9551])]

theorem node289_7 : Proves book289 ![0,2,3,4,17,6,19,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_7) (by decide +kernel)

def factor289_8 : List (Row 7) := [(1,![-3,1,-1,-2,-3,0,1]), (1,![-4,-5,0,7,-3,0,-1]), (1,![-3875,-1321,4198,-1275,3104,-9366,2263]), (1,![-4250,8585,-7948,7497,6056,-1579,1864]), (1,![-8178,-4950,-4377,-6491,7324,3120,-9558])]

theorem node289_8 : Proves book289 ![0,2,19,4,17,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_8) (by decide +kernel)

theorem node289_9 : Proves book289 ![0,2,3,4,17,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {6,2}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,17,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,2,3,4,17,6,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_7
  · have he : Function.update (![0,2,3,4,17,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 2 19 = ![0,2,19,4,17,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_8

theorem node289_10 : Proves book289 ![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,4}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,2,3,4,5,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_6
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 17 = ![0,2,3,4,17,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_9

theorem map289_1 :
    MapOK source289 core289 hot289 Finset.univ 1 (select book289 ![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,0,1,2,3,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_1 : Scarce source289 core289 hot289 Finset.univ 1 :=
  use_cone map289_1 payable289 node289_10

def factor289_12 : List (Row 7) := [(1,![-1,-1,-3,-2,-2,-1,1]), (1,![-1,-5,0,5,-2,0,-1]), (1,![-3031,-1419,3956,-485,3254,-9574,2288]), (1,![-5719,7794,-8385,8670,4438,-1285,1907]), (1,![-7620,-6100,-3742,-4955,8347,2577,-9544])]

theorem node289_12 : Proves book289 ![0,1,19,4,24,17,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_12) (by decide +kernel)

def factor289_13 : List (Row 7) := [(1,![2,-1,1,2,2,0,-1]), (1,![-3,-3,0,3,-3,0,0]), (1,![-2370,-1022,4089,-273,2646,-9744,2557]), (1,![-9214,2708,-8424,4102,8629,-141,-3016]), (1,![-3073,-9570,3503,-9114,4302,2234,-9183])]

theorem node289_13 : Proves book289 ![0,1,19,4,5,17,7,8,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_13) (by decide +kernel)

theorem node289_14 : Proves book289 ![0,1,19,4,5,17,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,19,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 24 = ![0,1,19,4,24,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_12
  · have he : Function.update (![0,1,19,4,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,1,19,4,5,17,7,8,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_13

def factor289_15 : List (Row 7) := [(1,![-2,0,-1,-2,-2,-1,0]), (1,![-8,-17,2,16,-11,2,0]), (1,![-3329,-1626,4079,-333,3625,-9537,2428]), (1,![-5415,7889,-7869,8994,3589,-1239,2088]), (1,![-7717,-5923,-4625,-4354,8599,2734,-9471])]

theorem node289_15 : Proves book289 ![0,1,19,4,17,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_15) (by decide +kernel)

theorem node289_16 : Proves book289 ![0,1,19,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,4}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,19,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,19,4,5,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_14
  · have he : Function.update (![0,1,19,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 17 = ![0,1,19,4,17,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_15

def factor289_17 : List (Row 7) := [(1,![-8,5,-1,-6,-8,-1,0]), (1,![-32,-55,5,59,-45,10,-11]), (1,![-3274,-237,2559,2054,2492,-9731,3489]), (1,![-6815,6261,-9655,7049,6233,2265,-1174]), (1,![-6541,-7791,439,-6786,7410,-361,-9296])]

theorem node289_17 : Proves book289 ![0,1,3,4,21,17,19,20,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_17) (by decide +kernel)

def factor289_18 : List (Row 7) := [(1,![3,-1,1,3,3,0,-1]), (1,![5,9,0,-10,9,-3,3]), (1,![-3067,-1414,3268,2560,1674,-9935,3474]), (1,![-8550,3415,-8731,5141,8160,1004,-2796]), (1,![-4177,-9290,3613,-8184,5529,-506,-8948])]

theorem node289_18 : Proves book289 ![0,1,3,4,5,17,19,20,9,10,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_18) (by decide +kernel)

theorem node289_19 : Proves book289 ![0,1,3,4,5,17,19,20,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,17,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 21 = ![0,1,3,4,21,17,19,20,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_17
  · have he : Function.update (![0,1,3,4,5,17,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,1,3,4,5,17,19,20,9,10,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_18

def factor289_20 : List (Row 7) := [(1,![-1,1,-2,-2,-3,-2,-2]), (1,![-2,-4,0,5,-4,2,-2]), (1,![-3065,-2295,3900,2841,1453,-9986,3498]), (1,![-8348,3622,-8722,5868,7689,472,-1830]), (1,![-4569,-9032,2946,-7579,6224,160,-9186])]

theorem node289_20 : Proves book289 ![0,1,3,4,5,17,19,8,9,10,11,12,13,20,15,16] :=
  Thirteen.Loss.terminal (l := factor289_20) (by decide +kernel)

theorem node289_21 : Proves book289 ![0,1,3,4,5,17,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {7,13}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 20 = ![0,1,3,4,5,17,19,20,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_19
  · have he : Function.update (![0,1,3,4,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 20 = ![0,1,3,4,5,17,19,8,9,10,11,12,13,20,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_20

def factor289_22 : List (Row 7) := [(1,![0,0,-1,-1,-1,0,0]), (1,![-2,-2,1,2,-2,2,0]), (1,![-3273,-4278,4642,716,2363,-9364,2303]), (1,![-4726,7505,-6454,9593,2378,-2824,3328]), (1,![-8180,-5034,-6062,-2724,9419,2074,-9142])]

theorem node289_22 : Proves book289 ![0,1,18,4,17,6,19,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_22) (by decide +kernel)

def factor289_23 : List (Row 7) := [(1,![3,-2,2,4,2,1,-1]), (1,![-3,-4,-1,2,-4,0,0]), (1,![3802,-1185,-1771,-2607,-3281,9051,-3901]), (1,![-3484,8416,-9018,8966,1553,4214,619]), (1,![-8565,-5265,-3937,-3573,9316,527,-9185])]

theorem node289_23 : Proves book289 ![0,1,3,4,17,6,19,20,9,10,18,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_23) (by decide +kernel)

def factor289_24 : List (Row 7) := [(1,![-3,2,-2,-3,-4,-3,-1]), (1,![3,10,1,-7,10,-4,2]), (1,![4122,2540,-3345,-4382,-2264,9813,-4272]), (1,![-4079,7528,-8539,8580,1510,1744,1631]), (1,![-8144,-6069,-3982,-2673,9621,790,-8891])]

theorem node289_24 : Proves book289 ![0,1,3,4,17,6,19,8,9,10,18,12,13,20,15,16] :=
  Thirteen.Loss.terminal (l := factor289_24) (by decide +kernel)

theorem node289_25 : Proves book289 ![0,1,3,4,17,6,19,8,9,10,18,12,13,14,15,16] := by
  refine divide (g := {7,13}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,17,6,19,8,9,10,18,12,13,14,15,16] : Fin 16 → Fin 25) 7 20 = ![0,1,3,4,17,6,19,20,9,10,18,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_23
  · have he : Function.update (![0,1,3,4,17,6,19,8,9,10,18,12,13,14,15,16] : Fin 16 → Fin 25) 13 20 = ![0,1,3,4,17,6,19,8,9,10,18,12,13,20,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_24

theorem node289_26 : Proves book289 ![0,1,3,4,17,6,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,10}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,17,6,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 2 18 = ![0,1,18,4,17,6,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_22
  · have he : Function.update (![0,1,3,4,17,6,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 10 18 = ![0,1,3,4,17,6,19,8,9,10,18,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_25

theorem node289_27 : Proves book289 ![0,1,3,4,5,6,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,4}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,3,4,5,17,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_21
  · have he : Function.update (![0,1,3,4,5,6,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 17 = ![0,1,3,4,17,6,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_26

theorem node289_28 : Proves book289 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {2,6}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 2 19 = ![0,1,19,4,5,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_16
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,1,3,4,5,6,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_27

theorem map289_2 :
    MapOK source289 core289 hot289 Finset.univ 2 (select book289 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,0,2,3,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_2 : Scarce source289 core289 hot289 Finset.univ 2 :=
  use_cone map289_2 payable289 node289_28

def factor289_30 : List (Row 7) := [(1,![0,-1,0,0,0,0,1]), (1,![-3,1,-1,-3,-3,0,1]), (1,![3,5,0,-5,4,-1,2]), (1,![-4575,-2240,3420,891,3136,-9690,2561]), (1,![2920,7750,-1006,8672,-5056,-1958,9103]), (1,![-8396,5906,-9341,4896,8035,1495,-3247])]

theorem node289_30 : Proves book289 ![0,1,2,3,21,17,19,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_30) (by decide +kernel)

def factor289_31 : List (Row 7) := [(1,![1,-1,0,1,2,0,0]), (1,![6,8,0,-9,7,-2,3]), (1,![-3918,-1867,3741,1031,2276,-9894,2954]), (1,![7735,2836,3371,4003,-9081,-1441,8557]), (1,![-4978,9404,-8637,9103,3510,-46,4244])]

theorem node289_31 : Proves book289 ![0,1,2,3,5,17,19,8,9,10,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_31) (by decide +kernel)

theorem node289_32 : Proves book289 ![0,1,2,3,5,17,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 21 = ![0,1,2,3,21,17,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_30
  · have he : Function.update (![0,1,2,3,5,17,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,1,2,3,5,17,19,8,9,10,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_31

def factor289_33 : List (Row 7) := [(1,![-1,1,2,0,0,1,0]), (1,![-2,2,-1,-3,-3,0,0]), (1,![-4,-5,-1,4,-4,0,0]), (1,![-3420,-2108,3993,-1766,3308,-8912,1531]), (1,![3105,7543,617,8403,-4838,-4501,9663]), (1,![-8867,6214,-9145,5121,8100,-528,-2062])]

theorem node289_33 : Proves book289 ![0,1,2,19,24,17,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_33) (by decide +kernel)

def factor289_34 : List (Row 7) := [(1,![3,-1,1,3,3,0,-1]), (1,![4,4,-1,-4,3,-1,1]), (1,![-3039,-1697,4192,-1137,2604,-9345,1979]), (1,![8247,2227,4670,3572,-9098,-2235,8154]), (1,![-4766,9598,-7783,9268,3224,-2762,5437])]

theorem node289_34 : Proves book289 ![0,1,2,19,5,17,7,8,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_34) (by decide +kernel)

theorem node289_35 : Proves book289 ![0,1,2,19,5,17,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {4,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 24 = ![0,1,2,19,24,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_33
  · have he : Function.update (![0,1,2,19,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,1,2,19,5,17,7,8,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_34

theorem node289_36 : Proves book289 ![0,1,2,3,5,17,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {6,3}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,1,2,3,5,17,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_32
  · have he : Function.update (![0,1,2,3,5,17,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,5,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_35

def factor289_37 : List (Row 7) := [(1,![2,0,0,1,2,0,0]), (1,![4,8,0,-8,4,-1,1]), (1,![-3575,-2405,4036,-2035,3576,-8644,1360]), (1,![2133,7652,647,8623,-4294,-5017,9522]), (1,![-9090,5969,-9124,4633,8290,-251,-2729])]

theorem node289_37 : Proves book289 ![0,1,2,19,17,6,7,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_37) (by decide +kernel)

def factor289_38 : List (Row 7) := [(1,![-4,3,0,-4,-4,0,0]), (1,![5,8,1,-7,6,-2,2]), (1,![4736,2294,-3422,-617,-3439,9606,-2480]), (1,![2239,7870,-1098,8925,-4663,-2179,8881]), (1,![-8516,5724,-9330,4463,8148,1713,-3865])]

theorem node289_38 : Proves book289 ![0,1,2,3,17,6,19,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_38) (by decide +kernel)

theorem node289_39 : Proves book289 ![0,1,2,3,17,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {3,6}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,17,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,17,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_37
  · have he : Function.update (![0,1,2,3,17,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,1,2,3,17,6,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_38

theorem node289_40 : Proves book289 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,4}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,2,3,5,17,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_36
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 4 17 = ![0,1,2,3,17,6,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_39

theorem map289_4 :
    MapOK source289 core289 hot289 Finset.univ 4 (select book289 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,0,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_4 : Scarce source289 core289 hot289 Finset.univ 4 :=
  use_cone map289_4 payable289 node289_40

def factor289_42 : List (Row 7) := [(1,![2,-1,2,2,3,1,0]), (1,![-3,-5,0,6,-4,3,0]), (1,![-2668,-2349,3177,1222,551,-9832,1772]), (1,![-9596,-911,-6434,-271,9960,-1,-7043]), (1,![-875,9675,-6962,9919,674,-1815,6871])]

theorem node289_42 : Proves book289 ![0,1,2,19,4,24,23,8,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_42) (by decide +kernel)

def factor289_43 : List (Row 7) := [(1,![2,-1,1,1,2,0,0]), (1,![3,5,-1,-5,3,0,0]), (1,![-1697,-1139,3220,-1142,1723,-9451,1431]), (1,![9852,-82,7302,-77,-9847,-73,6500]), (1,![-160,9933,-6023,9932,163,-3261,7461])]

theorem node289_43 : Proves book289 ![0,1,2,19,4,24,7,8,9,10,11,23,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_43) (by decide +kernel)

theorem node289_44 : Proves book289 ![0,1,2,19,4,24,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {6,11}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,4,24,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 23 = ![0,1,2,19,4,24,23,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_42
  · have he : Function.update (![0,1,2,19,4,24,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 23 = ![0,1,2,19,4,24,7,8,9,10,11,23,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_43

def factor289_45 : List (Row 7) := [(1,![1,-1,0,1,1,0,-1]), (1,![3,4,0,-4,3,0,0]), (1,![-1582,-1093,3202,-1096,1608,-9469,1440]), (1,![-9861,-253,-6920,-258,9857,37,-6598]), (1,![459,-9935,6467,-9934,-462,3208,-7373])]

theorem node289_45 : Proves book289 ![0,1,2,19,4,5,7,8,9,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_45) (by decide +kernel)

theorem node289_46 : Proves book289 ![0,1,2,19,4,5,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,4,5,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 24 = ![0,1,2,19,4,24,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_44
  · have he : Function.update (![0,1,2,19,4,5,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,1,2,19,4,5,7,8,9,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_45

def factor289_47 : List (Row 7) := [(1,![-2,1,-1,-2,-2,0,1]), (1,![3,4,0,-4,3,0,0]), (1,![-1659,0,2379,0,1660,-9998,2379]), (1,![9859,0,6798,0,-9859,-37,6798]), (1,![0,9998,-6934,9998,0,0,6934])]

theorem node289_47 : Proves book289 ![0,1,2,22,4,21,19,20,9,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_47) (by decide +kernel)

def factor289_48 : List (Row 7) := [(1,![-2,1,-2,-2,-3,-1,0]), (1,![7,11,0,-12,9,-5,2]), (1,![-2703,-910,2110,2451,716,-9840,2843]), (1,![-9614,-925,-6135,-309,9955,-106,-7492]), (1,![-475,9913,-7607,9688,594,1766,5978])]

theorem node289_48 : Proves book289 ![0,1,2,3,4,21,19,20,9,10,11,12,13,22,15,16] :=
  Thirteen.Loss.terminal (l := factor289_48) (by decide +kernel)

theorem node289_49 : Proves book289 ![0,1,2,3,4,21,19,20,9,10,11,12,13,14,15,16] := by
  refine divide (g := {3,13}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,21,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 22 = ![0,1,2,22,4,21,19,20,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_47
  · have he : Function.update (![0,1,2,3,4,21,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 22 = ![0,1,2,3,4,21,19,20,9,10,11,12,13,22,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_48

def factor289_50 : List (Row 7) := [(1,![0,-1,1,0,1,1,2]), (1,![-4,1,-1,-3,-2,1,2]), (1,![4,5,0,-6,6,-3,2]), (1,![-2802,-1222,2253,2595,553,-9886,2796]), (1,![-9596,-576,-6367,132,9980,-89,-7147]), (1,![-132,9906,-7372,9654,217,1492,6408])]

theorem node289_50 : Proves book289 ![0,1,2,3,4,5,19,20,9,10,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_50) (by decide +kernel)

theorem node289_51 : Proves book289 ![0,1,2,3,4,5,19,20,9,10,11,12,13,14,15,16] := by
  refine divide (g := {5,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 21 = ![0,1,2,3,4,21,19,20,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_49
  · have he : Function.update (![0,1,2,3,4,5,19,20,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,1,2,3,4,5,19,20,9,10,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_50

def factor289_52 : List (Row 7) := [(1,![1,-1,1,2,1,1,0]), (1,![-2,-2,-1,2,-3,2,-1]), (1,![-3332,-3410,3201,3617,-608,-9977,2560]), (1,![-8812,-3855,-3627,-2333,9413,-516,-8549]), (1,![-3348,8571,-8750,9024,3315,-392,4509])]

theorem node289_52 : Proves book289 ![0,1,2,3,4,5,19,8,9,10,11,12,13,20,15,16] :=
  Thirteen.Loss.terminal (l := factor289_52) (by decide +kernel)

theorem node289_53 : Proves book289 ![0,1,2,3,4,5,19,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {7,13}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 20 = ![0,1,2,3,4,5,19,20,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_51
  · have he : Function.update (![0,1,2,3,4,5,19,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 20 = ![0,1,2,3,4,5,19,8,9,10,11,12,13,20,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_52

theorem node289_54 : Proves book289 ![0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16] := by
  refine divide (g := {3,6}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,4,5,7,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_46
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 19 = ![0,1,2,3,4,5,19,8,9,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_53

theorem map289_6 :
    MapOK source289 core289 hot289 Finset.univ 6 (select book289 ![0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,4,5,0,6,7,8,9,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_6 : Scarce source289 core289 hot289 Finset.univ 6 :=
  use_cone map289_6 payable289 node289_54

def factor289_56 : List (Row 7) := [(1,![-2,1,0,-1,-2,0,0]), (1,![2,3,-1,-4,2,0,0]), (1,![-3177,235,2657,1476,3185,-9674,3784]), (1,![-6167,-8303,1405,-7220,4917,-704,-8772]), (1,![-7200,5565,-9536,6757,8102,2426,-2948])]

theorem node289_56 : Proves book289 ![0,1,2,3,4,21,17,19,20,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_56) (by decide +kernel)

def factor289_57 : List (Row 7) := [(1,![2,-1,1,2,2,0,-1]), (1,![3,5,0,-6,5,-2,2]), (1,![-3048,-1861,3758,2326,1634,-9979,3308]), (1,![-8281,-5640,-1646,-3548,7839,412,-9070]), (1,![-4701,8043,-9118,9053,5986,455,2598])]

theorem node289_57 : Proves book289 ![0,1,2,3,4,5,17,19,20,10,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_57) (by decide +kernel)

theorem node289_58 : Proves book289 ![0,1,2,3,4,5,17,19,20,10,11,12,13,14,15,16] := by
  refine divide (g := {5,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,17,19,20,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 21 = ![0,1,2,3,4,21,17,19,20,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_56
  · have he : Function.update (![0,1,2,3,4,5,17,19,20,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,1,2,3,4,5,17,19,20,10,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_57

def factor289_59 : List (Row 7) := [(1,![-4,3,-2,-4,-4,-2,0]), (1,![5,6,0,-9,9,-3,3]), (1,![-3145,-2675,4309,2574,1406,-9965,3158]), (1,![-7860,-6174,-1143,-3765,7312,789,-9193]), (1,![-5320,7395,-8949,8897,6673,-194,2340])]

theorem node289_59 : Proves book289 ![0,1,2,3,4,5,17,19,8,10,11,12,13,20,15,16] :=
  Thirteen.Loss.terminal (l := factor289_59) (by decide +kernel)

theorem node289_60 : Proves book289 ![0,1,2,3,4,5,17,19,8,10,11,12,13,14,15,16] := by
  refine divide (g := {8,13}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,17,19,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 20 = ![0,1,2,3,4,5,17,19,20,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_58
  · have he : Function.update (![0,1,2,3,4,5,17,19,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 20 = ![0,1,2,3,4,5,17,19,8,10,11,12,13,20,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_59

def factor289_61 : List (Row 7) := [(1,![-3,0,-2,-2,-2,0,2]), (1,![4,8,-1,-10,6,-1,1]), (1,![-3507,-2152,4006,-1012,3148,-9199,1735]), (1,![-4221,-8725,466,-8112,2733,3917,-9352]), (1,![-8357,4383,-9148,5756,9088,72,-3079])]

theorem node289_61 : Proves book289 ![0,1,2,19,4,24,17,7,8,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_61) (by decide +kernel)

def factor289_62 : List (Row 7) := [(1,![-1,1,2,0,1,1,1]), (1,![3,-2,1,3,2,0,-1]), (1,![6,5,0,-7,7,0,1]), (1,![-2773,-1537,4150,-605,2651,-9564,2213]), (1,![-8956,-3910,-4027,-2461,8326,1981,-8470]), (1,![-3473,9072,-8156,9672,4860,-2138,4829])]

theorem node289_62 : Proves book289 ![0,1,2,19,4,5,17,7,8,10,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_62) (by decide +kernel)

theorem node289_63 : Proves book289 ![0,1,2,19,4,5,17,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {5,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,4,5,17,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 24 = ![0,1,2,19,4,24,17,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_61
  · have he : Function.update (![0,1,2,19,4,5,17,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,1,2,19,4,5,17,7,8,10,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_62

theorem node289_64 : Proves book289 ![0,1,2,3,4,5,17,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {7,3}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,17,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 19 = ![0,1,2,3,4,5,17,19,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_60
  · have he : Function.update (![0,1,2,3,4,5,17,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,4,5,17,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_63

def factor289_65 : List (Row 7) := [(1,![-1,0,1,0,0,1,1]), (1,![3,-1,3,3,4,2,0]), (1,![-3,-5,1,7,-4,0,-1]), (1,![-3837,-2560,4109,-1097,3293,-9002,1587]), (1,![-3675,-8857,428,-8234,1792,4332,-9117]), (1,![-8470,3867,-9105,5565,9268,399,-3784])]

theorem node289_65 : Proves book289 ![0,1,2,19,4,17,6,7,8,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_65) (by decide +kernel)

def factor289_66 : List (Row 7) := [(1,![-2,1,-1,-1,-2,0,0]), (1,![5,11,-1,-15,10,-2,3]), (1,![-3771,-794,3302,1813,3436,-9746,3630]), (1,![-5467,-8773,1609,-7329,3610,110,-8521]), (1,![-7473,4728,-9299,6554,8667,2228,-3766])]

theorem node289_66 : Proves book289 ![0,1,2,3,4,17,6,19,20,10,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_66) (by decide +kernel)

def factor289_67 : List (Row 7) := [(1,![-2,1,-1,-1,-2,-1,0]), (1,![-1,-2,0,3,-3,1,0]), (1,![-4256,-4991,5123,2497,1897,-9604,2267]), (1,![-3188,-8324,1453,-7521,1171,2743,-8667]), (1,![-8467,2400,-8462,6096,9746,454,-4439])]

theorem node289_67 : Proves book289 ![0,1,2,3,4,17,6,19,8,10,11,12,13,20,15,16] :=
  Thirteen.Loss.terminal (l := factor289_67) (by decide +kernel)

theorem node289_68 : Proves book289 ![0,1,2,3,4,17,6,19,8,10,11,12,13,14,15,16] := by
  refine divide (g := {8,13}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,17,6,19,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 8 20 = ![0,1,2,3,4,17,6,19,20,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_66
  · have he : Function.update (![0,1,2,3,4,17,6,19,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 20 = ![0,1,2,3,4,17,6,19,8,10,11,12,13,20,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_67

theorem node289_69 : Proves book289 ![0,1,2,3,4,17,6,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {3,7}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,17,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,4,17,6,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_65
  · have he : Function.update (![0,1,2,3,4,17,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 19 = ![0,1,2,3,4,17,6,19,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_68

theorem node289_70 : Proves book289 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] := by
  refine divide (g := {6,5}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,1,2,3,4,5,17,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_64
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,2,3,4,17,6,7,8,10,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_69

theorem map289_9 :
    MapOK source289 core289 hot289 Finset.univ 9 (select book289 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,8,0,9,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_9 : Scarce source289 core289 hot289 Finset.univ 9 :=
  use_cone map289_9 payable289 node289_70

def factor289_72 : List (Row 7) := [(1,![-2,1,-1,-2,-2,-1,0]), (1,![-4,-7,-1,9,-10,7,-2]), (1,![-5457,-4001,1891,3069,1897,-7882,264]), (1,![-1481,9125,-6634,9458,1091,-1061,5764]), (1,![-8246,-824,-7237,-1042,9756,6058,-8165])]

theorem node289_72 : Proves book289 ![0,1,2,3,4,17,6,19,8,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_72) (by decide +kernel)

def factor289_73 : List (Row 7) := [(1,![3,-1,0,2,2,0,-1]), (1,![-4,-9,-1,10,-8,6,-1]), (1,![-4874,-2667,1686,2501,2090,-8560,803]), (1,![585,-9630,6453,-9674,-404,436,-6145]), (1,![-8710,-343,-7448,-346,9769,5147,-7845])]

theorem node289_73 : Proves book289 ![0,1,2,3,4,21,17,19,8,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_73) (by decide +kernel)

def factor289_74 : List (Row 7) := [(1,![-1,1,0,-1,-1,0,0]), (1,![-2,-3,0,4,-4,2,-1]), (1,![-4527,-2020,1448,2295,1874,-8732,853]), (1,![118,-9792,6904,-9731,9,112,-6964]), (1,![-8914,-6,-7086,34,9821,4868,-7123])]

theorem node289_74 : Proves book289 ![0,1,2,3,4,5,17,19,8,9,11,12,13,21,15,16] :=
  Thirteen.Loss.terminal (l := factor289_74) (by decide +kernel)

theorem node289_75 : Proves book289 ![0,1,2,3,4,5,17,19,8,9,11,12,13,14,15,16] := by
  refine divide (g := {5,13}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,17,19,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 21 = ![0,1,2,3,4,21,17,19,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_73
  · have he : Function.update (![0,1,2,3,4,5,17,19,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 13 21 = ![0,1,2,3,4,5,17,19,8,9,11,12,13,21,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_74

theorem node289_76 : Proves book289 ![0,1,2,3,4,5,6,19,8,9,11,12,13,14,15,16] := by
  refine divide (g := {5,6}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,19,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,2,3,4,17,6,19,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_72
  · have he : Function.update (![0,1,2,3,4,5,6,19,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,1,2,3,4,5,17,19,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_75

def factor289_77 : List (Row 7) := [(1,![-4,2,-2,-3,-5,-1,-1]), (1,![-3,-9,-1,12,-9,6,-2]), (1,![-4556,-3374,1630,1383,1752,-7149,-112]), (1,![-2332,9264,-6371,9737,2053,-2025,4677]), (1,![-8589,-1659,-7531,-1801,9627,6689,-8836])]

theorem node289_77 : Proves book289 ![0,1,2,19,4,17,6,7,8,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_77) (by decide +kernel)

def factor289_78 : List (Row 7) := [(1,![-3,2,-1,-3,-3,0,0]), (1,![-8,-15,-2,19,-18,11,-3]), (1,![-4537,-3321,1624,1354,1774,-7169,-101]), (1,![-2313,9284,-6376,9743,2041,-2002,4687]), (1,![-8604,-1654,-7528,-1790,9625,6675,-8831])]

theorem node289_78 : Proves book289 ![0,1,2,19,4,24,17,7,8,9,11,12,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_78) (by decide +kernel)

def factor289_79 : List (Row 7) := [(1,![2,-1,1,2,3,0,0]), (1,![-13,-14,2,17,-12,0,-2]), (1,![-3011,-502,1497,-506,3030,-8623,744]), (1,![4133,-9074,9096,-9072,-4132,-566,-3587]), (1,![-8591,-4168,-3870,-4171,8585,5029,-9303])]

theorem node289_79 : Proves book289 ![0,1,2,19,4,5,17,7,8,9,11,24,13,14,15,16] :=
  Thirteen.Loss.terminal (l := factor289_79) (by decide +kernel)

theorem node289_80 : Proves book289 ![0,1,2,19,4,5,17,7,8,9,11,12,13,14,15,16] := by
  refine divide (g := {5,11}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,4,5,17,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 24 = ![0,1,2,19,4,24,17,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_78
  · have he : Function.update (![0,1,2,19,4,5,17,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 11 24 = ![0,1,2,19,4,5,17,7,8,9,11,24,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_79

theorem node289_81 : Proves book289 ![0,1,2,19,4,5,6,7,8,9,11,12,13,14,15,16] := by
  refine divide (g := {5,6}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,19,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 5 17 = ![0,1,2,19,4,17,6,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_77
  · have he : Function.update (![0,1,2,19,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 6 17 = ![0,1,2,19,4,5,17,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_80

theorem node289_82 : Proves book289 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] := by
  refine divide (g := {7,3}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 7 19 = ![0,1,2,3,4,5,6,19,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_76
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16] : Fin 16 → Fin 25) 3 19 = ![0,1,2,19,4,5,6,7,8,9,11,12,13,14,15,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node289_81

theorem map289_10 :
    MapOK source289 core289 hot289 Finset.univ 10 (select book289 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,8,9,0,10] ![0,0,0,11,0,12,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch289_10 : Scarce source289 core289 hot289 Finset.univ 10 :=
  use_cone map289_10 payable289 node289_82

theorem ready289 : Ready source289 Finset.univ := by
  refine solve body289 (by decide +kernel) (Finset.subset_univ _) paid289 ?_
  intro j hj
  simp only [core289, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch289_1
  · exact branch289_2
  · exact branch289_4
  · exact branch289_6
  · exact branch289_9
  · exact branch289_10

theorem strict289 : Nine.Canonical (· < benchmark) 90364184103 :=
  Weighted.marked_canonical signs289 body289 ready289 key289 binding289

end

end QubitSettings.Seven.Census.Deletion.Ten.Mixed
