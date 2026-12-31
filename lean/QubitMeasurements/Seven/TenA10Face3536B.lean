import QubitMeasurements.Seven.TenA10Data3536

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux3536B : Finset (Fin 14) := {1,4,8,9,10,12}
def domain3536B : Finset (Fin 14) := (Finset.univ |>.erase 7)

theorem grants3536B :
    ∀ j ∈ domain3536B, Grant (paidRow3536 j) source3536 (band core3536 aux3536B j) :=
  by decide +kernel

theorem cover3536B : Paid source3536 core3536 aux3536B domain3536B :=
  fun j hj => ⟨_,grants3536B j hj⟩

def cut3536B_0 : List (Row 7) := [(1,![1,-5,-5,-4,4,3,5]), (1,![-1,6,-4,4,1,-2,8]), (1,![-5433,-5810,2786,1271,2407,-8072,1245]), (1,![-5271,-5423,-5663,9565,-3530,5601,-2266]), (1,![-6532,6065,-7754,-2619,9039,-1852,-9658])]

theorem node3536B_0 : Proves book3536 ![1,2,3,21,5,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_0) (by decide +kernel)

def cut3536B_1 : List (Row 7) := [(1,![0,0,-3,-1,2,0,4]), (1,![-1,5,2,3,0,-2,2]), (1,![-6407,-5501,2712,117,4883,-9295,309]), (1,![-6301,-4063,-4953,9823,-3294,3678,-534]), (1,![-4383,7293,-8251,-1859,8078,187,-9979])]

theorem node3536B_1 : Proves book3536 ![1,2,3,4,5,6,22,9,10,11,21,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_1) (by decide +kernel)

theorem node3536B_2 : Proves book3536 ![1,2,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {3,10}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 3 21 = ![1,2,3,21,5,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_0
  · have he : Function.update (![1,2,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 10 21 = ![1,2,3,4,5,6,22,9,10,11,21,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_1

def cut3536B_3 : List (Row 7) := [(1,![2,0,1,2,0,-1,-1]), (1,![1,-2,1,-2,-1,1,-3]), (1,![-6917,-9560,1647,4962,253,-4452,1424]), (1,![-7215,2840,-7294,724,6115,420,-9846]), (1,![-237,-709,-6636,8649,-7906,8942,993])]

theorem node3536B_3 : Proves book3536 ![1,2,22,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_3) (by decide +kernel)

theorem node3536B_4 : Proves book3536 ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {6,2}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![1,2,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_2
  · have he : Function.update (![1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 2 22 = ![1,2,22,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_3

theorem map3536B_0 :
    MapOK source3536 core3536 aux3536B domain3536B 0 (select book3536 ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20])
      ![0,0,1,2,3,4,5,0,6,7,8,9,10,11] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_0 : Scarce source3536 core3536 aux3536B domain3536B 0 :=
  use_cone map3536B_0 payable3536 node3536B_4

def cut3536B_6 : List (Row 7) := [(1,![5,0,3,1,0,-2,-6]), (1,![0,-4,1,-9,-4,4,-2]), (1,![6459,2675,5978,-4492,139,-4287,8876]), (1,![-7286,-7599,6953,84,1624,-7506,-700]), (1,![-2271,5921,-3985,-8932,9864,-5023,-4549])]

theorem node3536B_6 : Proves book3536 ![0,1,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_6) (by decide +kernel)

def cut3536B_7 : List (Row 7) := [(1,![1,-3,-3,-1,1,0,2]), (1,![3,-5,3,-6,-5,2,-5]), (1,![1254,-4828,7775,3414,-4178,-3261,8346]), (1,![-8484,-8447,-1927,6501,-1408,766,-4880]), (1,![-5139,-2304,5983,-6785,8973,-9420,-2547])]

theorem node3536B_7 : Proves book3536 ![0,1,22,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_7) (by decide +kernel)

theorem node3536B_8 : Proves book3536 ![0,1,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {6,2}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,3,4,5,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_6
  · have he : Function.update (![0,1,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 2 22 = ![0,1,22,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_7

theorem map3536B_2 :
    MapOK source3536 core3536 aux3536B domain3536B 2 (select book3536 ![0,1,3,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20])
      ![0,1,0,2,3,4,5,0,6,7,8,9,10,11] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_2 : Scarce source3536 core3536 aux3536B domain3536B 2 :=
  use_cone map3536B_2 payable3536 node3536B_8

def cut3536B_10 : List (Row 7) := [(1,![0,-1,-2,-2,1,1,2]), (1,![-2,3,-1,1,1,-2,2]), (1,![2106,5808,-2487,-5500,3593,2863,-6875]), (1,![-8130,-4321,-8742,6449,637,3588,-6311]), (1,![-5425,-6896,4165,-5302,9308,-8882,-3588])]

theorem node3536B_10 : Proves book3536 ![0,1,2,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_10) (by decide +kernel)

theorem map3536B_3 :
    MapOK source3536 core3536 aux3536B domain3536B 3 (select book3536 ![0,1,2,4,5,6,8,9,10,11,12,13,14,15,17,18,19,20])
      ![0,1,2,0,3,4,5,0,6,7,8,9,10,11] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_3 : Scarce source3536 core3536 aux3536B domain3536B 3 :=
  use_cone map3536B_3 payable3536 node3536B_10

def cut3536B_12 : List (Row 7) := [(1,![1,-1,0,0,1,1,0]), (1,![2,-1,1,0,-1,2,-3]), (1,![1460,9023,-5807,-2766,3872,2451,-3454]), (1,![-8717,-3547,-7021,7944,43,2223,-5885]), (1,![-4674,-2442,4116,-5404,9218,-9435,-7308])]

theorem node3536B_12 : Proves book3536 ![0,1,2,22,4,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_12) (by decide +kernel)

def cut3536B_13 : List (Row 7) := [(1,![1,1,0,1,0,-1,-1]), (1,![-1,1,0,2,1,-2,3]), (1,![-2437,-8652,7021,-271,-1873,-5814,-1060]), (1,![-6341,-4823,-4813,9756,-3475,5066,-2066]), (1,![-7336,1357,-5245,-2168,9186,-6364,-9725])]

theorem node3536B_13 : Proves book3536 ![0,1,2,3,21,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_13) (by decide +kernel)

def cut3536B_14 : List (Row 7) := [(1,![5,3,2,5,-1,-3,-4]), (1,![-3,6,-3,9,6,-16,19]), (1,![-3509,-9936,6100,3658,-4658,-3678,-36]), (1,![-5186,-291,-7101,9253,-2117,5843,-383]), (1,![-7795,-1075,-3509,-977,8590,-7231,-9991])]

theorem node3536B_14 : Proves book3536 ![0,1,2,3,4,6,22,9,10,11,21,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_14) (by decide +kernel)

theorem node3536B_15 : Proves book3536 ![0,1,2,3,4,6,22,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {4,10}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,22,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 4 21 = ![0,1,2,3,21,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_13
  · have he : Function.update (![0,1,2,3,4,6,22,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 10 21 = ![0,1,2,3,4,6,22,9,10,11,21,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_14

theorem node3536B_16 : Proves book3536 ![0,1,2,3,4,6,8,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {3,6}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,4,6,8,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_12
  · have he : Function.update (![0,1,2,3,4,6,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,2,3,4,6,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_15

theorem map3536B_5 :
    MapOK source3536 core3536 aux3536B domain3536B 5 (select book3536 ![0,1,2,3,4,6,8,9,10,11,12,13,14,15,17,18,19,20])
      ![0,1,2,3,4,0,5,0,6,7,8,9,10,11] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_5 : Scarce source3536 core3536 aux3536B domain3536B 5 :=
  use_cone map3536B_5 payable3536 node3536B_16

def cut3536B_18 : List (Row 7) := [(1,![2,0,1,-2,-2,3,-2]), (1,![0,-5,6,2,10,6,5]), (1,![-4351,-6537,2921,-3454,1526,-4061,-7459]), (1,![734,7212,-5546,-5692,9814,1274,-4971]), (1,![-8972,-2283,-7789,7459,-1145,9047,-4429])]

theorem node3536B_18 : Proves book3536 ![0,1,2,3,4,5,22,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_18) (by decide +kernel)

def cut3536B_19 : List (Row 7) := [(1,![1,-2,-1,0,2,2,2]), (1,![-2,1,-2,4,4,-4,3]), (1,![-5171,-9534,5000,717,-921,-5152,-2537]), (1,![-4115,1416,-3606,-4238,7820,580,-9254]), (1,![-7503,-2657,-7871,9027,-6161,8549,-2807])]

theorem node3536B_19 : Proves book3536 ![0,1,2,22,4,5,8,9,10,11,12,13,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_19) (by decide +kernel)

theorem node3536B_20 : Proves book3536 ![0,1,2,3,4,5,8,9,10,11,12,13,14,15,17,18,19,20] := by
  refine divide (g := {6,3}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,2,3,4,5,22,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_18
  · have he : Function.update (![0,1,2,3,4,5,8,9,10,11,12,13,14,15,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,4,5,8,9,10,11,12,13,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_19

theorem map3536B_6 :
    MapOK source3536 core3536 aux3536B domain3536B 6 (select book3536 ![0,1,2,3,4,5,8,9,10,11,12,13,14,15,17,18,19,20])
      ![0,1,2,3,4,5,0,0,6,7,8,9,10,11] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_6 : Scarce source3536 core3536 aux3536B domain3536B 6 :=
  use_cone map3536B_6 payable3536 node3536B_20

def cut3536B_22 : List (Row 7) := [(1,![1,2,3,3,1,-1,-1]), (1,![2,-1,2,-3,0,1,-5]), (1,![-2367,-9759,6499,3912,-5692,-1707,-468]), (1,![-5374,-1986,1566,-3485,7906,-9469,-405]), (1,![-8092,-884,-7435,8516,2250,2719,-9979])]

theorem node3536B_22 : Proves book3536 ![0,1,2,3,4,5,6,22,9,10,11,12,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_22) (by decide +kernel)

def cut3536B_23 : List (Row 7) := [(1,![5,3,5,4,0,-1,-6]), (1,![5,-20,-1,-40,-8,17,-32]), (1,![-366,-8607,4098,3804,-6328,87,2118]), (1,![-6366,-4680,4808,-1776,7724,-9258,-2776]), (1,![-7700,-1994,-7749,9074,510,3773,-9368])]

theorem node3536B_23 : Proves book3536 ![0,1,2,22,4,5,6,8,9,10,11,12,14,15,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536B_23) (by decide +kernel)

theorem node3536B_24 : Proves book3536 ![0,1,2,3,4,5,6,8,9,10,11,12,14,15,17,18,19,20] := by
  refine divide (g := {7,3}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,14,15,17,18,19,20] : Fin 18 → Fin 23) 7 22 = ![0,1,2,3,4,5,6,22,9,10,11,12,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_22
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,14,15,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,4,5,6,8,9,10,11,12,14,15,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536B_23

theorem map3536B_13 :
    MapOK source3536 core3536 aux3536B domain3536B 13 (select book3536 ![0,1,2,3,4,5,6,8,9,10,11,12,14,15,17,18,19,20])
      ![0,1,2,3,4,5,6,0,7,8,9,10,11,0] ![0,12,0,0,13,0,0,0,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536B_13 : Scarce source3536 core3536 aux3536B domain3536B 13 :=
  use_cone map3536B_13 payable3536 node3536B_24

theorem ready3536B : Ready source3536 domain3536B := by
  refine solve body3536 (by decide +kernel) (by decide +kernel) cover3536B ?_
  intro j hj
  simp only [core3536,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch3536B_0
  · exact branch3536B_2
  · exact branch3536B_3
  · exact branch3536B_5
  · exact branch3536B_6
  · exact branch3536B_13

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
