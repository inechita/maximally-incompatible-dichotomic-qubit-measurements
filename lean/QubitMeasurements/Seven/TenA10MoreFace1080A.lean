import QubitMeasurements.Seven.TenA10MoreData1080

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux1080A : Finset (Fin 14) := {1,5,7,10,11,13}
def domain1080A : Finset (Fin 14) := (Finset.univ |>.erase 3)

theorem grants1080A :
    ∀ j ∈ domain1080A, Grant (paidRow1080 j) source1080 (band core1080 aux1080A j) :=
  by decide +kernel

theorem cover1080A : Paid source1080 core1080 aux1080A domain1080A :=
  fun j hj => ⟨_,grants1080A j hj⟩

def cut1080A_0 : List (Row 7) := [(1,![0,0,-1,0,0,-1,0]), (1,![-1,1,-1,-3,-2,1,3]), (1,![-5,-1,0,4,-2,0,1]), (1,![-1253,-1941,8349,-4206,1548,-8075,3556]), (1,![-2348,9123,-4829,2627,7884,-5752,2106]), (1,![-9637,-3600,-2633,-8682,5950,1292,-9104])]

theorem node1080A_0 : Proves book1080 ![1,2,4,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_0) (by decide +kernel)

def cut1080A_1 : List (Row 7) := [(1,![-1,1,0,-2,-1,1,1]), (1,![-3,-1,1,2,-1,-1,1]), (1,![-4260,8506,-6685,4069,4648,-1422,477]), (1,![-3090,-4154,-7291,2263,-4110,9499,-6649]), (1,![-8501,-3216,1450,-8848,7840,-2774,-7451])]

theorem node1080A_1 : Proves book1080 ![1,24,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_1) (by decide +kernel)

theorem node1080A_2 : Proves book1080 ![1,2,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {9,1}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![1,2,4,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_0
  · have he : Function.update (![1,2,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 1 24 = ![1,24,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_1

def cut1080A_3 : List (Row 7) := [(1,![-2,2,0,-2,-3,0,1]), (1,![5,1,-3,-5,1,1,-1]), (1,![3508,-12,7315,-3448,1241,-8187,3581]), (1,![-4660,8549,-6494,646,8355,-5683,2593]), (1,![-8120,-5184,2067,-9362,5350,-793,-8967])]

theorem node1080A_3 : Proves book1080 ![1,2,4,5,22,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_3) (by decide +kernel)

def cut1080A_4 : List (Row 7) := [(1,![0,-1,1,3,0,-1,-2]), (1,![-4,-1,2,1,-2,-1,3]), (1,![-8776,1649,-7925,2652,3352,1650,-3353]), (1,![-1,8697,-1,0,6263,-8697,6263]), (1,![-4789,-4648,6096,-9640,7035,-4648,-7035])]

theorem node1080A_4 : Proves book1080 ![1,24,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_4) (by decide +kernel)

theorem node1080A_5 : Proves book1080 ![1,2,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {9,1}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![1,2,4,5,22,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_3
  · have he : Function.update (![1,2,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 1 24 = ![1,24,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_4

theorem node1080A_6 : Proves book1080 ![1,2,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {3,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 3 22 = ![1,2,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_2
  · have he : Function.update (![1,2,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![1,2,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_5

theorem map1080A_0 :
    MapOK source1080 core1080 aux1080A domain1080A 0 (select book1080 ![1,2,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,0,1,0,2,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_0 : Scarce source1080 core1080 aux1080A domain1080A 0 :=
  use_cone map1080A_0 payable1080 node1080A_6

def cut1080A_8 : List (Row 7) := [(1,![2,0,0,3,2,-1,-2]), (1,![3,4,-2,-3,1,2,-1]), (1,![8246,-5890,5460,-3960,-5366,3785,359]), (1,![203,-102,-7778,7941,-7804,7857,67]), (1,![-5650,-8078,-3106,-4607,3204,4889,-9991])]

theorem node1080A_8 : Proves book1080 ![0,1,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_8) (by decide +kernel)

def cut1080A_9 : List (Row 7) := [(1,![-3,0,0,-3,-3,0,3]), (1,![-3,-4,3,5,-2,-4,1]), (1,![9815,-931,6972,-1878,-4525,-624,4129]), (1,![-46,-8461,-604,359,-6209,9048,-6050]), (1,![1903,5245,-7141,9813,-6398,4208,6805])]

theorem node1080A_9 : Proves book1080 ![0,1,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_9) (by decide +kernel)

theorem node1080A_10 : Proves book1080 ![0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {3,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 3 22 = ![0,1,4,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_8
  · have he : Function.update (![0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![0,1,4,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_9

theorem map1080A_2 :
    MapOK source1080 core1080 aux1080A domain1080A 2 (select book1080 ![0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,0,0,2,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_2 : Scarce source1080 core1080 aux1080A domain1080A 2 :=
  use_cone map1080A_2 payable1080 node1080A_10

def cut1080A_12 : List (Row 7) := [(1,![-15,-13,3,5,-4,-4,1]), (1,![561,-104,-5678,6176,-5876,7930,-542]), (1,![1985,4800,2405,7106,-3373,-5714,9869]), (1,![-9783,8770,-7870,3365,7352,-2104,-1509])]

theorem node1080A_12 : Proves book1080 ![0,1,2,22,6,7,8,9,10,24,12,21,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_12) (by decide +kernel)

def cut1080A_13 : List (Row 7) := [(1,![-1,1,0,-1,-1,0,0]), (1,![5,5,-2,-4,1,3,-1]), (1,![1713,6384,4016,2995,542,-7736,9085]), (1,![2432,1342,-4678,8773,-8287,6315,3646]), (1,![-9545,7577,-7871,3746,5567,-491,-2029])]

theorem node1080A_13 : Proves book1080 ![0,1,23,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_13) (by decide +kernel)

def cut1080A_14 : List (Row 7) := [(1,![-2,1,2,-2,0,3,3]), (1,![2,-1,2,3,4,2,0]), (1,![-11,-10,4,5,-3,-3,0]), (1,![561,-104,-5678,6176,-5876,7930,-542]), (1,![1985,4800,2404,7106,-3373,-5714,9869]), (1,![-9783,8770,-7870,3365,7352,-2104,-1509])]

theorem node1080A_14 : Proves book1080 ![0,1,2,22,6,21,8,9,10,24,12,23,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_14) (by decide +kernel)

theorem node1080A_15 : Proves book1080 ![0,1,2,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] := by
  refine divide (g := {2,11}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 23 = ![0,1,23,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_13
  · have he : Function.update (![0,1,2,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 11 23 = ![0,1,2,22,6,21,8,9,10,24,12,23,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_14

theorem node1080A_16 : Proves book1080 ![0,1,2,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] := by
  refine divide (g := {11,5}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 11 21 = ![0,1,2,22,6,7,8,9,10,24,12,21,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_12
  · have he : Function.update (![0,1,2,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 5 21 = ![0,1,2,22,6,21,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_15

def cut1080A_17 : List (Row 7) := [(1,![9,9,-4,-5,3,5,-2]), (1,![-1502,-8105,-1368,-5256,616,5385,-9356]), (1,![9851,-5804,5998,-662,-7275,1845,3523]), (1,![813,-766,7881,-8479,6830,-8219,-137])]

theorem node1080A_17 : Proves book1080 ![0,1,24,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_17) (by decide +kernel)

theorem node1080A_18 : Proves book1080 ![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {9,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![0,1,2,22,6,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_16
  · have he : Function.update (![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_17

def cut1080A_19 : List (Row 7) := [(1,![5,2,5,11,7,1,-7]), (1,![24,17,-10,-15,10,7,1]), (1,![2611,1070,5765,-1365,1689,-8780,4848]), (1,![6064,1219,-507,7540,-8463,2888,7370]), (1,![-7508,9866,-8153,6423,5048,-3812,4706])]

theorem node1080A_19 : Proves book1080 ![0,1,2,5,22,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_19) (by decide +kernel)

def cut1080A_20 : List (Row 7) := [(1,![-2,-2,2,2,0,0,2]), (1,![-9787,-21,-6714,1281,3776,1835,-5151]), (1,![-1556,8705,-541,64,6828,-8772,5524]), (1,![1327,4918,-7388,9915,-6251,4432,6551])]

theorem node1080A_20 : Proves book1080 ![0,1,24,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_20) (by decide +kernel)

theorem node1080A_21 : Proves book1080 ![0,1,2,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {9,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![0,1,2,5,22,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_19
  · have he : Function.update (![0,1,2,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_20

theorem node1080A_22 : Proves book1080 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {3,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 3 22 = ![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_18
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![0,1,2,5,22,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_21

theorem map1080A_4 :
    MapOK source1080 core1080 aux1080A domain1080A 4 (select book1080 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,0,0,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_4 : Scarce source1080 core1080 aux1080A domain1080A 4 :=
  use_cone map1080A_4 payable1080 node1080A_22

def cut1080A_24 : List (Row 7) := [(1,![-1,1,0,-1,0,1,1]), (1,![2,1,-2,-2,1,3,-1]), (1,![-7985,-3028,-5752,4066,-964,5910,-4642]), (1,![-5278,-1472,1482,-7949,8050,-5738,-7738]), (1,![-2889,9414,-8042,4499,5851,-5666,4306])]

theorem node1080A_24 : Proves book1080 ![0,1,2,4,5,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_24) (by decide +kernel)

def cut1080A_25 : List (Row 7) := [(1,![6,0,-2,5,2,-3,-6]), (1,![5,5,-6,-8,2,5,-2]), (1,![9815,-624,6971,-1878,-4128,-930,4523]), (1,![-46,9050,-605,361,6049,-8460,6210]), (1,![1903,4204,-7141,9813,-6806,5246,6398])]

theorem node1080A_25 : Proves book1080 ![0,1,24,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_25) (by decide +kernel)

theorem node1080A_26 : Proves book1080 ![0,1,2,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {9,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![0,1,2,4,5,7,8,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_24
  · have he : Function.update (![0,1,2,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_25

theorem map1080A_6 :
    MapOK source1080 core1080 aux1080A domain1080A 6 (select book1080 ![0,1,2,4,5,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,0,3,4,0,5,6,7,8,9,10,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_6 : Scarce source1080 core1080 aux1080A domain1080A 6 :=
  use_cone map1080A_6 payable1080 node1080A_26

def cut1080A_28 : List (Row 7) := [(1,![-2,1,2,-1,2,5,3]), (1,![7,2,4,8,7,3,-7]), (1,![-6,-6,13,13,-6,-6,6]), (1,![-9989,-1542,-3656,1960,4788,-1428,-5089]), (1,![229,2071,7051,-7108,8294,-9152,1491]), (1,![-347,9659,-6072,6752,2871,-3763,8476])]

theorem node1080A_28 : Proves book1080 ![0,1,24,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_28) (by decide +kernel)

def cut1080A_29 : List (Row 7) := [(1,![-2,0,0,-1,1,2,2]), (1,![-3,-3,3,5,-3,-2,3]), (1,![-1632,-933,-5267,4853,-4397,9162,-3590]), (1,![-9629,-3078,-1484,-970,6299,-2131,-7109]), (1,![-2139,9466,-8368,8687,6399,-3389,6045])]

theorem node1080A_29 : Proves book1080 ![0,1,2,4,5,22,7,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_29) (by decide +kernel)

theorem node1080A_30 : Proves book1080 ![0,1,2,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {2,9}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_28
  · have he : Function.update (![0,1,2,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![0,1,2,4,5,22,7,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_29

def cut1080A_31 : List (Row 7) := [(1,![-4,3,2,0,-5,-1,-1]), (1,![-1,-6,4,9,-1,-3,4]), (1,![-8172,-5910,1272,-3442,4807,-2695,-6756]), (1,![5099,-7522,5326,-5665,-6835,3111,-1804]), (1,![-2679,-2907,-8365,7485,-5489,9111,-7145])]

theorem node1080A_31 : Proves book1080 ![0,1,24,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_31) (by decide +kernel)

def cut1080A_32 : List (Row 7) := [(1,![-1,1,-1,-1,-1,0,1]), (1,![3,2,-1,-3,2,1,-1]), (1,![-6797,-1612,2581,-4185,7749,-6973,-1894]), (1,![-5976,-5480,-3425,-877,-1673,7156,-9808]), (1,![-4249,8206,-9031,9037,6092,363,-424])]

theorem node1080A_32 : Proves book1080 ![0,1,2,4,22,6,7,9,10,24,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_32) (by decide +kernel)

theorem node1080A_33 : Proves book1080 ![0,1,2,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {2,9}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_31
  · have he : Function.update (![0,1,2,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 9 24 = ![0,1,2,4,22,6,7,9,10,24,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_32

theorem node1080A_34 : Proves book1080 ![0,1,2,4,5,6,7,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {5,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 5 22 = ![0,1,2,4,5,22,7,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_30
  · have he : Function.update (![0,1,2,4,5,6,7,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![0,1,2,4,22,6,7,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_33

theorem map1080A_8 :
    MapOK source1080 core1080 aux1080A domain1080A 8 (select book1080 ![0,1,2,4,5,6,7,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,0,3,4,5,6,0,7,8,9,10,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_8 : Scarce source1080 core1080 aux1080A domain1080A 8 :=
  use_cone map1080A_8 payable1080 node1080A_34

def cut1080A_36 : List (Row 7) := [(1,![1,-1,0,1,1,-1,-1]), (1,![4,2,-2,-2,1,3,-2]), (1,![3154,-8898,4615,-1652,-6758,3801,-613]), (1,![-3807,-3942,2992,-9205,7104,-2261,-7372]), (1,![-8690,-2290,-8349,3536,-1955,8967,-6725])]

theorem node1080A_36 : Proves book1080 ![0,1,23,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_36) (by decide +kernel)

def cut1080A_37 : List (Row 7) := [(1,![0,0,0,0,1,0,0]), (1,![-2,1,0,-2,-1,1,3]), (1,![6,2,-2,-3,1,6,-1]), (1,![-378,7636,-2474,-2831,8975,-6783,-136]), (1,![-681,-6419,5436,-9519,2567,-1688,-5589]), (1,![-9968,-670,-8018,1150,3580,7149,-8289])]

theorem node1080A_37 : Proves book1080 ![0,1,2,4,22,6,7,8,9,10,24,23,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_37) (by decide +kernel)

theorem node1080A_38 : Proves book1080 ![0,1,2,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] := by
  refine divide (g := {2,11}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 23 = ![0,1,23,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_36
  · have he : Function.update (![0,1,2,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 11 23 = ![0,1,2,4,22,6,7,8,9,10,24,23,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_37

def cut1080A_39 : List (Row 7) := [(1,![-4,0,1,-3,1,2,5]), (1,![7,5,-1,-5,4,9,-1]), (1,![-957,-5272,-392,4456,-7857,9466,-1394]), (1,![-9944,38,-6328,-568,6173,3091,-7160]), (1,![-414,8495,-7731,8932,-337,891,6838])]

theorem node1080A_39 : Proves book1080 ![0,1,2,4,5,22,7,8,9,10,24,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_39) (by decide +kernel)

theorem node1080A_40 : Proves book1080 ![0,1,2,4,5,6,7,8,9,10,24,13,14,16,17,18,19,20] := by
  refine divide (g := {4,5}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,24,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![0,1,2,4,22,6,7,8,9,10,24,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_38
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,24,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 5 22 = ![0,1,2,4,5,22,7,8,9,10,24,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_39

def cut1080A_41 : List (Row 7) := [(1,![2,-1,0,3,2,-1,-2]), (1,![5,2,-2,-3,1,3,-2]), (1,![3552,-8906,4474,-1939,-6361,3722,-890]), (1,![-4905,-4045,2191,-8717,7169,-1818,-7930]), (1,![-7955,-2067,-8669,4497,-2848,9099,-6023])]

theorem node1080A_41 : Proves book1080 ![0,1,24,4,22,6,7,8,9,10,11,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_41) (by decide +kernel)

def cut1080A_42 : List (Row 7) := [(1,![3,-2,-1,4,3,-1,-2]), (1,![-11,-7,10,10,-6,-9,4]), (1,![-9787,1835,-6714,1280,5152,-21,-3776]), (1,![-1557,-8772,-542,64,-5524,8705,-6828]), (1,![-1326,-4432,7388,-9915,6551,-4917,-6252])]

theorem node1080A_42 : Proves book1080 ![0,1,24,4,5,22,7,8,9,10,11,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut1080A_42) (by decide +kernel)

theorem node1080A_43 : Proves book1080 ![0,1,24,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] := by
  refine divide (g := {4,5}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,24,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 4 22 = ![0,1,24,4,22,6,7,8,9,10,11,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_41
  · have he : Function.update (![0,1,24,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 5 22 = ![0,1,24,4,5,22,7,8,9,10,11,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_42

theorem node1080A_44 : Proves book1080 ![0,1,2,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] := by
  refine divide (g := {10,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 10 24 = ![0,1,2,4,5,6,7,8,9,10,24,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_40
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] : Fin 18 → Fin 25) 2 24 = ![0,1,24,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080A_43

theorem map1080A_12 :
    MapOK source1080 core1080 aux1080A domain1080A 12 (select book1080 ![0,1,2,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20])
      ![0,1,2,0,3,4,5,6,7,8,9,10,0,11] ![0,12,0,0,0,13,0,14,0,0,15,16,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080A_12 : Scarce source1080 core1080 aux1080A domain1080A 12 :=
  use_cone map1080A_12 payable1080 node1080A_44

theorem ready1080A : Ready source1080 domain1080A := by
  refine solve body1080 (by decide +kernel) (by decide +kernel) cover1080A ?_
  intro j hj
  simp only [core1080,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch1080A_0
  · exact branch1080A_2
  · exact branch1080A_4
  · exact branch1080A_6
  · exact branch1080A_8
  · exact branch1080A_12

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
