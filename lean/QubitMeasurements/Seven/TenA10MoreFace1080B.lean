import QubitMeasurements.Seven.TenA10MoreData1080

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux1080B : Finset (Fin 14) := {1,3,5,11,13}
def domain1080B : Finset (Fin 14) := ((Finset.univ |>.erase 7) |>.erase 10)

theorem grants1080B :
    ∀ j ∈ domain1080B, Grant (paidRow1080 j) source1080 (band core1080 aux1080B j) :=
  by decide +kernel

theorem cover1080B : Paid source1080 core1080 aux1080B domain1080B :=
  fun j hj => ⟨_,grants1080B j hj⟩

def cut1080B_0 : List (Row 7) := [(1,![-6,0,0,1,-5,-1,2]), (1,![1,5,-4,-11,-2,1,3]), (1,![3512,-4386,823,-1776,-6790,3712,-5081]), (1,![-6219,1729,-6345,-286,4206,7180,-7094]), (1,![-6998,-8818,7684,-9836,6015,-5886,-4883])]

theorem node1080B_0 : Proves book1080 ![1,24,3,4,5,6,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_0) (by decide +kernel)

def cut1080B_1 : List (Row 7) := [(1,![-23,-9,0,35,1,-6,-6]), (1,![769,-5600,-153,-726,-6134,6601,-5238]), (1,![-1433,5733,-9870,343,5743,5641,-5714]), (1,![-9865,-5978,1589,-9966,5418,-4956,-6315])]

theorem node1080B_1 : Proves book1080 ![1,2,3,4,22,6,8,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_1) (by decide +kernel)

def cut1080B_2 : List (Row 7) := [(1,![0,0,1,0,0,1,0]), (1,![0,2,0,-3,-1,0,1]), (1,![844,-2288,-1936,-1505,-2980,7994,-5410]), (1,![-5881,5945,-7890,119,8739,1780,-2823]), (1,![-8041,-7706,5828,-9883,3836,-5735,-7920])]

theorem node1080B_2 : Proves book1080 ![1,2,3,4,5,22,8,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_2) (by decide +kernel)

theorem node1080B_3 : Proves book1080 ![1,2,3,4,5,6,8,9,24,12,13,14,15,16,19,20] := by
  refine divide (g := {4,5}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,8,9,24,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 4 22 = ![1,2,3,4,22,6,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_1
  · have he : Function.update (![1,2,3,4,5,6,8,9,24,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![1,2,3,4,5,22,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_2

theorem node1080B_4 : Proves book1080 ![1,2,3,4,5,6,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {1,8}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 1 24 = ![1,24,3,4,5,6,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_0
  · have he : Function.update (![1,2,3,4,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 8 24 = ![1,2,3,4,5,6,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_3

theorem map1080B_0 :
    MapOK source1080 core1080 aux1080B domain1080B 0 (select book1080 ![1,2,3,4,5,6,8,9,11,12,13,14,15,16,19,20])
      ![0,0,1,2,3,4,5,0,6,7,0,8,9,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_0 : Scarce source1080 core1080 aux1080B domain1080B 0 :=
  use_cone map1080B_0 payable1080 node1080B_4

def cut1080B_6 : List (Row 7) := [(1,![1,0,1,1,0,-1,-1]), (1,![1760,-2229,-834,-1589,-1680,6155,-5343]), (1,![-9501,-825,-5484,5798,4299,983,-3873]), (1,![-2568,-9711,8318,-7988,8869,-7817,-7511])]

theorem node1080B_6 : Proves book1080 ![0,1,3,4,5,22,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_6) (by decide +kernel)

def cut1080B_7 : List (Row 7) := [(1,![3,0,1,4,1,-2,-3]), (1,![0,8,0,-3,4,0,-2]), (1,![5635,-1978,-195,-4465,-1845,5989,-4440]), (1,![-7441,-1121,-8987,3985,2858,4686,-7425]), (1,![-3585,-9736,4376,-8009,9402,-6491,-5012])]

theorem node1080B_7 : Proves book1080 ![0,1,3,4,22,6,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_7) (by decide +kernel)

theorem node1080B_8 : Proves book1080 ![0,1,3,4,5,6,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {5,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,3,4,5,22,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_6
  · have he : Function.update (![0,1,3,4,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 4 22 = ![0,1,3,4,22,6,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_7

theorem map1080B_2 :
    MapOK source1080 core1080 aux1080B domain1080B 2 (select book1080 ![0,1,3,4,5,6,8,9,11,12,13,14,15,16,19,20])
      ![0,1,0,2,3,4,5,0,6,7,0,8,9,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_2 : Scarce source1080 core1080 aux1080B domain1080B 2 :=
  use_cone map1080B_2 payable1080 node1080B_8

def cut1080B_10 : List (Row 7) := [(1,![0,-1,1,1,2,1,0]), (1,![11,7,-2,-5,7,-1,2]), (1,![-979,440,3677,1335,1043,-9147,5686]), (1,![7095,487,669,5575,-9387,3664,7061]), (1,![-6976,9976,-9273,8191,3281,1691,4217])]

theorem node1080B_10 : Proves book1080 ![0,1,2,3,5,22,8,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_10) (by decide +kernel)

def cut1080B_11 : List (Row 7) := [(1,![1,0,0,1,1,0,0]), (1,![5,6,-1,-4,4,0,1]), (1,![-193,514,2596,1635,201,-5636,6960]), (1,![9868,-2724,2867,-1371,-8741,2996,2405]), (1,![-1592,9606,-9219,9768,-4849,7696,6762])]

theorem node1080B_11 : Proves book1080 ![0,1,24,3,5,22,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_11) (by decide +kernel)

theorem node1080B_12 : Proves book1080 ![0,1,2,3,5,22,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {8,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,22,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 8 24 = ![0,1,2,3,5,22,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_10
  · have he : Function.update (![0,1,2,3,5,22,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 2 24 = ![0,1,24,3,5,22,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_11

def cut1080B_13 : List (Row 7) := [(1,![-4,1,2,-1,-4,0,-2]), (1,![-2,-7,-2,5,0,0,-3]), (1,![5264,1998,-3513,2972,-7161,8588,-477]), (1,![785,-1357,-2596,-7252,5153,5029,-9907]), (1,![-8464,9702,-8993,6208,4705,956,-1255])]

theorem node1080B_13 : Proves book1080 ![0,1,2,3,22,6,8,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_13) (by decide +kernel)

def cut1080B_14 : List (Row 7) := [(1,![3,0,-1,2,3,-1,-1]), (1,![2,5,0,-4,0,1,-1]), (1,![-2611,5146,2040,2493,2698,-6789,6420]), (1,![9081,-995,3558,2558,-8847,1487,7658]), (1,![-3266,8514,-9118,9338,-3797,7187,315])]

theorem node1080B_14 : Proves book1080 ![0,1,24,3,22,6,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_14) (by decide +kernel)

theorem node1080B_15 : Proves book1080 ![0,1,2,3,22,6,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {8,2}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,22,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 8 24 = ![0,1,2,3,22,6,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_13
  · have he : Function.update (![0,1,2,3,22,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 2 24 = ![0,1,24,3,22,6,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_14

theorem node1080B_16 : Proves book1080 ![0,1,2,3,5,6,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {5,4}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,2,3,5,22,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_12
  · have he : Function.update (![0,1,2,3,5,6,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 4 22 = ![0,1,2,3,22,6,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_15

theorem map1080B_4 :
    MapOK source1080 core1080 aux1080B domain1080B 4 (select book1080 ![0,1,2,3,5,6,8,9,11,12,13,14,15,16,19,20])
      ![0,1,2,3,0,4,5,0,6,7,0,8,9,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_4 : Scarce source1080 core1080 aux1080B domain1080B 4 :=
  use_cone map1080B_4 payable1080 node1080B_16

def cut1080B_18 : List (Row 7) := [(1,![1,2,2,3,-2,-3,-2]), (1,![2,3,-2,-3,-1,3,-7]), (1,![1760,6155,-834,-1589,5342,-2229,1680]), (1,![-9501,983,-5484,5798,3873,-825,-4299]), (1,![-2568,-7817,8318,-7989,7511,-9711,-8869])]

theorem node1080B_18 : Proves book1080 ![0,1,24,3,4,5,8,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_18) (by decide +kernel)

def cut1080B_19 : List (Row 7) := [(1,![1,-1,-3,-2,-1,0,0]), (1,![3,2,-2,3,-5,-7,-2]), (1,![5635,5989,-195,-4465,4440,-1978,1845]), (1,![-7441,4686,-8987,3985,7425,-1121,-2858]), (1,![-3585,-6491,4376,-8009,5012,-9736,-9402])]

theorem node1080B_19 : Proves book1080 ![0,1,2,3,4,5,8,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_19) (by decide +kernel)

theorem node1080B_20 : Proves book1080 ![0,1,2,3,4,5,8,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {2,8}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 2 24 = ![0,1,24,3,4,5,8,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_18
  · have he : Function.update (![0,1,2,3,4,5,8,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 8 24 = ![0,1,2,3,4,5,8,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_19

theorem map1080B_6 :
    MapOK source1080 core1080 aux1080B domain1080B 6 (select book1080 ![0,1,2,3,4,5,8,9,11,12,13,14,15,16,19,20])
      ![0,1,2,3,4,5,0,0,6,7,0,8,9,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_6 : Scarce source1080 core1080 aux1080B domain1080B 6 :=
  use_cone map1080B_6 payable1080 node1080B_20

def cut1080B_22 : List (Row 7) := [(1,![2,1,1,2,0,-1,-1]), (1,![-1,-2,0,2,-2,-2,2]), (1,![0,4908,0,0,6393,-4908,6393]), (1,![-9857,-698,-3929,5792,6379,-698,-6379]), (1,![-1672,-8682,9193,-8149,4289,-8682,-4290])]

theorem node1080B_22 : Proves book1080 ![0,1,24,3,4,5,22,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_22) (by decide +kernel)

def cut1080B_23 : List (Row 7) := [(1,![8,2,2,4,2,-5,-8]), (1,![4,6,-7,-18,5,7,-9]), (1,![-1087,7844,-2059,1540,6611,-3345,4425]), (1,![-9708,-4644,-702,303,6964,-3290,-7477]), (1,![-2131,4108,-9759,9874,-2784,8829,-4946])]

theorem node1080B_23 : Proves book1080 ![0,1,24,3,4,22,6,9,11,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_23) (by decide +kernel)

theorem node1080B_24 : Proves book1080 ![0,1,24,3,4,5,6,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {6,5}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,24,3,4,5,6,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 6 22 = ![0,1,24,3,4,5,22,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_22
  · have he : Function.update (![0,1,24,3,4,5,6,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,24,3,4,22,6,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_23

def cut1080B_25 : List (Row 7) := [(1,![0,0,0,1,-1,-1,0]), (1,![-1,0,1,0,0,1,1]), (1,![-1086,-3347,-2060,1540,-4424,7843,-6610]), (1,![-9708,-3290,-701,303,7477,-4644,-6965]), (1,![-2131,8828,-9758,9874,4947,4109,2785])]

theorem node1080B_25 : Proves book1080 ![0,1,2,3,4,5,22,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_25) (by decide +kernel)

def cut1080B_26 : List (Row 7) := [(1,![3,0,2,1,2,-1,-3]), (1,![4,10,-10,-29,9,8,-10]), (1,![-2,5936,129,99,6143,-6149,6223]), (1,![-9172,-6075,1708,-1873,5253,-5995,-5324]), (1,![-3980,5275,-9850,9820,5885,5119,-5735])]

theorem node1080B_26 : Proves book1080 ![0,1,2,3,4,22,6,9,24,12,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_26) (by decide +kernel)

theorem node1080B_27 : Proves book1080 ![0,1,2,3,4,5,6,9,24,12,13,14,15,16,19,20] := by
  refine divide (g := {6,5}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,9,24,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 6 22 = ![0,1,2,3,4,5,22,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_25
  · have he : Function.update (![0,1,2,3,4,5,6,9,24,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,2,3,4,22,6,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_26

theorem node1080B_28 : Proves book1080 ![0,1,2,3,4,5,6,9,11,12,13,14,15,16,19,20] := by
  refine divide (g := {2,8}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 2 24 = ![0,1,24,3,4,5,6,9,11,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_24
  · have he : Function.update (![0,1,2,3,4,5,6,9,11,12,13,14,15,16,19,20] : Fin 16 → Fin 25) 8 24 = ![0,1,2,3,4,5,6,9,24,12,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_27

theorem map1080B_8 :
    MapOK source1080 core1080 aux1080B domain1080B 8 (select book1080 ![0,1,2,3,4,5,6,9,11,12,13,14,15,16,19,20])
      ![0,1,2,3,4,5,6,0,0,7,0,8,9,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_8 : Scarce source1080 core1080 aux1080B domain1080B 8 :=
  use_cone map1080B_8 payable1080 node1080B_28

def cut1080B_30 : List (Row 7) := [(1,![-2,1,0,-3,-2,0,2]), (1,![6,0,0,-4,-2,6,-4]), (1,![-1247,-8770,3335,1321,-6122,716,-624]), (1,![-7438,-4052,-818,-5243,6702,-138,-9555]), (1,![-6564,2574,-9390,8410,-4192,9971,-2877])]

theorem node1080B_30 : Proves book1080 ![0,1,24,3,4,22,6,8,9,11,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_30) (by decide +kernel)

def cut1080B_31 : List (Row 7) := [(1,![-1,0,-1,-3,-1,1,1]), (1,![8,1,0,-3,0,7,-7]), (1,![-93,-5561,2448,1341,-6904,862,-452]), (1,![-9901,-2779,-3016,1428,2492,2796,-8614]), (1,![-1384,7831,-9212,9804,-6789,9560,5054])]

theorem node1080B_31 : Proves book1080 ![0,1,24,3,4,5,22,8,9,11,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_31) (by decide +kernel)

theorem node1080B_32 : Proves book1080 ![0,1,24,3,4,5,6,8,9,11,13,14,15,16,19,20] := by
  refine divide (g := {5,6}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,24,3,4,5,6,8,9,11,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,24,3,4,22,6,8,9,11,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_30
  · have he : Function.update (![0,1,24,3,4,5,6,8,9,11,13,14,15,16,19,20] : Fin 16 → Fin 25) 6 22 = ![0,1,24,3,4,5,22,8,9,11,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_31

def cut1080B_33 : List (Row 7) := [(1,![-1,0,-2,-3,-2,0,1]), (1,![-5405,-7719,1897,3958,-7272,875,-1276]), (1,![-5357,-4082,386,-6330,6390,-1751,-9290]), (1,![-6485,4870,-9809,6650,2499,9805,-3468])]

theorem node1080B_33 : Proves book1080 ![0,1,2,3,4,22,6,8,9,24,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_33) (by decide +kernel)

def cut1080B_34 : List (Row 7) := [(1,![1,-1,1,2,2,1,0]), (1,![8,2,-1,-7,1,10,-3]), (1,![-2612,-6789,2040,2494,-6421,5143,-2699]), (1,![-9081,-1486,-3558,-2557,7657,995,-8847]), (1,![-3266,7187,-9118,9338,-316,8516,3797])]

theorem node1080B_34 : Proves book1080 ![0,1,2,3,4,5,22,8,9,24,13,14,15,16,19,20] :=
  Thirteen.Loss.terminal (l := cut1080B_34) (by decide +kernel)

theorem node1080B_35 : Proves book1080 ![0,1,2,3,4,5,6,8,9,24,13,14,15,16,19,20] := by
  refine divide (g := {5,6}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,24,13,14,15,16,19,20] : Fin 16 → Fin 25) 5 22 = ![0,1,2,3,4,22,6,8,9,24,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_33
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,24,13,14,15,16,19,20] : Fin 16 → Fin 25) 6 22 = ![0,1,2,3,4,5,22,8,9,24,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_34

theorem node1080B_36 : Proves book1080 ![0,1,2,3,4,5,6,8,9,11,13,14,15,16,19,20] := by
  refine divide (g := {2,9}) (t := 24) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,11,13,14,15,16,19,20] : Fin 16 → Fin 25) 2 24 = ![0,1,24,3,4,5,6,8,9,11,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_32
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,11,13,14,15,16,19,20] : Fin 16 → Fin 25) 9 24 = ![0,1,2,3,4,5,6,8,9,24,13,14,15,16,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node1080B_35

theorem map1080B_12 :
    MapOK source1080 core1080 aux1080B domain1080B 12 (select book1080 ![0,1,2,3,4,5,6,8,9,11,13,14,15,16,19,20])
      ![0,1,2,3,4,5,6,0,7,8,0,9,0,10] ![0,11,0,12,0,13,0,0,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch1080B_12 : Scarce source1080 core1080 aux1080B domain1080B 12 :=
  use_cone map1080B_12 payable1080 node1080B_36

theorem ready1080B : Ready source1080 domain1080B := by
  refine solve body1080 (by decide +kernel) (by decide +kernel) cover1080B ?_
  intro j hj
  simp only [core1080,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch1080B_0
  · exact branch1080B_2
  · exact branch1080B_4
  · exact branch1080B_6
  · exact branch1080B_8
  · exact branch1080B_12

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
