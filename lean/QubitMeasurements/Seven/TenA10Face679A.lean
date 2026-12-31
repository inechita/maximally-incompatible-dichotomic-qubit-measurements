import QubitMeasurements.Seven.TenA10Data679

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux679A : Finset (Fin 14) := {2,6,8,13}
def domain679A : Finset (Fin 14) := (Finset.univ |>.erase 4)

theorem grants679A :
    ∀ j ∈ domain679A, Grant (paidRow679 j) source679 (band core679 aux679A j) :=
  by decide +kernel

theorem cover679A : Paid source679 core679 aux679A domain679A :=
  fun j hj => ⟨_,grants679A j hj⟩

def cut679A_0 : List (Row 7) := [(1,![-2,1,0,-1,-3,0,1]), (1,![5,3,1,-9,1,-1,2]), (1,![2428,2000,-6635,-115,317,7815,-2396]), (1,![-7128,5041,-6904,-994,9594,-5227,375]), (1,![-6577,-8400,2874,-9948,2795,3399,-9699])]

theorem node679A_0 : Proves book679 ![0,2,3,5,6,19,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_0) (by decide +kernel)

def cut679A_1 : List (Row 7) := [(1,![-5,3,-2,-3,-5,2,4]), (1,![-10,-7,-1,13,-2,0,-1]), (1,![-4266,-1229,6532,-2119,1804,-9083,4213]), (1,![-2985,7934,-7191,2787,8285,-3578,582]), (1,![-8535,-5958,-2363,-9365,5297,2156,-9048])]

theorem node679A_1 : Proves book679 ![0,2,3,5,19,7,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_1) (by decide +kernel)

theorem node679A_2 : Proves book679 ![0,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18] := by
  refine divide (g := {5,4}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 5 19 = ![0,2,3,5,6,19,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_0
  · have he : Function.update (![0,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 4 19 = ![0,2,3,5,19,7,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_1

theorem map679A_1 :
    MapOK source679 core679 aux679A domain679A 1 (select book679 ![0,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18])
      ![0,0,1,2,0,3,4,5,6,7,8,9,10,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_1 : Scarce source679 core679 aux679A domain679A 1 :=
  use_cone map679A_1 payable679 node679A_2

def cut679A_4 : List (Row 7) := [(1,![-1,-1,-1,-1,-2,-1,0]), (1,![0,4,-2,-5,1,0,0]), (1,![116,-1127,-4825,1599,-1984,9543,-3672]), (1,![-9573,499,-7055,4442,7546,-2898,-861]), (1,![-2881,-9922,5187,-8813,6251,700,-9259])]

theorem node679A_4 : Proves book679 ![0,1,2,5,6,19,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_4) (by decide +kernel)

def cut679A_5 : List (Row 7) := [(1,![1,2,1,2,1,0,-2]), (1,![0,-7,3,7,-2,0,0]), (1,![6369,-2209,-933,-2694,-4797,8727,-4041]), (1,![-5565,2324,-9826,7485,73,4876,-2319]), (1,![-5332,-9470,-1591,-6057,8772,181,-8846])]

theorem node679A_5 : Proves book679 ![0,1,2,5,19,7,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_5) (by decide +kernel)

theorem node679A_6 : Proves book679 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18] := by
  refine divide (g := {5,4}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 5 19 = ![0,1,2,5,6,19,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_4
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 4 19 = ![0,1,2,5,19,7,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_5

theorem map679A_3 :
    MapOK source679 core679 aux679A domain679A 3 (select book679 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18])
      ![0,1,2,0,0,3,4,5,6,7,8,9,10,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_3 : Scarce source679 core679 aux679A domain679A 3 :=
  use_cone map679A_3 payable679 node679A_6

def cut679A_8 : List (Row 7) := [(1,![5,3,0,-3,3,-1,2]), (1,![-2086,-2524,4760,-1087,501,-8321,1621]), (1,![6898,635,2721,4732,-9584,-253,6711]), (1,![-6930,9653,-8361,8740,2803,-5537,7232])]

theorem node679A_8 : Proves book679 ![0,1,2,3,6,19,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_8) (by decide +kernel)

def cut679A_9 : List (Row 7) := [(1,![6,-2,-5,0,4,-3,2]), (1,![4,10,3,-6,3,1,1]), (1,![-4184,-2488,4581,-3294,4458,-7826,1381]), (1,![4233,2677,4461,5434,-7457,-5333,9655]), (1,![-8034,9306,-7686,7719,4949,-3204,2200])]

theorem node679A_9 : Proves book679 ![0,1,2,3,19,7,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_9) (by decide +kernel)

theorem node679A_10 : Proves book679 ![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18] := by
  refine divide (g := {5,4}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 5 19 = ![0,1,2,3,6,19,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_8
  · have he : Function.update (![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 4 19 = ![0,1,2,3,19,7,8,9,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_9

theorem map679A_5 :
    MapOK source679 core679 aux679A domain679A 5 (select book679 ![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18])
      ![0,1,2,3,0,0,4,5,6,7,8,9,10,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_5 : Scarce source679 core679 aux679A domain679A 5 :=
  use_cone map679A_5 payable679 node679A_10

def cut679A_12 : List (Row 7) := [(1,![-2,3,2,-2,-3,-1,-1]), (1,![8,-15,2,-4,-10,-26,3]), (1,![-4985,-3596,-695,4563,-3975,1388,-260]), (1,![-7224,-5053,-792,-5301,7485,-2362,-9577]), (1,![-4788,7842,-9942,7144,5304,-9615,2859])]

theorem node679A_12 : Proves book679 ![0,1,2,3,5,6,8,9,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_12) (by decide +kernel)

theorem map679A_7 :
    MapOK source679 core679 aux679A domain679A 7 (select book679 ![0,1,2,3,5,6,8,9,10,11,12,13,14,16,17,18])
      ![0,1,2,3,0,4,5,0,6,7,8,9,10,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_7 : Scarce source679 core679 aux679A domain679A 7 :=
  use_cone map679A_7 payable679 node679A_12

def cut679A_14 : List (Row 7) := [(1,![1,-1,1,1,2,1,1]), (1,![3,1,-2,-3,3,1,-1]), (1,![-94,198,-4428,3156,-2565,9190,-3016]), (1,![-9596,-4637,-1150,-165,6832,-964,-7237]), (1,![-2806,8855,-8890,9485,6834,-3818,6204])]

theorem node679A_14 : Proves book679 ![0,1,2,3,5,6,19,8,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_14) (by decide +kernel)

def cut679A_15 : List (Row 7) := [(1,![-3,1,-1,-1,-2,0,1]), (1,![3,5,-2,-7,3,1,-1]), (1,![-5110,-1152,3605,-2676,5914,-8990,2178]), (1,![-6713,-7303,-1364,-3488,2180,4332,-9675]), (1,![-5365,6731,-9225,8980,7761,612,-1272])]

theorem node679A_15 : Proves book679 ![0,1,2,3,5,19,7,8,10,11,12,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_15) (by decide +kernel)

theorem node679A_16 : Proves book679 ![0,1,2,3,5,6,7,8,10,11,12,13,14,16,17,18] := by
  refine divide (g := {6,5}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 6 19 = ![0,1,2,3,5,6,19,8,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_14
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,16,17,18] : Fin 16 → Fin 20) 5 19 = ![0,1,2,3,5,19,7,8,10,11,12,13,14,16,17,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679A_15

theorem map679A_9 :
    MapOK source679 core679 aux679A domain679A 9 (select book679 ![0,1,2,3,5,6,7,8,10,11,12,13,14,16,17,18])
      ![0,1,2,3,0,4,5,6,7,0,8,9,10,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_9 : Scarce source679 core679 aux679A domain679A 9 :=
  use_cone map679A_9 payable679 node679A_16

def cut679A_18 : List (Row 7) := [(1,![1,-1,0,0,1,0,0]), (1,![-1,-2,0,3,-1,0,0]), (1,![-2712,-73,1131,-700,3033,-4870,760]), (1,![2377,-9709,8323,-9689,-2362,-137,-5200]), (1,![-9325,-2384,-5424,-2366,9229,8731,-8506])]

theorem node679A_18 : Proves book679 ![0,1,2,3,5,6,7,8,9,10,11,13,14,16,17,18] :=
  Thirteen.Loss.terminal (l := cut679A_18) (by decide +kernel)

theorem map679A_12 :
    MapOK source679 core679 aux679A domain679A 12 (select book679 ![0,1,2,3,5,6,7,8,9,10,11,13,14,16,17,18])
      ![0,1,2,3,0,4,5,6,7,8,9,10,0,11] ![0,0,12,0,0,0,13,0,14,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679A_12 : Scarce source679 core679 aux679A domain679A 12 :=
  use_cone map679A_12 payable679 node679A_18

theorem ready679A : Ready source679 domain679A := by
  refine solve body679 (by decide +kernel) (by decide +kernel) cover679A ?_
  intro j hj
  simp only [core679,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch679A_1
  · exact branch679A_3
  · exact branch679A_5
  · exact branch679A_7
  · exact branch679A_9
  · exact branch679A_12

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
