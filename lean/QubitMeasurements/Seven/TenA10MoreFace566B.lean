import QubitMeasurements.Seven.TenA10MoreData566

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux566B : Finset (Fin 14) := {1,3,9,10,13}
def domain566B : Finset (Fin 14) := ((Finset.univ |>.erase 0) |>.erase 6)

theorem grants566B :
    ∀ j ∈ domain566B, Grant (paidRow566 j) source566 (band core566 aux566B j) :=
  by decide +kernel

theorem cover566B : Paid source566 core566 aux566B domain566B :=
  fun j hj => ⟨_,grants566B j hj⟩

def cut566B_0 : List (Row 7) := [(1,![3,-2,-2,1,1,-2,-1]), (1,![-5,-13,7,-5,2,0,-12]), (1,![-302,1977,7000,-3286,3905,-8580,4434]), (1,![-9968,-1397,-5134,7062,3328,-5131,422]), (1,![-706,9701,-4960,-6268,8581,-107,-8951])]

theorem node566B_0 : Proves book566 ![23,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_0) (by decide +kernel)

def cut566B_1 : List (Row 7) := [(1,![2,1,2,3,1,0,-2]), (1,![-4,-19,11,-15,-4,-1,-23]), (1,![5686,440,-1043,-1335,-3676,9147,-980]), (1,![-7061,-487,-9387,5575,668,3664,-7095]), (1,![-4216,-9976,3281,8192,-9274,1690,6976])]

theorem node566B_1 : Proves book566 ![1,3,4,5,7,23,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_1) (by decide +kernel)

theorem node566B_2 : Proves book566 ![1,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] := by
  refine divide (g := {0,5}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_0
  · have he : Function.update (![1,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,3,4,5,7,23,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_1

def cut566B_3 : List (Row 7) := [(1,![0,0,0,1,0,0,0]), (1,![1,3,-3,3,1,0,3]), (1,![6952,517,-202,-1639,-2602,5642,-185]), (1,![-2405,2723,-8747,-1367,2866,3002,-9868]), (1,![-6771,-9606,-4839,9768,-9218,7688,1597])]

theorem node566B_3 : Proves book566 ![1,3,4,21,7,23,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_3) (by decide +kernel)

def cut566B_4 : List (Row 7) := [(1,![-2,-2,-4,-6,0,2,5]), (1,![-3,12,-3,8,1,-1,9]), (1,![-6477,-5197,2778,2527,2171,-6893,2571]), (1,![-7606,984,-8853,2610,3543,1533,-9053]), (1,![-395,-8484,-3724,9315,-9094,7077,3377])]

theorem node566B_4 : Proves book566 ![23,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_4) (by decide +kernel)

theorem node566B_5 : Proves book566 ![1,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {5,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,3,4,21,7,23,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_3
  · have he : Function.update (![1,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_4

theorem node566B_6 : Proves book566 ![1,3,4,5,7,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {7,3}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,3,4,5,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 7 21 = ![1,3,4,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_2
  · have he : Function.update (![1,3,4,5,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 3 21 = ![1,3,4,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_5

theorem map566B_2 :
    MapOK source566 core566 aux566B domain566B 2 (select book566 ![1,3,4,5,7,8,9,10,11,12,13,15,16,18,19,20])
      ![0,0,0,1,2,3,0,4,5,6,7,8,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_2 : Scarce source566 core566 aux566B domain566B 2 :=
  use_cone map566B_2 payable566 node566B_6

def cut566B_8 : List (Row 7) := [(1,![-1,0,-1,-1,0,0,1]), (1,![-2,2,-2,5,2,-2,1]), (1,![-6610,-3347,4424,-1540,2060,-7843,-1086]), (1,![-6965,-3290,-7477,-303,701,4644,-9708]), (1,![-2785,-8828,4947,9874,-9758,4109,2131])]

theorem node566B_8 : Proves book566 ![1,2,3,5,7,23,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_8) (by decide +kernel)

def cut566B_9 : List (Row 7) := [(1,![-1,-3,-6,-1,-2,-2,5]), (1,![0,-7,6,-13,-4,1,-1]), (1,![-5832,-1729,5550,1333,3813,-9157,1789]), (1,![-7733,-7183,-3355,2892,-251,2892,-8562]), (1,![-2479,6736,-7610,-9477,9239,-2784,-4843])]

theorem node566B_9 : Proves book566 ![23,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_9) (by decide +kernel)

theorem node566B_10 : Proves book566 ![1,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] := by
  refine divide (g := {5,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,2,3,5,7,23,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_8
  · have he : Function.update (![1,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_9

def cut566B_11 : List (Row 7) := [(1,![-1,0,-1,-1,0,0,2]), (1,![1,-2,2,-3,-1,1,-1]), (1,![-6965,-4467,4719,-314,2125,-6146,-2147]), (1,![-3440,1078,-7734,-4623,4506,2319,-9588]), (1,![-6294,-8879,-4228,8859,-8669,7537,-1852])]

theorem node566B_11 : Proves book566 ![1,2,3,21,7,23,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_11) (by decide +kernel)

def cut566B_12 : List (Row 7) := [(1,![1,1,1,1,0,0,-2]), (1,![-1,2,-2,2,1,-1,1]), (1,![-5430,-5680,7630,2893,607,-6537,2493]), (1,![-8394,-3888,-6115,336,3369,10,-9609]), (1,![-139,7251,2086,-9564,9394,-7565,-1188])]

theorem node566B_12 : Proves book566 ![23,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_12) (by decide +kernel)

theorem node566B_13 : Proves book566 ![1,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {5,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,2,3,21,7,23,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_11
  · have he : Function.update (![1,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_12

theorem node566B_14 : Proves book566 ![1,2,3,5,7,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {7,3}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,5,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 7 21 = ![1,2,3,5,7,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_10
  · have he : Function.update (![1,2,3,5,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 3 21 = ![1,2,3,21,7,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_13

theorem map566B_4 :
    MapOK source566 core566 aux566B domain566B 4 (select book566 ![1,2,3,5,7,8,9,10,11,12,13,15,16,18,19,20])
      ![0,0,1,2,0,3,0,4,5,6,7,8,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_4 : Scarce source566 core566 aux566B domain566B 4 :=
  use_cone map566B_4 payable566 node566B_14

def cut566B_16 : List (Row 7) := [(1,![-1,-1,-2,-3,0,0,3]), (1,![0,-3,5,-4,-2,3,-3]), (1,![-5408,-3574,2909,738,1922,-7461,-608]), (1,![-2501,917,-6418,-4399,6084,792,-9669]), (1,![-8029,-9292,-7093,8948,-7698,6608,-2470])]

theorem node566B_16 : Proves book566 ![1,2,3,4,7,23,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_16) (by decide +kernel)

def cut566B_17 : List (Row 7) := [(1,![-1,0,0,0,0,0,0]), (1,![-1,-3,-2,-5,0,1,3]), (1,![-2,5,-5,2,1,-1,5]), (1,![-4262,-3759,5573,3277,685,-6958,4898]), (1,![-6559,-306,-4017,-2797,8461,-5342,-8273]), (1,![-6227,-9259,-7264,9022,-5282,4796,-2743])]

theorem node566B_17 : Proves book566 ![23,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_17) (by decide +kernel)

theorem node566B_18 : Proves book566 ![1,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {5,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,2,3,4,7,23,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_16
  · have he : Function.update (![1,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_17

theorem map566B_5 :
    MapOK source566 core566 aux566B domain566B 5 (select book566 ![1,2,3,4,7,8,9,10,11,12,13,15,16,18,19,20])
      ![0,0,1,2,3,0,0,4,5,6,7,8,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_5 : Scarce source566 core566 aux566B domain566B 5 :=
  use_cone map566B_5 payable566 node566B_18

def cut566B_20 : List (Row 7) := [(1,![1,-2,3,-2,-1,3,-2]), (1,![-5022,-4285,4074,-148,1048,-6287,-2198]), (1,![-2954,1671,-7057,-3056,5170,944,-9616]), (1,![-8124,-8877,-5794,9518,-8493,7716,-1629])]

theorem node566B_20 : Proves book566 ![1,2,3,4,21,23,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_20) (by decide +kernel)

def cut566B_21 : List (Row 7) := [(1,![1,1,1,2,0,0,-1]), (1,![-2,5,-3,6,2,-4,7]), (1,![-3036,-6131,7493,1087,-255,-6199,2820]), (1,![-8824,-2029,-5094,1590,6001,-4141,-9549]), (1,![-3593,-7634,-4229,9812,-7994,6664,918])]

theorem node566B_21 : Proves book566 ![23,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_21) (by decide +kernel)

theorem node566B_22 : Proves book566 ![1,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {5,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,2,3,4,21,23,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_20
  · have he : Function.update (![1,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_21

def cut566B_23 : List (Row 7) := [(1,![2,-8,6,-10,-1,9,-13]), (1,![-1285,-3767,5363,-1234,-198,-7132,550]), (1,![-7369,-8967,-2733,9655,-4055,2258,-2499]), (1,![-6633,2315,-7983,-2286,9137,-6633,-9665])]

theorem node566B_23 : Proves book566 ![23,2,3,4,5,8,9,22,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_23) (by decide +kernel)

def cut566B_24 : List (Row 7) := [(1,![-4,-3,-4,-6,-1,0,5]), (1,![-3,2,-1,9,3,-11,11]), (1,![-2014,-7633,7269,-1637,-1846,-4982,-1543]), (1,![-7883,-5719,-5298,8951,-2441,3400,-3934]), (1,![-5811,2998,-4365,-4143,9518,-7973,-9061])]

theorem node566B_24 : Proves book566 ![23,2,3,4,5,8,9,21,11,12,22,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_24) (by decide +kernel)

theorem node566B_25 : Proves book566 ![23,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] := by
  refine divide (g := {7,10}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![23,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 7 22 = ![23,2,3,4,5,8,9,22,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_23
  · have he : Function.update (![23,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 10 22 = ![23,2,3,4,5,8,9,21,11,12,22,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_24

def cut566B_26 : List (Row 7) := [(1,![-1,-9,-9,-8,1,-1,8]), (1,![-5,10,-9,21,3,-24,19]), (1,![-2809,-5575,5843,-1516,-962,-7144,-2088]), (1,![-7783,-569,-8099,1675,4868,-1321,-9614]), (1,![-5611,-8280,-464,9739,-8680,6869,1782])]

theorem node566B_26 : Proves book566 ![1,2,3,4,5,23,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_26) (by decide +kernel)

theorem node566B_27 : Proves book566 ![1,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] := by
  refine divide (g := {0,5}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_25
  · have he : Function.update (![1,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 5 23 = ![1,2,3,4,5,23,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_26

theorem node566B_28 : Proves book566 ![1,2,3,4,5,8,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {4,7}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 4 21 = ![1,2,3,4,21,8,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_22
  · have he : Function.update (![1,2,3,4,5,8,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 7 21 = ![1,2,3,4,5,8,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_27

theorem map566B_7 :
    MapOK source566 core566 aux566B domain566B 7 (select book566 ![1,2,3,4,5,8,9,10,11,12,13,15,16,18,19,20])
      ![0,0,1,2,3,4,0,0,5,6,7,8,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_7 : Scarce source566 core566 aux566B domain566B 7 :=
  use_cone map566B_7 payable566 node566B_28

def cut566B_30 : List (Row 7) := [(1,![-5,-1,0,-8,0,3,6]), (1,![7,-3,5,-5,-6,7,-5]), (1,![-3338,-4310,3608,-1447,1168,-3895,-3580]), (1,![-1712,3017,-6949,-4557,6013,3360,-8891]), (1,![-9268,-8502,-6217,8781,-7902,8573,-2845])]

theorem node566B_30 : Proves book566 ![1,2,3,4,21,7,9,10,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_30) (by decide +kernel)

def cut566B_31 : List (Row 7) := [(1,![4,1,-2,3,-4,-2,-5]), (1,![-7,0,-4,6,2,-12,3]), (1,![-2062,-4924,3626,-3215,176,-2992,-5160]), (1,![-2551,4715,-8064,-3790,8693,2312,-7831]), (1,![-9445,-7313,-4667,8675,-4937,9255,-3467])]

theorem node566B_31 : Proves book566 ![1,2,3,4,5,7,9,21,11,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_31) (by decide +kernel)

theorem node566B_32 : Proves book566 ![1,2,3,4,5,7,9,10,11,12,13,15,16,18,19,20] := by
  refine divide (g := {4,7}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,7,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 4 21 = ![1,2,3,4,21,7,9,10,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_30
  · have he : Function.update (![1,2,3,4,5,7,9,10,11,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 7 21 = ![1,2,3,4,5,7,9,21,11,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_31

theorem map566B_8 :
    MapOK source566 core566 aux566B domain566B 8 (select book566 ![1,2,3,4,5,7,9,10,11,12,13,15,16,18,19,20])
      ![0,0,1,2,3,4,0,5,0,6,7,8,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_8 : Scarce source566 core566 aux566B domain566B 8 :=
  use_cone map566B_8 payable566 node566B_32

def cut566B_34 : List (Row 7) := [(1,![2,1,2,2,0,0,-1]), (1,![1,2,-2,4,0,0,4]), (1,![-3750,-1905,5731,1047,3575,-9332,4010]), (1,![1104,-7655,6563,3272,-9334,3554,3754]), (1,![-9202,-6143,-4903,9389,242,-503,-8354])]

theorem node566B_34 : Proves book566 ![23,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_34) (by decide +kernel)

def cut566B_35 : List (Row 7) := [(1,![-1,0,-1,-1,0,0,1]), (1,![0,1,-1,2,0,0,2]), (1,![-5120,-1032,1314,1623,3826,-8763,44]), (1,![806,-6269,9129,809,-7268,-1355,6514]), (1,![-8550,-7719,-3858,9832,-5701,4619,-7585])]

theorem node566B_35 : Proves book566 ![1,2,3,4,5,7,23,9,21,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_35) (by decide +kernel)

theorem node566B_36 : Proves book566 ![1,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] := by
  refine divide (g := {0,6}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_34
  · have he : Function.update (![1,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 6 23 = ![1,2,3,4,5,7,23,9,21,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_35

def cut566B_37 : List (Row 7) := [(1,![1,1,1,2,0,0,-1]), (1,![1,3,-6,6,2,0,7]), (1,![-4227,-60,-1216,714,3659,-4500,-2066]), (1,![-3085,-4759,7649,3462,-3738,-4806,6991]), (1,![-8519,-8792,-6323,9352,-8521,7524,-6842])]

theorem node566B_37 : Proves book566 ![1,2,3,4,21,7,23,9,10,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_37) (by decide +kernel)

def cut566B_38 : List (Row 7) := [(1,![-1,5,3,3,-2,-1,-2]), (1,![-1,4,-6,7,4,-1,9]), (1,![-4246,-6132,7022,2823,248,-6661,4014]), (1,![-5785,2660,-2811,-1922,9166,-6086,-6451]), (1,![-6962,-7435,-6538,9397,-3984,4307,-6498])]

theorem node566B_38 : Proves book566 ![23,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] :=
  Thirteen.Loss.terminal (l := cut566B_38) (by decide +kernel)

theorem node566B_39 : Proves book566 ![1,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] := by
  refine divide (g := {6,0}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 6 23 = ![1,2,3,4,21,7,23,9,10,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_37
  · have he : Function.update (![1,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 0 23 = ![23,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_38

theorem node566B_40 : Proves book566 ![1,2,3,4,5,7,8,9,10,12,13,15,16,18,19,20] := by
  refine divide (g := {8,4}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,7,8,9,10,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 8 21 = ![1,2,3,4,5,7,8,9,21,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_36
  · have he : Function.update (![1,2,3,4,5,7,8,9,10,12,13,15,16,18,19,20] : Fin 16 → Fin 24) 4 21 = ![1,2,3,4,21,7,8,9,10,12,13,15,16,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566B_39

theorem map566B_11 :
    MapOK source566 core566 aux566B domain566B 11 (select book566 ![1,2,3,4,5,7,8,9,10,12,13,15,16,18,19,20])
      ![0,0,1,2,3,4,0,5,6,7,8,0,9,10] ![0,11,0,12,0,0,0,0,0,13,14,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch566B_11 : Scarce source566 core566 aux566B domain566B 11 :=
  use_cone map566B_11 payable566 node566B_40

theorem ready566B : Ready source566 domain566B := by
  refine solve body566 (by decide +kernel) (by decide +kernel) cover566B ?_
  intro j hj
  simp only [core566,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch566B_2
  · exact branch566B_4
  · exact branch566B_5
  · exact branch566B_7
  · exact branch566B_8
  · exact branch566B_11

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
