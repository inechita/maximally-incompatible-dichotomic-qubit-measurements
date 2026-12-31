import QubitMeasurements.Seven.TenA10Data4164

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux4164B : Finset (Fin 13) := {3,5,6,12}
def domain4164B : Finset (Fin 13) := (Finset.univ |>.erase 9)

theorem grants4164B :
    ∀ j ∈ domain4164B, Grant (paidRow4164 j) source4164 (band core4164 aux4164B j) :=
  by decide +kernel

theorem cover4164B : Paid source4164 core4164 aux4164B domain4164B :=
  fun j hj => ⟨_,grants4164B j hj⟩

def cut4164B_0 : List (Row 7) := [(1,![-5,0,1,-8,3,4,8]), (1,![-11,-8,4,10,-5,5,0]), (1,![95,-4,662,279,-276,-1151,907]), (1,![-8852,4559,-7636,4169,9006,-6215,86]), (1,![-4647,-8898,6419,-9083,4333,-7746,-9956])]

theorem node4164B_0 : Proves book4164 ![0,2,3,4,20,6,7,19,10,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_0) (by decide +kernel)

def cut4164B_1 : List (Row 7) := [(1,![-1,1,0,-1,-1,0,0]), (1,![-1,-1,0,2,-1,1,0]), (1,![-5913,1152,2179,2676,5110,-8990,3606]), (1,![2180,-7303,9675,-3488,-6713,-4333,1365]), (1,![-7761,-6731,-1271,-8980,5365,612,-9225])]

theorem node4164B_1 : Proves book4164 ![0,2,3,4,20,6,7,8,10,11,12,13,14,15,19] :=
  Thirteen.Loss.terminal (l := cut4164B_1) (by decide +kernel)

theorem node4164B_2 : Proves book4164 ![0,2,3,4,20,6,7,8,10,11,12,13,14,15,17] := by
  refine divide (g := {7,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,20,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 7 19 = ![0,2,3,4,20,6,7,19,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_0
  · have he : Function.update (![0,2,3,4,20,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 19 = ![0,2,3,4,20,6,7,8,10,11,12,13,14,15,19] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_1

def cut4164B_3 : List (Row 7) := [(1,![2,1,0,-3,0,-1,1]), (1,![2047,-373,-2862,-2609,-907,9211,-4406]), (1,![-6868,5002,-8060,-24,9393,-142,-593]), (1,![-6972,-8649,5177,-9651,3302,-3885,-8955])]

theorem node4164B_3 : Proves book4164 ![0,2,3,4,5,6,7,18,10,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_3) (by decide +kernel)

def cut4164B_4 : List (Row 7) := [(1,![-2,2,0,-4,-1,1,4]), (1,![5,2,2,-3,5,-1,-1]), (1,![-5916,1153,2177,2676,5111,-8989,3605]), (1,![2179,-7300,9675,-3484,-6714,-4335,1367]), (1,![-7759,-6733,-1269,-8981,5362,611,-9225])]

theorem node4164B_4 : Proves book4164 ![0,2,3,4,18,6,7,8,10,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_4) (by decide +kernel)

theorem node4164B_5 : Proves book4164 ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,20] := by
  refine divide (g := {7,4}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,10,11,12,13,14,15,20] : Fin 15 → Fin 21) 7 18 = ![0,2,3,4,5,6,7,18,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_3
  · have he : Function.update (![0,2,3,4,5,6,7,8,10,11,12,13,14,15,20] : Fin 15 → Fin 21) 4 18 = ![0,2,3,4,18,6,7,8,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_4

theorem node4164B_6 : Proves book4164 ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,17] := by
  refine divide (g := {4,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 4 20 = ![0,2,3,4,20,6,7,8,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_2
  · have he : Function.update (![0,2,3,4,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 20 = ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_5

theorem map4164B_1 :
    MapOK source4164 core4164 aux4164B domain4164B 1 (select book4164 ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,17])
      ![0,0,1,2,3,4,5,6,7,0,8,9,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_1 : Scarce source4164 core4164 aux4164B domain4164B 1 :=
  use_cone map4164B_1 payable4164 node4164B_6

def cut4164B_8 : List (Row 7) := [(1,![-5,-3,10,1,11,10,8]), (1,![11,10,-2,-13,11,-2,2]), (1,![10,3,43,13,-15,-73,59]), (1,![-9019,4085,-7518,4618,8820,-6457,195]), (1,![-4315,-9125,6591,-8868,4708,-7633,-9996])]

theorem node4164B_8 : Proves book4164 ![0,1,3,4,20,6,7,19,10,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_8) (by decide +kernel)

def cut4164B_9 : List (Row 7) := [(1,![2,0,-1,0,2,0,0]), (1,![-4,2,-2,-7,0,2,5]), (1,![4458,-2488,-1381,-3294,-4184,7826,-4581]), (1,![-7456,2678,-9655,5435,4232,5333,-4461]), (1,![-4949,-9306,2200,-7718,8034,-3204,-7686])]

theorem node4164B_9 : Proves book4164 ![0,1,3,4,20,6,7,8,10,11,12,13,14,15,19] :=
  Thirteen.Loss.terminal (l := cut4164B_9) (by decide +kernel)

theorem node4164B_10 : Proves book4164 ![0,1,3,4,20,6,7,8,10,11,12,13,14,15,17] := by
  refine divide (g := {7,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,20,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 7 19 = ![0,1,3,4,20,6,7,19,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_8
  · have he : Function.update (![0,1,3,4,20,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 19 = ![0,1,3,4,20,6,7,8,10,11,12,13,14,15,19] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_9

def cut4164B_11 : List (Row 7) := [(1,![2,-2,1,3,2,1,1]), (1,![3,4,-1,-4,6,2,2]), (1,![1528,-1721,-1775,-1450,-1629,8473,-4960]), (1,![-9348,616,-7670,4665,7334,955,-2490]), (1,![-3201,-9829,6163,-8723,6596,-5222,-8316])]

theorem node4164B_11 : Proves book4164 ![0,1,3,4,5,6,7,18,10,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_11) (by decide +kernel)

def cut4164B_12 : List (Row 7) := [(1,![1,1,-1,-1,1,0,0]), (1,![-5,5,4,-4,-2,2,-1]), (1,![4458,-2488,-1381,-3294,-4184,7827,-4581]), (1,![-7456,2678,-9655,5435,4232,5333,-4461]), (1,![-4949,-9306,2199,-7718,8034,-3203,-7686])]

theorem node4164B_12 : Proves book4164 ![0,1,3,4,18,6,7,8,10,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_12) (by decide +kernel)

theorem node4164B_13 : Proves book4164 ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,20] := by
  refine divide (g := {7,4}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,20] : Fin 15 → Fin 21) 7 18 = ![0,1,3,4,5,6,7,18,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_11
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,20] : Fin 15 → Fin 21) 4 18 = ![0,1,3,4,18,6,7,8,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_12

theorem node4164B_14 : Proves book4164 ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,17] := by
  refine divide (g := {4,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 4 20 = ![0,1,3,4,20,6,7,8,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_10
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 20 = ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_13

theorem map4164B_2 :
    MapOK source4164 core4164 aux4164B domain4164B 2 (select book4164 ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,17])
      ![0,1,0,2,3,4,5,6,7,0,8,9,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_2 : Scarce source4164 core4164 aux4164B domain4164B 2 :=
  use_cone map4164B_2 payable4164 node4164B_14

def cut4164B_16 : List (Row 7) := [(1,![3,0,-1,3,0,-3,-3]), (1,![5,6,1,-4,3,-2,3]), (1,![-3102,-2871,4716,1746,-31,-9595,4891]), (1,![6079,696,1330,4803,-9546,2787,6674]), (1,![-7307,9552,-8715,8593,2970,-365,5612])]

theorem node4164B_16 : Proves book4164 ![0,1,2,3,5,6,7,18,10,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_16) (by decide +kernel)

def cut4164B_17 : List (Row 7) := [(1,![3,-2,2,5,7,4,2]), (1,![6,12,4,-6,3,-1,3]), (1,![4518,3057,-3174,3753,-7435,7482,734]), (1,![954,-189,-4364,-6344,4796,6575,-9971]), (1,![-8868,9517,-8417,6755,4657,-867,26])]

theorem node4164B_17 : Proves book4164 ![0,1,2,3,18,6,7,8,10,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_17) (by decide +kernel)

theorem node4164B_18 : Proves book4164 ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17] := by
  refine divide (g := {7,4}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 7 18 = ![0,1,2,3,5,6,7,18,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_16
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17] : Fin 15 → Fin 21) 4 18 = ![0,1,2,3,18,6,7,8,10,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_17

theorem map4164B_4 :
    MapOK source4164 core4164 aux4164B domain4164B 4 (select book4164 ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17])
      ![0,1,2,3,0,4,5,6,7,0,8,9,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_4 : Scarce source4164 core4164 aux4164B domain4164B 4 :=
  use_cone map4164B_4 payable4164 node4164B_18

def cut4164B_20 : List (Row 7) := [(1,![-13,-1,5,-5,-2,6,8]), (1,![-7,-10,-2,13,-10,-1,-4]), (1,![-5,-1,-17,-8,6,35,-25]), (1,![8788,-4817,8208,-4817,-8788,5663,80]), (1,![-4768,-8761,5708,-8761,4768,-8240,-9998])]

theorem node4164B_20 : Proves book4164 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_20) (by decide +kernel)

theorem map4164B_8 :
    MapOK source4164 core4164 aux4164B domain4164B 8 (select book4164 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,17])
      ![0,1,2,3,4,5,6,7,0,0,8,9,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_8 : Scarce source4164 core4164 aux4164B domain4164B 8 :=
  use_cone map4164B_8 payable4164 node4164B_20

def cut4164B_22 : List (Row 7) := [(1,![-4,0,-1,-4,-2,1,3]), (1,![-5,-5,0,8,-7,-1,-1]), (1,![703,307,2180,346,-423,-3661,3231]), (1,![-9906,247,-4358,2647,9937,-8119,-3109]), (1,![-1153,-9990,8730,-9635,-1015,-4544,-8936])]

theorem node4164B_22 : Proves book4164 ![0,1,2,3,4,20,6,7,19,11,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_22) (by decide +kernel)

def cut4164B_23 : List (Row 7) := [(1,![2,-1,1,1,1,0,-1]), (1,![0,-3,1,9,-6,-2,-1]), (1,![-1804,1230,4212,2119,4267,-9083,6532]), (1,![-8286,-7934,582,-2787,2985,-3578,-7191]), (1,![-5297,5958,-9049,9365,8535,2157,-2363])]

theorem node4164B_23 : Proves book4164 ![0,1,2,3,4,20,6,7,8,11,12,13,14,15,19] :=
  Thirteen.Loss.terminal (l := cut4164B_23) (by decide +kernel)

theorem node4164B_24 : Proves book4164 ![0,1,2,3,4,20,6,7,8,11,12,13,14,15,17] := by
  refine divide (g := {8,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,20,6,7,8,11,12,13,14,15,17] : Fin 15 → Fin 21) 8 19 = ![0,1,2,3,4,20,6,7,19,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_22
  · have he : Function.update (![0,1,2,3,4,20,6,7,8,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 19 = ![0,1,2,3,4,20,6,7,8,11,12,13,14,15,19] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_23

def cut4164B_25 : List (Row 7) := [(1,![2,0,1,1,1,0,-1]), (1,![-1,-1,1,3,-2,0,1]), (1,![-318,-2001,-2396,116,-2429,7815,-6635]), (1,![-9594,-5039,374,994,7128,-5227,-6904]), (1,![-2795,8400,-9700,9948,6576,3400,2874])]

theorem node4164B_25 : Proves book4164 ![0,1,2,3,4,5,6,7,18,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_25) (by decide +kernel)

def cut4164B_26 : List (Row 7) := [(1,![-6,4,0,-2,-4,1,1]), (1,![2,5,-3,-11,7,0,0]), (1,![-1804,1230,4212,2119,4268,-9083,6532]), (1,![-8285,-7934,582,-2788,2985,-3578,-7191]), (1,![-5297,5959,-9049,9365,8534,2157,-2363])]

theorem node4164B_26 : Proves book4164 ![0,1,2,3,4,18,6,7,8,11,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_26) (by decide +kernel)

theorem node4164B_27 : Proves book4164 ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,20] := by
  refine divide (g := {8,5}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,12,13,14,15,20] : Fin 15 → Fin 21) 8 18 = ![0,1,2,3,4,5,6,7,18,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_25
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,12,13,14,15,20] : Fin 15 → Fin 21) 5 18 = ![0,1,2,3,4,18,6,7,8,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_26

theorem node4164B_28 : Proves book4164 ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,17] := by
  refine divide (g := {5,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,12,13,14,15,17] : Fin 15 → Fin 21) 5 20 = ![0,1,2,3,4,20,6,7,8,11,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_24
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,12,13,14,15,17] : Fin 15 → Fin 21) 14 20 = ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_27

theorem map4164B_10 :
    MapOK source4164 core4164 aux4164B domain4164B 10 (select book4164 ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,17])
      ![0,1,2,3,4,5,6,7,8,0,0,9,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_10 : Scarce source4164 core4164 aux4164B domain4164B 10 :=
  use_cone map4164B_10 payable4164 node4164B_28

def cut4164B_30 : List (Row 7) := [(1,![11,-1,-1,10,2,-5,-9]), (1,![-19,-17,2,20,-17,4,-4]), (1,![-5,-2,-34,-14,15,67,-51]), (1,![8787,-4818,8209,-4818,-8787,5661,80]), (1,![-4769,-8761,5707,-8761,4769,-8240,-9998])]

theorem node4164B_30 : Proves book4164 ![0,1,2,3,4,20,6,7,19,10,12,13,14,15,17] :=
  Thirteen.Loss.terminal (l := cut4164B_30) (by decide +kernel)

def cut4164B_31 : List (Row 7) := [(1,![-2,1,0,-2,-2,0,0]), (1,![5,6,-1,-6,7,-3,0]), (1,![3132,830,371,-1179,-1259,5763,254]), (1,![-432,-9950,5715,-9921,439,-326,-7001]), (1,![-9485,517,-8195,379,9909,8164,-7133])]

theorem node4164B_31 : Proves book4164 ![0,1,2,3,4,20,6,7,8,10,12,13,14,15,19] :=
  Thirteen.Loss.terminal (l := cut4164B_31) (by decide +kernel)

theorem node4164B_32 : Proves book4164 ![0,1,2,3,4,20,6,7,8,10,12,13,14,15,17] := by
  refine divide (g := {8,14}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,20,6,7,8,10,12,13,14,15,17] : Fin 15 → Fin 21) 8 19 = ![0,1,2,3,4,20,6,7,19,10,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_30
  · have he : Function.update (![0,1,2,3,4,20,6,7,8,10,12,13,14,15,17] : Fin 15 → Fin 21) 14 19 = ![0,1,2,3,4,20,6,7,8,10,12,13,14,15,19] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_31

def cut4164B_33 : List (Row 7) := [(1,![-2,1,0,-2,-2,0,1]), (1,![4,3,-1,-6,5,0,2]), (1,![-3033,73,760,700,2712,-4870,1131]), (1,![-2362,-9709,5200,-9689,2377,137,-8323]), (1,![-9229,2384,-8506,2366,9325,8731,-5424])]

theorem node4164B_33 : Proves book4164 ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,20] :=
  Thirteen.Loss.terminal (l := cut4164B_33) (by decide +kernel)

theorem node4164B_34 : Proves book4164 ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,17] := by
  refine divide (g := {5,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,12,13,14,15,17] : Fin 15 → Fin 21) 5 20 = ![0,1,2,3,4,20,6,7,8,10,12,13,14,15,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_32
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,12,13,14,15,17] : Fin 15 → Fin 21) 14 20 = ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164B_33

theorem map4164B_11 :
    MapOK source4164 core4164 aux4164B domain4164B 11 (select book4164 ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,17])
      ![0,1,2,3,4,5,6,7,8,0,9,0,10] ![0,0,0,11,0,12,13,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164B_11 : Scarce source4164 core4164 aux4164B domain4164B 11 :=
  use_cone map4164B_11 payable4164 node4164B_34

theorem ready4164B : Ready source4164 domain4164B := by
  refine solve body4164 (by decide +kernel) (by decide +kernel) cover4164B ?_
  intro j hj
  simp only [core4164,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch4164B_1
  · exact branch4164B_2
  · exact branch4164B_4
  · exact branch4164B_8
  · exact branch4164B_10
  · exact branch4164B_11

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
