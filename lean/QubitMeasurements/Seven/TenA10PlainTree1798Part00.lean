import QubitMeasurements.Seven.TenA10PlainData1798

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def cut1798A_0 : List (Row 7) := [(1,![0,1,1,1,0,-1,-1]), (1,![-491,-3454,4169,1484,-73,-779,1366]), (1,![-1590,959,5659,-5861,-1100,5037,-6237]), (1,![-5309,167,490,-7948,7563,-8035,1470]), (1,![-8307,-9332,-7093,487,-6446,-3069,-7552])]

theorem node1798A_0 : Proves book1798 ![0,1,22,3,5,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_0) (by decide +kernel)

def cut1798A_1 : List (Row 7) := [(1,![0,-1,-1,0,2,2,0]), (1,![1,-2,-2,-4,-4,1,4]), (1,![-2,-7,1,6,1,-6,7]), (1,![-461,-4317,9463,-4178,2347,3945,-120]), (1,![-8197,-1100,-2229,-8668,4471,-8734,-2607]), (1,![-5706,-8951,-2332,2714,-8629,2848,-9651])]

theorem node1798A_1 : Proves book1798 ![28,1,13,3,5,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_1) (by decide +kernel)

def cut1798A_2 : List (Row 7) := [(1,![2,0,0,-1,0,0,-1]), (1,![0,3,1,1,2,0,-5]), (1,![-444,-4226,9485,-4114,2313,3998,-163]), (1,![-8187,-1093,-2112,-8728,4525,-8753,-2471]), (1,![-5722,-8995,-2350,2618,-8610,2715,-9687])]

theorem node1798A_2 : Proves book1798 ![31,1,13,3,28,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_2) (by decide +kernel)

def cut1798A_3 : List (Row 7) := [(1,![1,0,1,-2,-2,-1,1]), (1,![-1,-2,-2,1,7,-8,7]), (1,![-2818,-7418,5645,-851,677,1591,-269]), (1,![-3596,3945,1267,-9922,6318,-1339,-5175]), (1,![-8893,-5420,-8154,890,-7719,-9779,-8550])]

theorem node1798A_3 : Proves book1798 ![22,1,13,31,28,7,8,9,29,11] :=
  Thirteen.Loss.terminal (l := cut1798A_3) (by decide +kernel)

def cut1798A_4 : List (Row 7) := [(1,![0,-1,-1,-1,-1,0,1]), (1,![-328,-2766,459,2807,103,-2394,2861]), (1,![-129,-3247,9529,-1300,776,3872,-195]), (1,![-8040,-1729,1137,-9338,5696,-8853,-1226]), (1,![-5933,-8876,-2767,1789,-8179,932,-9499])]

theorem node1798A_4 : Proves book1798 ![22,1,44,31,29,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_4) (by decide +kernel)

def cut1798A_5 : List (Row 7) := [(1,![-3,-16,2,15,2,-13,15]), (1,![-189,-3792,9817,-2537,1986,4200,402]), (1,![-9060,-2737,-569,-8979,3696,-8404,-3290]), (1,![-4223,-8837,-1807,3591,-9075,3419,-9433])]

theorem node1798A_5 : Proves book1798 ![44,1,13,31,29,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_5) (by decide +kernel)

theorem node1798A_6 : Proves book1798 ![22,1,13,31,29,7,8,9,10,11] := by
  refine divide (g := {2,0}) (t := 44) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,13,31,29,7,8,9,10,11] : Fin 10 → Fin 50) 2 44 = ![22,1,44,31,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_4
  · have he : Function.update (![22,1,13,31,29,7,8,9,10,11] : Fin 10 → Fin 50) 0 44 = ![44,1,13,31,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_5

theorem node1798A_7 : Proves book1798 ![22,1,13,31,28,7,8,9,10,11] := by
  refine divide (g := {8,4}) (t := 29) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,13,31,28,7,8,9,10,11] : Fin 10 → Fin 50) 8 29 = ![22,1,13,31,28,7,8,9,29,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_3
  · have he : Function.update (![22,1,13,31,28,7,8,9,10,11] : Fin 10 → Fin 50) 4 29 = ![22,1,13,31,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_6

theorem node1798A_8 : Proves book1798 ![22,1,13,3,28,7,8,9,10,11] := by
  refine divide (g := {0,3}) (t := 31) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,13,3,28,7,8,9,10,11] : Fin 10 → Fin 50) 0 31 = ![31,1,13,3,28,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_2
  · have he : Function.update (![22,1,13,3,28,7,8,9,10,11] : Fin 10 → Fin 50) 3 31 = ![22,1,13,31,28,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_7

theorem node1798A_9 : Proves book1798 ![22,1,13,3,5,7,8,9,10,11] := by
  refine divide (g := {0,4}) (t := 28) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,13,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 0 28 = ![28,1,13,3,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_1
  · have he : Function.update (![22,1,13,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 4 28 = ![22,1,13,3,28,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_8

theorem node1798A_10 : Proves book1798 ![0,1,13,3,5,7,8,9,10,11] := by
  refine divide (g := {2,0}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,13,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 2 22 = ![0,1,22,3,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_0
  · have he : Function.update (![0,1,13,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 0 22 = ![22,1,13,3,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_9

def cut1798A_11 : List (Row 7) := [(1,![1,0,0,1,1,-1,-2]), (1,![573,634,4862,-1539,-106,3857,-1878]), (1,![1334,-5421,5669,6376,-1313,-1232,5575]), (1,![-6022,-7853,-1179,1217,-7168,32,-8069]), (1,![-7848,-2916,6542,-7447,6844,-9141,500])]

theorem node1798A_11 : Proves book1798 ![0,1,2,22,12,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_11) (by decide +kernel)

def cut1798A_12 : List (Row 7) := [(1,![6,-4,-1,-5,-2,-2,1]), (1,![-9,-3,-11,-10,-2,14,12]), (1,![8,19,9,-20,3,22,-23]), (1,![451,-4291,9588,242,2624,3948,4199]), (1,![-8780,-8454,2055,-2751,-3738,-1358,-8616]), (1,![-4762,3175,1949,-9609,8894,-9085,2843])]

theorem node1798A_12 : Proves book1798 ![43,1,2,13,12,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_12) (by decide +kernel)

def cut1798A_13 : List (Row 7) := [(1,![0,-1,-1,-1,0,1,1]), (1,![-287,-2001,-405,2399,-104,-2352,2338]), (1,![138,-3933,9587,113,874,3201,1456]), (1,![-8275,-8876,-941,-1543,-5362,-1943,-9385]), (1,![-5602,1309,2645,-9582,8392,-8967,2073])]

theorem node1798A_13 : Proves book1798 ![22,1,43,44,12,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_13) (by decide +kernel)

def cut1798A_14 : List (Row 7) := [(1,![-1,-2,-2,-2,0,2,2]), (1,![-9,-32,-6,40,-2,-40,37]), (1,![189,-4200,9817,-402,1986,3792,2537]), (1,![-9062,-8403,570,-3293,-3694,-2740,-8978]), (1,![-4220,3421,1807,-9431,9076,-8836,3594])]

theorem node1798A_14 : Proves book1798 ![44,1,43,13,12,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_14) (by decide +kernel)

theorem node1798A_15 : Proves book1798 ![22,1,43,13,12,7,8,9,10,11] := by
  refine divide (g := {3,0}) (t := 44) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,43,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 3 44 = ![22,1,43,44,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_13
  · have he : Function.update (![22,1,43,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 0 44 = ![44,1,43,13,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_14

theorem node1798A_16 : Proves book1798 ![22,1,2,13,12,7,8,9,10,11] := by
  refine divide (g := {0,2}) (t := 43) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,2,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 0 43 = ![43,1,2,13,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_12
  · have he : Function.update (![22,1,2,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 2 43 = ![22,1,43,13,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_15

theorem node1798A_17 : Proves book1798 ![0,1,2,13,12,7,8,9,10,11] := by
  refine divide (g := {3,0}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 3 22 = ![0,1,2,22,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_11
  · have he : Function.update (![0,1,2,13,12,7,8,9,10,11] : Fin 10 → Fin 50) 0 22 = ![22,1,2,13,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_16

def cut1798A_18 : List (Row 7) := [(1,![-1,0,0,-1,-1,1,2]), (1,![-151,1515,3755,-3642,-224,4213,-3743]), (1,![-364,-5706,7410,2735,-993,-344,2150]), (1,![-7056,-1930,2072,-8820,7002,-9059,-453]), (1,![-7072,-7835,-5162,1196,-7063,-177,-9007])]

theorem node1798A_18 : Proves book1798 ![0,1,12,22,5,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_18) (by decide +kernel)

def cut1798A_19 : List (Row 7) := [(1,![-1,2,3,2,0,-1,-2]), (1,![-2,-6,1,6,1,-5,5]), (1,![-421,-4447,9537,-3873,2277,3879,144]), (1,![-8353,-1482,-2056,-8685,4301,-8636,-3022]), (1,![-5479,-8831,-2185,3087,-8734,3215,-9529])]

theorem node1798A_19 : Proves book1798 ![28,1,12,13,5,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_19) (by decide +kernel)

def cut1798A_20 : List (Row 7) := [(1,![1,-1,-1,-1,0,0,0]), (1,![0,1,1,-2,-3,0,0]), (1,![-423,-71,-386,-138,-177,1293,-486]), (1,![-3103,-7981,6193,-662,618,654,645]), (1,![-3715,3976,1926,-9975,7894,-1655,-3311]), (1,![-8738,-4522,-7599,-107,-6101,-9753,-9399])]

theorem node1798A_20 : Proves book1798 ![22,1,12,13,28,7,8,9,29,11] :=
  Thirteen.Loss.terminal (l := cut1798A_20) (by decide +kernel)

def cut1798A_21 : List (Row 7) := [(1,![-1,-1,-1,-1,0,2,2]), (1,![-273,-1910,-312,2252,-84,-2188,2201]), (1,![111,-3895,9618,-71,916,3259,1345]), (1,![-8633,-8800,-876,-2155,-4841,-2492,-9286]), (1,![-5035,1924,2566,-9500,8700,-8851,2659])]

theorem node1798A_21 : Proves book1798 ![22,1,12,44,29,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_21) (by decide +kernel)

def cut1798A_22 : List (Row 7) := [(1,![2,1,1,-1,-3,-2,0]), (1,![1,-4,-3,-4,-1,3,4]), (1,![-2,-10,0,10,0,-10,10]), (1,![0,-4010,9892,-1431,1968,4009,1434]), (1,![-9998,-6197,0,-6847,-10,-6183,-6862]), (1,![11,-6744,-1455,7144,-9802,6757,-7129])]

theorem node1798A_22 : Proves book1798 ![44,1,12,13,29,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798A_22) (by decide +kernel)

theorem node1798A_23 : Proves book1798 ![22,1,12,13,29,7,8,9,10,11] := by
  refine divide (g := {3,0}) (t := 44) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,12,13,29,7,8,9,10,11] : Fin 10 → Fin 50) 3 44 = ![22,1,12,44,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_21
  · have he : Function.update (![22,1,12,13,29,7,8,9,10,11] : Fin 10 → Fin 50) 0 44 = ![44,1,12,13,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_22

theorem node1798A_24 : Proves book1798 ![22,1,12,13,28,7,8,9,10,11] := by
  refine divide (g := {8,4}) (t := 29) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,12,13,28,7,8,9,10,11] : Fin 10 → Fin 50) 8 29 = ![22,1,12,13,28,7,8,9,29,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_20
  · have he : Function.update (![22,1,12,13,28,7,8,9,10,11] : Fin 10 → Fin 50) 4 29 = ![22,1,12,13,29,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_23

theorem node1798A_25 : Proves book1798 ![22,1,12,13,5,7,8,9,10,11] := by
  refine divide (g := {0,4}) (t := 28) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![22,1,12,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 0 28 = ![28,1,12,13,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_19
  · have he : Function.update (![22,1,12,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 4 28 = ![22,1,12,13,28,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_24

theorem node1798A_26 : Proves book1798 ![0,1,12,13,5,7,8,9,10,11] := by
  refine divide (g := {3,0}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,12,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 3 22 = ![0,1,12,22,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_18
  · have he : Function.update (![0,1,12,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 0 22 = ![22,1,12,13,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_25

theorem node1798A_27 : Proves book1798 ![0,1,2,13,5,7,8,9,10,11] := by
  refine divide (g := {4,2}) (t := 12) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 4 12 = ![0,1,2,13,12,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_17
  · have he : Function.update (![0,1,2,13,5,7,8,9,10,11] : Fin 10 → Fin 50) 2 12 = ![0,1,12,13,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_26

theorem node1798A_28 : Proves book1798 ![0,1,2,3,5,7,8,9,10,11] := by
  refine divide (g := {2,3}) (t := 13) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 2 13 = ![0,1,13,3,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_10
  · have he : Function.update (![0,1,2,3,5,7,8,9,10,11] : Fin 10 → Fin 50) 3 13 = ![0,1,2,13,5,7,8,9,10,11] :=
      funext (by decide +kernel)
    rw [he]
    exact node1798A_27

theorem face1798A : Bounded source1798 (((Finset.univ : Finset (Fin 12)).erase 4).erase 6) :=
  from_selector (![0,1,2,3,0,4,0,5,6,7,8,9] : Fin 12 → Fin 10)
    (by decide +kernel) (by decide +kernel) payable1798 node1798A_28

def cut1798B_30 : List (Row 7) := [(1,![0,1,1,0,-1,-1,0]), (1,![-486,-317,-2769,687,-9,-2003,875]), (1,![5358,5424,895,-123,5586,-220,7421]), (1,![-1928,7163,-4916,-8000,3850,634,-6263]), (1,![-8204,-4374,8205,-5955,7344,-9772,2215])]

theorem node1798B_30 : Proves book1798 ![0,2,22,12,6,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798B_30) (by decide +kernel)

def cut1798B_31 : List (Row 7) := [(1,![0,0,-1,-3,-4,0,3]), (1,![-4,-2,2,-6,0,3,-6]), (1,![2642,-1833,5407,1718,-1574,5754,2154]), (1,![-6261,-6582,-591,9411,-8285,-2276,-3917]), (1,![-7333,-7299,8389,-2907,5370,-7853,8943])]

theorem node1798B_31 : Proves book1798 ![23,2,13,12,6,24,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798B_31) (by decide +kernel)

def cut1798B_32 : List (Row 7) := [(1,![7,-4,1,5,7,-3,-7]), (1,![5,5,-3,3,1,-16,11]), (1,![-2505,-8046,-225,6713,-8122,-3136,-468]), (1,![1842,5510,-9777,-349,-5044,-1432,-7781]), (1,![-9502,-2206,2079,-7401,2925,-9385,-6261])]

theorem node1798B_32 : Proves book1798 ![24,2,13,12,6,7,8,9,25,11] :=
  Thirteen.Loss.terminal (l := cut1798B_32) (by decide +kernel)

def cut1798B_33 : List (Row 7) := [(1,![-3,-1,-4,-1,2,2,3]), (1,![1,2,3,-3,3,6,-1]), (1,![-6255,-4176,-266,-1716,-4335,1498,-8273]), (1,![-2166,-9036,8490,3744,-157,2015,5597]), (1,![-7493,935,5273,-9110,9008,-9678,442])]

theorem node1798B_33 : Proves book1798 ![25,2,21,12,6,7,8,9,10,11] :=
  Thirteen.Loss.terminal (l := cut1798B_33) (by decide +kernel)

def cut1798B_34 : List (Row 7) := [(1,![-3,1,-1,-1,-1,2,2]), (1,![-7,-7,-7,8,-6,-11,4]), (1,![-4592,-1624,-1177,-1056,-3137,1281,-9699]), (1,![-3335,-9687,9728,24,-43,2989,2426]), (1,![-8231,1868,1983,-9942,9493,-9454,106])]

theorem node1798B_34 : Proves book1798 ![25,21,13,12,6,7,8,9,10,26] :=
  Thirteen.Loss.terminal (l := cut1798B_34) (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
