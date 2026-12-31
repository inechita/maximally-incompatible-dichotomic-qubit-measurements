import QubitMeasurements.Seven.TenA10FastCuts1798Part02

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def cut1798_162 : List (Row 7) := [(1,![-3643,-1612,-8106,2161,-2920,-4014,-1476]), (1,![-4047,-5646,3976,-1046,-3952,2675,-6667]), (1,![277,8060,-3481,-4744,509,3302,-7302]), (1,![-8380,-724,2515,-8467,8692,-8111,123])]

theorem safe1798_162 : Thirteen.Loss.Test (select book1798 ![7,8,9,10,22,24,29,34,36,45]) cut1798_162 := by
  decide +kernel

def cut1798_163 : List (Row 7) := [(1,![2821,3023,4646,-3322,2300,4625,-1374]), (1,![3056,-2120,4114,2305,2567,-1427,9443]), (1,![-3844,-9282,7333,803,-3280,2367,-2982]), (1,![-8240,-418,2770,-9109,8793,-8422,-75])]

theorem safe1798_163 : Thirteen.Loss.Test (select book1798 ![7,8,9,10,13,22,24,29,36,45]) cut1798_163 := by
  decide +kernel

def cut1798_172 : List (Row 7) := [(1,![1185,-3678,9358,-348,3966,4698,5453]), (1,![-9814,-6634,3519,-5921,-342,-2072,-6726]), (1,![-1496,6513,-43,-8048,9171,-8579,4998])]

theorem safe1798_172 : Thirteen.Loss.Test (select book1798 ![1,2,4,7,8,9,10,11,12,13]) cut1798_172 := by
  decide +kernel

def cut1798_187 : List (Row 7) := [(1,![-3901,-6245,3307,-4630,1130,1670,-2518]), (1,![6543,-204,8610,-3329,8373,-3547,9201]), (1,![-6475,7805,-3859,-8212,5346,-9197,-2994])]

theorem safe1798_187 : Thirteen.Loss.Test (select book1798 ![4,5,6,7,8,9,10,11,12,16]) cut1798_187 := by
  decide +kernel

theorem pair1798_0 : PairEq book1798 2 3 13 := by
  unfold PairEq
  decide +kernel

theorem pair1798_1 : PairEq book1798 0 13 22 := by
  unfold PairEq
  decide +kernel

theorem pair1798_2 : PairEq book1798 5 22 28 := by
  unfold PairEq
  decide +kernel

theorem pair1798_3 : PairEq book1798 3 22 31 := by
  unfold PairEq
  decide +kernel

theorem pair1798_4 : PairEq book1798 10 28 29 := by
  unfold PairEq
  decide +kernel

theorem pair1798_5 : PairEq book1798 13 22 44 := by
  unfold PairEq
  decide +kernel

theorem pair1798_6 : PairEq book1798 2 5 12 := by
  unfold PairEq
  decide +kernel

theorem pair1798_7 : PairEq book1798 2 22 43 := by
  unfold PairEq
  decide +kernel

theorem pair1798_8 : PairEq book1798 6 31 32 := by
  unfold PairEq
  decide +kernel

theorem pair1798_9 : PairEq book1798 5 32 38 := by
  unfold PairEq
  decide +kernel

theorem pair1798_10 : PairEq book1798 7 32 33 := by
  unfold PairEq
  decide +kernel

theorem pair1798_11 : PairEq book1798 10 38 39 := by
  unfold PairEq
  decide +kernel

theorem pair1798_12 : PairEq book1798 10 33 34 := by
  unfold PairEq
  decide +kernel

theorem pair1798_13 : PairEq book1798 11 34 35 := by
  unfold PairEq
  decide +kernel

theorem pair1798_14 : PairEq book1798 34 39 49 := by
  unfold PairEq
  decide +kernel

theorem pair1798_15 : PairEq book1798 10 39 40 := by
  unfold PairEq
  decide +kernel

theorem pair1798_16 : PairEq book1798 9 35 36 := by
  unfold PairEq
  decide +kernel

theorem pair1798_17 : PairEq book1798 13 34 45 := by
  unfold PairEq
  decide +kernel

theorem pair1798_18 : PairEq book1798 6 22 23 := by
  unfold PairEq
  decide +kernel

theorem pair1798_19 : PairEq book1798 7 23 24 := by
  unfold PairEq
  decide +kernel

theorem pair1798_20 : PairEq book1798 10 24 25 := by
  unfold PairEq
  decide +kernel

theorem pair1798_21 : PairEq book1798 11 25 26 := by
  unfold PairEq
  decide +kernel

theorem pair1798_22 : PairEq book1798 9 26 27 := by
  unfold PairEq
  decide +kernel

theorem pair1798_23 : PairEq book1798 29 34 47 := by
  unfold PairEq
  decide +kernel

theorem pair1798_24 : PairEq book1798 6 47 48 := by
  unfold PairEq
  decide +kernel

theorem pair1798_25 : PairEq book1798 6 29 30 := by
  unfold PairEq
  decide +kernel

theorem pair1798_26 : PairEq book1798 6 13 14 := by
  unfold PairEq
  decide +kernel

theorem pair1798_27 : PairEq book1798 7 14 15 := by
  unfold PairEq
  decide +kernel

theorem pair1798_28 : PairEq book1798 5 34 41 := by
  unfold PairEq
  decide +kernel

theorem pair1798_29 : PairEq book1798 6 34 37 := by
  unfold PairEq
  decide +kernel

theorem pair1798_30 : PairEq book1798 9 41 42 := by
  unfold PairEq
  decide +kernel

theorem pair1798_31 : PairEq book1798 5 13 16 := by
  unfold PairEq
  decide +kernel

theorem pair1798_32 : PairEq book1798 10 16 17 := by
  unfold PairEq
  decide +kernel

theorem pair1798_33 : PairEq book1798 3 13 18 := by
  unfold PairEq
  decide +kernel

theorem pair1798_34 : PairEq book1798 18 37 46 := by
  unfold PairEq
  decide +kernel

theorem pair1798_35 : PairEq book1798 6 18 19 := by
  unfold PairEq
  decide +kernel

theorem pair1798_36 : PairEq book1798 10 19 20 := by
  unfold PairEq
  decide +kernel

theorem pair1798_37 : PairEq book1798 2 13 21 := by
  unfold PairEq
  decide +kernel

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
