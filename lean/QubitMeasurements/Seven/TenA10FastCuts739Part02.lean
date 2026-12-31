import QubitMeasurements.Seven.TenA10FastCuts739Part01

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def cut739_55 : List (Row 7) := [(1,![-1235,2179,-5882,3203,1012,-3618,1762]), (1,![-1436,-4840,-4648,2274,-5012,3633,-4331]), (1,![-7062,-7946,4630,2187,2010,-8344,-1927]), (1,![-6820,2942,-4724,-8930,8353,2012,-8624])]

theorem safe739_55 : Thirteen.Loss.Test (select book739 ![0,1,2,3,6,7,9,10,11,15,28]) cut739_55 := by
  decide +kernel

def cut739_65 : List (Row 7) := [(1,![2103,1433,8263,-3943,3675,-1698,2990]), (1,![-1013,5885,-4100,2634,4083,-6568,3948]), (1,![-4739,-7930,3052,3505,-344,-7343,-427]), (1,![-8489,628,-2358,-8074,8346,80,-8674])]

theorem safe739_65 : Thirteen.Loss.Test (select book739 ![1,2,6,9,10,11,15,29,30,32,34]) cut739_65 := by
  decide +kernel

def cut739_78 : List (Row 7) := [(1,![-292,-1640,7064,-1307,3014,-5464,2830]), (1,![4782,7912,1589,-4649,3343,3810,2761]), (1,![-1732,5830,-6550,4364,3242,-7439,3752]), (1,![-8603,828,-2152,-7589,8318,-509,-8381])]

theorem safe739_78 : Thirteen.Loss.Test (select book739 ![1,2,6,7,9,10,11,12,16,30,36]) cut739_78 := by
  decide +kernel

def cut739_83 : List (Row 7) := [(1,![-300,3299,-3988,3733,2785,-6607,4794]), (1,![-8146,-8069,3149,1944,1327,-7363,-4770]), (1,![-5788,4896,-8610,-9069,9510,1446,-7364])]

theorem safe739_83 : Thirteen.Loss.Test (select book739 ![0,1,2,3,4,6,7,9,10,11,15]) cut739_83 := by
  decide +kernel

theorem pair739_0 : PairEq book739 5 7 12 := by
  unfold PairEq
  decide +kernel

theorem pair739_1 : PairEq book739 8 12 13 := by
  unfold PairEq
  decide +kernel

theorem pair739_2 : PairEq book739 7 13 16 := by
  unfold PairEq
  decide +kernel

theorem pair739_3 : PairEq book739 3 16 27 := by
  unfold PairEq
  decide +kernel

theorem pair739_4 : PairEq book739 9 27 28 := by
  unfold PairEq
  decide +kernel

theorem pair739_5 : PairEq book739 11 28 29 := by
  unfold PairEq
  decide +kernel

theorem pair739_6 : PairEq book739 0 29 34 := by
  unfold PairEq
  decide +kernel

theorem pair739_7 : PairEq book739 1 34 36 := by
  unfold PairEq
  decide +kernel

theorem pair739_8 : PairEq book739 12 29 30 := by
  unfold PairEq
  decide +kernel

theorem pair739_9 : PairEq book739 10 13 14 := by
  unfold PairEq
  decide +kernel

theorem pair739_10 : PairEq book739 12 13 19 := by
  unfold PairEq
  decide +kernel

theorem pair739_11 : PairEq book739 3 13 22 := by
  unfold PairEq
  decide +kernel

theorem pair739_12 : PairEq book739 9 22 23 := by
  unfold PairEq
  decide +kernel

theorem pair739_13 : PairEq book739 11 23 24 := by
  unfold PairEq
  decide +kernel

theorem pair739_14 : PairEq book739 0 24 33 := by
  unfold PairEq
  decide +kernel

theorem pair739_15 : PairEq book739 1 33 35 := by
  unfold PairEq
  decide +kernel

theorem pair739_16 : PairEq book739 3 12 20 := by
  unfold PairEq
  decide +kernel

theorem pair739_17 : PairEq book739 9 20 21 := by
  unfold PairEq
  decide +kernel

theorem pair739_18 : PairEq book739 7 12 15 := by
  unfold PairEq
  decide +kernel

theorem pair739_19 : PairEq book739 3 29 31 := by
  unfold PairEq
  decide +kernel

theorem pair739_20 : PairEq book739 15 31 32 := by
  unfold PairEq
  decide +kernel

theorem pair739_21 : PairEq book739 3 15 25 := by
  unfold PairEq
  decide +kernel

theorem pair739_22 : PairEq book739 11 25 26 := by
  unfold PairEq
  decide +kernel

theorem pair739_23 : PairEq book739 5 13 18 := by
  unfold PairEq
  decide +kernel

theorem pair739_24 : PairEq book739 5 12 17 := by
  unfold PairEq
  decide +kernel

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
