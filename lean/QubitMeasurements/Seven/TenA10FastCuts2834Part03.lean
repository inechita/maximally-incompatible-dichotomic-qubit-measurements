import QubitMeasurements.Seven.TenA10FastCuts2834Part02

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def cut2834_111 : List (Row 7) := [(1,![9043,5504,977,124,3827,958,3430]), (1,![-4259,1719,2318,-9973,8770,860,-1856]), (1,![-248,8169,-9677,-717,-2901,9916,-9207])]

theorem safe2834_111 : Thirteen.Loss.Test (select book2834 ![0,2,6,7,10,11,12,29,31,35,46]) cut2834_111 := by
  decide +kernel

def cut2834_114 : List (Row 7) := [(1,![-9712,-6724,527,-2280,-4047,-1165,-4465]), (1,![2161,-2496,-2676,9726,-8484,-1518,1862]), (1,![-985,6965,-9619,-404,-3406,9813,-8749])]

theorem safe2834_114 : Thirteen.Loss.Test (select book2834 ![0,2,5,6,10,11,12,24,31,35,46]) cut2834_114 := by
  decide +kernel

def cut2834_137 : List (Row 7) := [(1,![-6122,-1135,2844,-9632,5441,502,-3385]), (1,![-7801,-7752,-306,2518,-7794,-1747,-3501]), (1,![-1278,6211,-9580,-919,-3100,9831,-8732])]

theorem safe2834_137 : Thirteen.Loss.Test (select book2834 ![0,2,5,6,10,11,12,31,40,41,42]) cut2834_137 := by
  decide +kernel

def cut2834_145 : List (Row 7) := [(1,![-6109,35,-7811,-5946,279,7959,-9985]), (1,![-7909,-9828,6238,-8007,9858,-6050,146])]

theorem safe2834_145 : Thirteen.Loss.Test (select book2834 ![0,1,2,5,6,7,10,11,14,41,42]) cut2834_145 := by
  decide +kernel

def cut2834_154 : List (Row 7) := [(1,![-2411,-352,275,-1680,7555,-8921,6455]), (1,![-8185,-9276,2576,-1704,-3123,-3067,-4701]), (1,![-5213,3716,-9658,-9708,5758,3314,-6017])]

theorem safe2834_154 : Thirteen.Loss.Test (select book2834 ![0,1,2,3,5,6,7,8,10,11,19]) cut2834_154 := by
  decide +kernel

def cut2834_163 : List (Row 7) := [(1,![3113,-6577,6361,7434,-6262,-322,3387]), (1,![-8936,-6478,-1028,-1940,-5295,-1108,-8073]), (1,![-3227,-3838,7645,-6398,5720,-9931,4829])]

theorem safe2834_163 : Thirteen.Loss.Test (select book2834 ![0,2,5,6,8,11,12,17,31,32,40]) cut2834_163 := by
  decide +kernel

def cut2834_177 : List (Row 7) := [(1,![3967,673,-202,1594,-7738,8841,-6092]), (1,![-4847,2501,-838,-9842,5103,3988,-6121]), (1,![-7793,-9657,9961,742,-3748,-2426,-5038])]

theorem safe2834_177 : Thirteen.Loss.Test (select book2834 ![0,1,5,6,7,8,10,11,12,26,30]) cut2834_177 := by
  decide +kernel

theorem pair2834_0 : PairEq book2834 3 9 12 := by
  unfold PairEq
  decide +kernel

theorem pair2834_1 : PairEq book2834 4 12 15 := by
  unfold PairEq
  decide +kernel

theorem pair2834_2 : PairEq book2834 7 12 14 := by
  unfold PairEq
  decide +kernel

theorem pair2834_3 : PairEq book2834 0 14 24 := by
  unfold PairEq
  decide +kernel

theorem pair2834_4 : PairEq book2834 2 24 28 := by
  unfold PairEq
  decide +kernel

theorem pair2834_5 : PairEq book2834 3 12 17 := by
  unfold PairEq
  decide +kernel

theorem pair2834_6 : PairEq book2834 4 17 20 := by
  unfold PairEq
  decide +kernel

theorem pair2834_7 : PairEq book2834 7 20 21 := by
  unfold PairEq
  decide +kernel

theorem pair2834_8 : PairEq book2834 0 21 27 := by
  unfold PairEq
  decide +kernel

theorem pair2834_9 : PairEq book2834 2 27 33 := by
  unfold PairEq
  decide +kernel

theorem pair2834_10 : PairEq book2834 1 33 42 := by
  unfold PairEq
  decide +kernel

theorem pair2834_11 : PairEq book2834 5 33 35 := by
  unfold PairEq
  decide +kernel

theorem pair2834_12 : PairEq book2834 10 35 36 := by
  unfold PairEq
  decide +kernel

theorem pair2834_13 : PairEq book2834 12 33 38 := by
  unfold PairEq
  decide +kernel

theorem pair2834_14 : PairEq book2834 12 17 22 := by
  unfold PairEq
  decide +kernel

theorem pair2834_15 : PairEq book2834 7 17 19 := by
  unfold PairEq
  decide +kernel

theorem pair2834_16 : PairEq book2834 0 19 25 := by
  unfold PairEq
  decide +kernel

theorem pair2834_17 : PairEq book2834 10 42 43 := by
  unfold PairEq
  decide +kernel

theorem pair2834_18 : PairEq book2834 2 25 29 := by
  unfold PairEq
  decide +kernel

theorem pair2834_19 : PairEq book2834 5 29 31 := by
  unfold PairEq
  decide +kernel

theorem pair2834_20 : PairEq book2834 10 31 32 := by
  unfold PairEq
  decide +kernel

theorem pair2834_21 : PairEq book2834 1 29 40 := by
  unfold PairEq
  decide +kernel

theorem pair2834_22 : PairEq book2834 7 33 34 := by
  unfold PairEq
  decide +kernel

theorem pair2834_23 : PairEq book2834 33 42 48 := by
  unfold PairEq
  decide +kernel

theorem pair2834_24 : PairEq book2834 7 42 44 := by
  unfold PairEq
  decide +kernel

theorem pair2834_25 : PairEq book2834 35 44 51 := by
  unfold PairEq
  decide +kernel

theorem pair2834_26 : PairEq book2834 10 44 45 := by
  unfold PairEq
  decide +kernel

theorem pair2834_27 : PairEq book2834 5 42 46 := by
  unfold PairEq
  decide +kernel

theorem pair2834_28 : PairEq book2834 35 42 50 := by
  unfold PairEq
  decide +kernel

theorem pair2834_29 : PairEq book2834 7 25 26 := by
  unfold PairEq
  decide +kernel

theorem pair2834_30 : PairEq book2834 2 26 30 := by
  unfold PairEq
  decide +kernel

theorem pair2834_31 : PairEq book2834 1 30 41 := by
  unfold PairEq
  decide +kernel

theorem pair2834_32 : PairEq book2834 12 30 37 := by
  unfold PairEq
  decide +kernel

theorem pair2834_33 : PairEq book2834 7 15 16 := by
  unfold PairEq
  decide +kernel

theorem pair2834_34 : PairEq book2834 2 16 23 := by
  unfold PairEq
  decide +kernel

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
