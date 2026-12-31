import QubitMeasurements.Seven.ThirteenNext1136
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1156) K4668051502772781087
def recipe1156 : Recipe 10 where
  seeds := ![seed009, seed045, seed148, seed154, seed155, seed156, seed157, seed227, seed228, seed272]
  tree := fork 1 [(53, fork 2 [(56, fork 7 [(33, fork 8 [(29, fork 9 [(63, fork 0 [(23, fork 3 [(54, fork 5 [(46, fork 6 [(30, leaf)])])]), (46, fork 3 [(38, fork 4 [(23, fork 6 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1156 : recipe1156.Good 0 2264259 := by decide +kernel

-- (13,1157) K4668543964797014099
def recipe1157 : Recipe 10 where
  seeds := ![seed009, seed022, seed068, seed076, seed150, seed156, seed157, seed199, seed228, seed246]
  tree := fork 0 [(47, fork 1 [(54, fork 3 [(49, fork 4 [(56, fork 5 [(38, fork 2 [(13, fork 6 [(28, fork 7 [(50, fork 9 [(25, leaf)])])]), (50, fork 6 [(30, fork 8 [(13, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1157 : recipe1157.Good 0 578631 := by decide +kernel

-- (13,1158) K4668829858221003011
def recipe1158 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed064, seed066, seed153, seed157]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(60, fork 5 [(34, fork 6 [(33, fork 7 [(63, fork 8 [(24, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1158 : recipe1158.Good 1 2966673 := by decide +kernel

-- (13,1159) K4674736550655034391
def recipe1159 : Recipe 13 where
  seeds := ![seed009, seed022, seed068, seed076, seed154, seed155, seed156, seed157, seed199, seed226, seed228, seed246, seed260]
  tree := fork 0 [(41, fork 3 [(55, fork 4 [(54, fork 2 [(13, fork 11 [(9, fork 6 [(12, fork 8 [(30, fork 9 [(28, fork 12 [(44, leaf)])])]), (44, fork 7 [(12, fork 8 [(45, fork 9 [(47, leaf)])])])])]), (45, fork 6 [(44, fork 7 [(30, fork 9 [(47, fork 10 [(13, fork 11 [(27, leaf)])])])])])])])]), (44, fork 4 [(38, fork 1 [(9, fork 2 [(13, fork 3 [(55, fork 5 [(41, fork 7 [(12, fork 8 [(27, fork 9 [(25, leaf)])])])])])]), (41, fork 3 [(55, fork 9 [(47, fork 2 [(13, fork 7 [(12, fork 8 [(45, fork 11 [(9, leaf)])])]), (45, fork 7 [(30, fork 10 [(13, fork 11 [(27, leaf)])])])])])]), (55, fork 5 [(41, fork 9 [(49, fork 2 [(13, fork 7 [(12, fork 8 [(61, fork 11 [(9, leaf)])])]), (61, fork 7 [(14, fork 10 [(13, fork 11 [(27, leaf)])])])])])])])]), (45, fork 1 [(41, fork 3 [(61, fork 4 [(50, fork 6 [(44, fork 7 [(30, fork 9 [(47, fork 10 [(13, fork 11 [(27, leaf)])])])])])])])]), (47, fork 1 [(41, fork 3 [(49, fork 4 [(48, fork 6 [(44, fork 2 [(13, fork 7 [(28, fork 8 [(45, fork 11 [(25, leaf)])])]), (45, fork 7 [(30, fork 10 [(13, fork 11 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1159 : recipe1159.Good 0 547911 := by decide +kernel

def packetsFrom1156To1159 : List Packet :=
  [⟨4668051502772781087, 0, 2264259, _, recipe1156, checked1156⟩,
   ⟨4668543964797014099, 0, 578631, _, recipe1157, checked1157⟩,
   ⟨4668829858221003011, 1, 2966673, _, recipe1158, checked1158⟩,
   ⟨4674736550655034391, 0, 547911, _, recipe1159, checked1159⟩]

end QubitSettings.Seven.Census.Thirteen
