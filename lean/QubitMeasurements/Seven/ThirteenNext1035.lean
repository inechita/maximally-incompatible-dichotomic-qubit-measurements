import QubitMeasurements.Seven.ThirteenNext1015
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1035) K2368893627335180855
def recipe1035 : Recipe 12 where
  seeds := ![seed010, seed016, seed035, seed040, seed063, seed064, seed085, seed090, seed095, seed157, seed169, seed210]
  tree := fork 0 [(26, fork 1 [(8, fork 2 [(11, fork 3 [(37, fork 4 [(10, fork 5 [(50, fork 6 [(31, fork 8 [(3, fork 10 [(0, leaf)])])])])])])])]), (31, fork 4 [(49, fork 2 [(9, fork 3 [(13, fork 7 [(11, fork 8 [(56, fork 9 [(8, fork 10 [(59, fork 11 [(50, leaf)])])])])])]), (11, fork 3 [(37, fork 10 [(59, fork 5 [(9, fork 8 [(56, fork 9 [(8, fork 11 [(50, leaf)])])]), (50, fork 1 [(9, fork 8 [(3, fork 9 [(26, leaf)])])])])])]), (59, fork 3 [(5, fork 7 [(11, fork 5 [(9, fork 8 [(56, fork 9 [(8, fork 11 [(50, leaf)])])]), (50, fork 1 [(9, fork 8 [(7, fork 9 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1035 : recipe1035.Good 1 888877 := by decide +kernel

-- (13,1036) K2449958197306434279
def recipe1036 : Recipe 12 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed024, seed052, seed054, seed068, seed070, seed156, seed157]
  tree := fork 0 [(33, fork 8 [(45, fork 9 [(35, fork 4 [(11, fork 6 [(55, fork 7 [(15, fork 2 [(27, fork 10 [(44, fork 11 [(24, leaf)])]), (44, fork 3 [(27, fork 11 [(0, leaf)])])])])]), (55, fork 5 [(11, fork 7 [(7, fork 2 [(19, fork 10 [(44, fork 11 [(16, leaf)])]), (44, fork 3 [(19, fork 11 [(0, leaf)])])])])])])])]), (35, fork 1 [(33, fork 8 [(61, fork 4 [(11, fork 6 [(55, fork 7 [(15, fork 2 [(25, fork 10 [(46, fork 11 [(24, leaf)])]), (46, fork 3 [(25, fork 11 [(0, leaf)])])])])]), (55, fork 5 [(11, fork 7 [(7, fork 2 [(17, fork 10 [(46, fork 11 [(16, leaf)])]), (46, fork 3 [(17, fork 11 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1036 : recipe1036.Good 0 541177 := by decide +kernel

-- (13,1037) K2449958197373445095
def recipe1037 : Recipe 11 where
  seeds := ![seed003, seed007, seed009, seed010, seed045, seed154, seed155, seed156, seed157, seed228, seed246]
  tree := fork 1 [(39, fork 4 [(59, fork 9 [(13, fork 10 [(3, fork 2 [(40, fork 3 [(31, fork 5 [(34, fork 6 [(41, fork 8 [(14, leaf)])])])]), (41, fork 5 [(54, fork 0 [(31, fork 7 [(40, fork 8 [(30, leaf)])]), (40, fork 3 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1037 : recipe1037.Good 0 134759 := by decide +kernel

-- (13,1038) K2449958266428459805
def recipe1038 : Recipe 9 where
  seeds := ![seed009, seed040, seed064, seed089, seed090, seed156, seed157, seed195, seed210]
  tree := fork 0 [(17, fork 1 [(5, fork 2 [(25, fork 3 [(35, fork 4 [(27, fork 5 [(32, fork 6 [(24, fork 7 [(63, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1038 : recipe1038.Good 1 2688333 := by decide +kernel

-- (13,1039) K2449958334845945459
def recipe1039 : Recipe 13 where
  seeds := ![seed003, seed010, seed018, seed022, seed024, seed042, seed045, seed092, seed094, seed150, seed156, seed157, seed252]
  tree := fork 8 [(3, fork 4 [(15, fork 9 [(56, fork 0 [(17, fork 10 [(38, fork 11 [(16, fork 2 [(51, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])]), (38, fork 1 [(17, fork 11 [(6, fork 2 [(51, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])])])])]), (15, fork 7 [(3, fork 9 [(56, fork 0 [(29, fork 10 [(38, fork 11 [(28, fork 2 [(13, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])]), (38, fork 1 [(29, fork 11 [(6, fork 2 [(13, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])])])])]), (52, fork 2 [(54, fork 5 [(5, fork 4 [(15, fork 7 [(3, fork 9 [(56, fork 0 [(29, fork 10 [(38, fork 11 [(20, leaf)])]), (38, fork 1 [(29, fork 11 [(6, leaf)])])])])]), (29, fork 7 [(17, fork 9 [(21, fork 10 [(38, fork 11 [(20, fork 12 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1039 : recipe1039.Good 0 188533 := by decide +kernel

def packetsFrom1035To1039 : List Packet :=
  [⟨2368893627335180855, 1, 888877, _, recipe1035, checked1035⟩,
   ⟨2449958197306434279, 0, 541177, _, recipe1036, checked1036⟩,
   ⟨2449958197373445095, 0, 134759, _, recipe1037, checked1037⟩,
   ⟨2449958266428459805, 1, 2688333, _, recipe1038, checked1038⟩,
   ⟨2449958334845945459, 0, 188533, _, recipe1039, checked1039⟩]

end QubitSettings.Seven.Census.Thirteen
