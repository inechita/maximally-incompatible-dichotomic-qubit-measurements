import QubitMeasurements.Seven.ThirteenNext1400
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1420) K16140901064820260871
def recipe1420 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed146, seed156, seed157, seed227, seed228, seed270]
  tree := fork 3 [(50, fork 4 [(52, fork 5 [(61, fork 10 [(56, fork 6 [(6, fork 1 [(38, fork 0 [(30, fork 8 [(37, fork 9 [(28, leaf)])]), (37, fork 2 [(30, fork 9 [(5, leaf)])])])]), (38, fork 7 [(6, fork 0 [(27, fork 8 [(37, fork 9 [(25, leaf)])]), (37, fork 2 [(27, fork 9 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1420 : recipe1420.Good 1 2154723 := by decide +kernel

-- (13,1421) K16158915463810667093
def recipe1421 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed064, seed090, seed157, seed228, seed246]
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(56, fork 3 [(59, fork 5 [(50, fork 7 [(14, fork 4 [(5, fork 6 [(53, fork 9 [(1, leaf)])]), (53, fork 8 [(5, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1421 : recipe1421.Good 1 885799 := by decide +kernel

-- (13,1422) K16226750942073126917
def recipe1422 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed035, seed040, seed064, seed066, seed153, seed157]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(55, fork 3 [(27, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(63, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1422 : recipe1422.Good 1 2999425 := by decide +kernel

-- (13,1423) K16285016253964226883
def recipe1423 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed064, seed068, seed115, seed156, seed157, seed228, seed237]
  tree := fork 2 [(39, fork 3 [(22, fork 0 [(19, fork 4 [(30, fork 6 [(18, fork 7 [(57, fork 8 [(6, fork 10 [(16, fork 11 [(43, leaf)])])])])])])]), (43, fork 6 [(58, fork 0 [(19, fork 8 [(46, fork 4 [(15, fork 5 [(57, fork 9 [(30, fork 10 [(1, leaf)])])]), (30, fork 5 [(22, fork 7 [(15, fork 10 [(16, leaf)])])])])]), (46, fork 1 [(19, fork 4 [(14, fork 5 [(6, fork 7 [(15, fork 10 [(4, leaf)])])]), (15, fork 5 [(57, fork 9 [(14, fork 10 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1423 : recipe1423.Good 0 606835 := by decide +kernel

-- (13,1424) K16285016253965271363
def recipe1424 : Recipe 10 where
  seeds := ![seed009, seed010, seed040, seed063, seed064, seed088, seed090, seed155, seed157, seed205]
  tree := fork 1 [(31, fork 2 [(5, fork 4 [(9, fork 6 [(11, fork 8 [(8, fork 3 [(42, fork 5 [(40, fork 7 [(43, fork 9 [(49, leaf)])])]), (49, fork 0 [(42, fork 5 [(51, fork 7 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1424 : recipe1424.Good 1 605221 := by decide +kernel

-- (13,1425) K16429131440932795431
def recipe1425 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed064, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 3 [(31, fork 6 [(61, fork 7 [(48, fork 8 [(14, fork 9 [(5, fork 1 [(37, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(37, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1425 : recipe1425.Good 1 85795 := by decide +kernel

-- (13,1426) K16501190134281273863
def recipe1426 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed157, seed223, seed228, seed246]
  tree := fork 0 [(35, fork 5 [(61, fork 6 [(30, fork 7 [(56, fork 8 [(5, fork 9 [(3, fork 1 [(37, fork 2 [(44, fork 4 [(53, leaf)])]), (44, fork 3 [(37, fork 4 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1426 : recipe1426.Good 1 116487 := by decide +kernel

def packetsFrom1420To1426 : List Packet :=
  [⟨16140901064820260871, 1, 2154723, _, recipe1420, checked1420⟩,
   ⟨16158915463810667093, 1, 885799, _, recipe1421, checked1421⟩,
   ⟨16226750942073126917, 1, 2999425, _, recipe1422, checked1422⟩,
   ⟨16285016253964226883, 0, 606835, _, recipe1423, checked1423⟩,
   ⟨16285016253965271363, 1, 605221, _, recipe1424, checked1424⟩,
   ⟨16429131440932795431, 1, 85795, _, recipe1425, checked1425⟩,
   ⟨16501190134281273863, 1, 116487, _, recipe1426, checked1426⟩]

end QubitSettings.Seven.Census.Thirteen
