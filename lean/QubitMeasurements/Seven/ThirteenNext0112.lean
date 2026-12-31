import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,112) K223506538535
def recipe0112 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed035, seed040, seed063, seed064, seed090]
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(59, fork 5 [(5, fork 6 [(49, fork 7 [(50, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0112 : recipe0112.Good 1 906276 := by decide +kernel

-- (13,113) K227686088743
def recipe0113 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed068, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 3 [(31, fork 6 [(61, fork 7 [(48, fork 8 [(14, fork 9 [(1, fork 1 [(36, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0113 : recipe0113.Good 0 544547 := by decide +kernel

-- (13,114) K227733933607
def recipe0114 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed022, seed052, seed068, seed154, seed156, seed157, seed227, seed228, seed242]
  tree := fork 3 [(11, fork 6 [(48, fork 4 [(7, fork 5 [(61, fork 7 [(14, fork 1 [(46, fork 0 [(30, fork 9 [(33, fork 10 [(24, leaf)])]), (33, fork 2 [(30, fork 10 [(1, leaf)])])])]), (46, fork 8 [(14, fork 0 [(27, fork 9 [(33, fork 10 [(25, leaf)])]), (33, fork 2 [(27, fork 10 [(1, leaf)])])])])])]), (30, fork 1 [(27, fork 5 [(26, fork 7 [(14, fork 9 [(33, fork 10 [(24, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0114 : recipe0114.Good 0 542955 := by decide +kernel

-- (13,115) K227820240931
def recipe0115 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed040, seed051, seed134, seed155, seed157, seed161]
  tree := fork 6 [(7, fork 7 [(59, fork 9 [(14, fork 0 [(34, fork 5 [(61, fork 8 [(50, fork 1 [(27, fork 2 [(46, fork 4 [(9, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])]), (46, fork 3 [(27, fork 4 [(40, fork 5 [(44, fork 8 [(19, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0115 : recipe0115.Good 1 806665 := by decide +kernel

-- (13,116) K227851379493
def recipe0116 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed154, seed156, seed157, seed223, seed228]
  tree := fork 2 [(37, fork 3 [(43, fork 4 [(61, fork 5 [(48, fork 8 [(56, fork 9 [(5, fork 0 [(31, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0116 : recipe0116.Good 1 117347 := by decide +kernel

-- (13,117) K232048164871
def recipe0117 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed045, seed047, seed134, seed155, seed157, seed228]
  tree := fork 7 [(60, fork 8 [(50, fork 9 [(14, fork 10 [(13, fork 0 [(34, fork 5 [(58, fork 1 [(39, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(39, fork 4 [(40, leaf)])])])]), (39, fork 2 [(44, fork 4 [(55, fork 5 [(37, fork 6 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0117 : recipe0117.Good 0 413443 := by decide +kernel

-- (13,118) K244864518937
def recipe0118 : Recipe 9 where
  seeds := ![seed009, seed016, seed019, seed022, seed023, seed035, seed040, seed064, seed066]
  tree := fork 0 [(17, fork 1 [(24, fork 2 [(32, fork 3 [(55, fork 4 [(15, fork 5 [(59, fork 6 [(5, fork 7 [(34, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0118 : recipe0118.Good 1 902352 := by decide +kernel

-- (13,119) K249191996439
def recipe0119 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed040, seed044, seed134, seed155, seed157, seed161]
  tree := fork 8 [(59, fork 10 [(14, fork 5 [(40, fork 0 [(34, fork 1 [(46, fork 3 [(31, fork 4 [(55, fork 6 [(61, fork 9 [(50, leaf)])])])])]), (46, fork 6 [(44, fork 4 [(27, fork 7 [(31, fork 9 [(19, fork 11 [(55, leaf)])])]), (55, fork 3 [(27, fork 7 [(34, fork 9 [(50, leaf)])])])])])]), (55, fork 2 [(40, fork 9 [(50, fork 0 [(34, fork 1 [(39, fork 3 [(31, fork 6 [(61, leaf)])])]), (39, fork 3 [(27, fork 6 [(37, fork 7 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0119 : recipe0119.Good 1 806689 := by decide +kernel

-- (13,120) K249259950109
def recipe0120 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed012, seed022, seed024, seed045, seed094, seed154, seed156, seed157]
  tree := fork 0 [(45, fork 4 [(55, fork 6 [(5, fork 7 [(3, fork 1 [(17, fork 9 [(46, fork 3 [(13, fork 8 [(50, fork 10 [(28, leaf)])]), (50, fork 5 [(13, fork 10 [(16, leaf)])])])]), (46, fork 2 [(17, fork 3 [(13, fork 8 [(50, fork 10 [(12, leaf)])]), (50, fork 5 [(13, fork 10 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0120 : recipe0120.Good 0 149749 := by decide +kernel

-- (13,121) K274912391767
def recipe0121 : Recipe 13 where
  seeds := ![seed003, seed010, seed022, seed024, seed040, seed052, seed054, seed064, seed090, seed097, seed156, seed157, seed210]
  tree := fork 2 [(8, fork 0 [(46, fork 1 [(24, fork 5 [(55, fork 7 [(9, fork 12 [(0, fork 4 [(12, fork 8 [(60, fork 9 [(15, leaf)])]), (60, fork 6 [(12, fork 9 [(11, leaf)])])])])])])])]), (9, fork 5 [(55, fork 12 [(57, fork 0 [(25, fork 10 [(46, fork 11 [(24, fork 4 [(13, fork 8 [(60, fork 9 [(15, leaf)])]), (60, fork 6 [(13, fork 9 [(11, leaf)])])])])]), (46, fork 1 [(25, fork 11 [(8, fork 4 [(13, fork 8 [(60, fork 9 [(15, leaf)])]), (60, fork 6 [(13, fork 9 [(11, leaf)])])])])])])])]), (11, fork 4 [(60, fork 5 [(55, fork 6 [(15, fork 7 [(9, fork 12 [(3, fork 0 [(27, fork 10 [(46, fork 11 [(24, leaf)])]), (46, fork 1 [(27, fork 11 [(8, leaf)])])])])])])])]), (55, fork 0 [(17, fork 10 [(46, fork 7 [(9, fork 11 [(24, fork 12 [(57, fork 4 [(5, fork 8 [(60, fork 9 [(15, leaf)])]), (60, fork 6 [(5, fork 9 [(11, leaf)])])])])]), (57, fork 3 [(9, fork 11 [(16, fork 4 [(5, fork 8 [(60, fork 9 [(7, leaf)])]), (60, fork 6 [(5, fork 9 [(3, leaf)])])])])])])]), (46, fork 1 [(17, fork 7 [(9, fork 11 [(8, fork 12 [(57, fork 4 [(5, fork 8 [(60, fork 9 [(15, leaf)])]), (60, fork 6 [(5, fork 9 [(11, leaf)])])])])]), (57, fork 3 [(9, fork 11 [(0, fork 4 [(5, fork 8 [(60, fork 9 [(7, leaf)])]), (60, fork 6 [(5, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0121 : recipe0121.Good 1 606333 := by decide +kernel

-- (13,122) K292377071963
def recipe0122 : Recipe 12 where
  seeds := ![seed003, seed009, seed010, seed022, seed068, seed148, seed150, seed154, seed155, seed156, seed157, seed199]
  tree := fork 4 [(13, fork 11 [(3, fork 3 [(54, fork 1 [(47, fork 5 [(48, fork 6 [(55, fork 0 [(31, fork 9 [(38, fork 10 [(28, leaf)])]), (38, fork 2 [(31, fork 10 [(4, leaf)])])])])])]), (55, fork 5 [(56, fork 1 [(46, fork 2 [(31, fork 7 [(38, fork 8 [(47, fork 10 [(12, leaf)])])])]), (47, fork 7 [(54, fork 0 [(31, fork 9 [(46, fork 10 [(28, leaf)])]), (46, fork 2 [(31, fork 10 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0122 : recipe0122.Good 0 576613 := by decide +kernel

-- (13,123) K294255690383
def recipe0123 : Recipe 10 where
  seeds := ![seed009, seed018, seed022, seed068, seed156, seed157, seed199, seed228, seed246, seed248]
  tree := fork 0 [(47, fork 1 [(51, fork 2 [(52, fork 4 [(38, fork 9 [(7, fork 3 [(29, fork 5 [(28, fork 6 [(61, fork 8 [(25, leaf)])])]), (61, fork 5 [(30, fork 7 [(29, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0123 : recipe0123.Good 0 549967 := by decide +kernel

def packetsFrom0112To0123 : List Packet :=
  [⟨223506538535, 1, 906276, _, recipe0112, checked0112⟩,
   ⟨227686088743, 0, 544547, _, recipe0113, checked0113⟩,
   ⟨227733933607, 0, 542955, _, recipe0114, checked0114⟩,
   ⟨227820240931, 1, 806665, _, recipe0115, checked0115⟩,
   ⟨227851379493, 1, 117347, _, recipe0116, checked0116⟩,
   ⟨232048164871, 0, 413443, _, recipe0117, checked0117⟩,
   ⟨244864518937, 1, 902352, _, recipe0118, checked0118⟩,
   ⟨249191996439, 1, 806689, _, recipe0119, checked0119⟩,
   ⟨249259950109, 0, 149749, _, recipe0120, checked0120⟩,
   ⟨274912391767, 1, 606333, _, recipe0121, checked0121⟩,
   ⟨292377071963, 0, 576613, _, recipe0122, checked0122⟩,
   ⟨294255690383, 0, 549967, _, recipe0123, checked0123⟩]

end QubitSettings.Seven.Census.Thirteen
