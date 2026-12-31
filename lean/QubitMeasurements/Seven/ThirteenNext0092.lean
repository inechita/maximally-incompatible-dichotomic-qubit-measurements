import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,92) K161296287491
def recipe0092 : Recipe 11 where
  seeds := ![seed015, seed017, seed018, seed021, seed022, seed040, seed051, seed136, seed141, seed157, seed162]
  tree := fork 6 [(7, fork 1 [(34, fork 5 [(61, fork 9 [(2, fork 0 [(42, fork 2 [(41, fork 3 [(11, fork 7 [(43, fork 8 [(49, leaf)])])])]), (49, fork 2 [(50, fork 3 [(27, fork 4 [(42, fork 7 [(59, leaf)])])])])])])]), (50, fork 0 [(19, fork 3 [(27, fork 4 [(41, fork 5 [(45, fork 7 [(59, fork 9 [(18, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0092 : recipe0092.Good 1 815881 := by decide +kernel

-- (13,93) K161296613411
def recipe0093 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed068, seed076, seed154, seed156, seed157, seed228, seed235]
  tree := fork 2 [(39, fork 3 [(41, fork 4 [(45, fork 5 [(14, fork 0 [(44, fork 1 [(30, fork 6 [(6, fork 9 [(12, fork 10 [(49, leaf)])])])])]), (49, fork 6 [(48, fork 9 [(1, fork 0 [(31, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0093 : recipe0093.Good 0 547427 := by decide +kernel

-- (13,94) K164097954101
def recipe0094 : Recipe 13 where
  seeds := ![seed003, seed010, seed018, seed022, seed024, seed064, seed068, seed115, seed156, seed157, seed228, seed229, seed237]
  tree := fork 3 [(22, fork 0 [(19, fork 4 [(30, fork 6 [(18, fork 7 [(57, fork 8 [(6, fork 10 [(16, fork 11 [(51, fork 12 [(52, leaf)])])])])])])])]), (52, fork 6 [(58, fork 2 [(19, fork 8 [(46, fork 11 [(51, fork 4 [(30, fork 5 [(22, fork 7 [(31, fork 10 [(16, leaf)])])]), (31, fork 5 [(57, fork 9 [(30, fork 10 [(17, leaf)])])])])])]), (22, fork 0 [(19, fork 4 [(30, fork 7 [(57, fork 8 [(6, fork 10 [(16, fork 11 [(51, leaf)])])])])])]), (51, fork 0 [(19, fork 8 [(46, fork 4 [(15, fork 5 [(57, fork 9 [(30, fork 10 [(1, leaf)])])]), (30, fork 5 [(22, fork 7 [(15, fork 10 [(16, leaf)])])])])]), (46, fork 1 [(19, fork 4 [(14, fork 5 [(6, fork 7 [(15, fork 10 [(4, leaf)])])]), (15, fork 5 [(57, fork 9 [(14, fork 10 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0094 : recipe0094.Good 0 614515 := by decide +kernel

-- (13,95) K164552323091
def recipe0095 : Recipe 9 where
  seeds := ![seed003, seed010, seed016, seed024, seed031, seed035, seed036, seed040, seed064]
  tree := fork 0 [(42, fork 1 [(16, fork 2 [(56, fork 3 [(15, fork 4 [(62, fork 5 [(43, fork 6 [(39, fork 7 [(53, fork 8 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0095 : recipe0095.Good 1 1933936 := by decide +kernel

-- (13,96) K165087810867
def recipe0096 : Recipe 10 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed090, seed157, seed228, seed246]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(59, fork 5 [(50, fork 7 [(30, fork 4 [(5, fork 6 [(53, fork 9 [(1, leaf)])]), (53, fork 8 [(5, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0096 : recipe0096.Good 1 886279 := by decide +kernel

-- (13,97) K168329020419
def recipe0097 : Recipe 10 where
  seeds := ![seed003, seed010, seed022, seed035, seed040, seed044, seed063, seed064, seed089, seed090]
  tree := fork 0 [(32, fork 2 [(55, fork 3 [(59, fork 6 [(49, fork 7 [(50, fork 1 [(26, fork 4 [(37, fork 5 [(30, fork 8 [(3, leaf)])])]), (30, fork 4 [(12, fork 8 [(35, fork 9 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0097 : recipe0097.Good 1 872804 := by decide +kernel

-- (13,98) K168392917797
def recipe0098 : Recipe 12 where
  seeds := ![seed002, seed003, seed009, seed010, seed022, seed052, seed064, seed066, seed068, seed156, seed157, seed182]
  tree := fork 4 [(11, fork 8 [(58, fork 5 [(7, fork 10 [(14, fork 3 [(24, fork 0 [(33, fork 1 [(36, fork 2 [(47, fork 6 [(57, leaf)])])]), (36, fork 2 [(46, fork 6 [(38, fork 7 [(33, leaf)])])])])]), (24, fork 9 [(14, fork 0 [(27, fork 2 [(17, fork 6 [(25, fork 7 [(33, leaf)])])]), (33, fork 1 [(27, fork 2 [(47, fork 6 [(57, leaf)])])])])])]), (17, fork 0 [(27, fork 6 [(25, fork 7 [(47, fork 9 [(46, fork 10 [(24, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0098 : recipe0098.Good 0 607465 := by decide +kernel

-- (13,99) K171818618173
def recipe0099 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed040, seed062, seed063, seed064, seed066, seed090, seed157]
  tree := fork 0 [(39, fork 2 [(31, fork 3 [(5, fork 8 [(11, fork 9 [(8, fork 1 [(42, fork 4 [(49, fork 6 [(34, fork 7 [(43, leaf)])])]), (43, fork 4 [(33, fork 5 [(42, fork 6 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0099 : recipe0099.Good 1 595621 := by decide +kernel

def packetsFrom0092To0099 : List Packet :=
  [⟨161296287491, 1, 815881, _, recipe0092, checked0092⟩,
   ⟨161296613411, 0, 547427, _, recipe0093, checked0093⟩,
   ⟨164097954101, 0, 614515, _, recipe0094, checked0094⟩,
   ⟨164552323091, 1, 1933936, _, recipe0095, checked0095⟩,
   ⟨165087810867, 1, 886279, _, recipe0096, checked0096⟩,
   ⟨168329020419, 1, 872804, _, recipe0097, checked0097⟩,
   ⟨168392917797, 0, 607465, _, recipe0098, checked0098⟩,
   ⟨171818618173, 1, 595621, _, recipe0099, checked0099⟩]

end QubitSettings.Seven.Census.Thirteen
