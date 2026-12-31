import QubitMeasurements.Seven.ThirteenNext0620
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,640) K5066558172122631
def recipe0640 : Recipe 10 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed064, seed090, seed157, seed169, seed210]
  tree := fork 0 [(39, fork 1 [(40, fork 4 [(49, fork 7 [(8, fork 2 [(9, fork 3 [(13, fork 6 [(11, fork 8 [(59, fork 9 [(50, leaf)])])])]), (11, fork 3 [(60, fork 5 [(9, fork 8 [(59, fork 9 [(3, leaf)])])])]), (59, fork 3 [(5, fork 5 [(9, fork 6 [(11, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0640 : recipe0640.Good 1 857613 := by decide +kernel

-- (13,641) K5138090851190027
def recipe0641 : Recipe 10 where
  seeds := ![seed009, seed031, seed035, seed040, seed063, seed064, seed090, seed157, seed169, seed210]
  tree := fork 0 [(47, fork 1 [(62, fork 4 [(49, fork 7 [(24, fork 2 [(9, fork 3 [(13, fork 6 [(27, fork 8 [(59, fork 9 [(50, leaf)])])])]), (27, fork 3 [(37, fork 5 [(9, fork 8 [(59, fork 9 [(3, leaf)])])])]), (59, fork 3 [(5, fork 5 [(9, fork 6 [(27, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0641 : recipe0641.Good 1 1905677 := by decide +kernel

-- (13,642) K5349128364251405
def recipe0642 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed066, seed086, seed157, seed169]
  tree := fork 0 [(17, fork 3 [(27, fork 4 [(53, fork 5 [(34, fork 1 [(24, fork 2 [(10, fork 6 [(26, fork 7 [(56, fork 9 [(0, leaf)])])])]), (56, fork 2 [(15, fork 6 [(33, fork 8 [(24, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0642 : recipe0642.Good 1 885913 := by decide +kernel

-- (13,643) K9007206237248785
def recipe0643 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed068, seed150, seed152, seed156, seed157, seed223, seed228]
  tree := fork 4 [(6, fork 5 [(61, fork 6 [(32, fork 7 [(30, fork 10 [(57, fork 11 [(4, fork 0 [(36, fork 1 [(47, fork 3 [(52, leaf)])]), (47, fork 2 [(36, fork 3 [(22, leaf)])])])])])])])]), (22, fork 0 [(47, fork 2 [(52, fork 5 [(61, fork 6 [(43, fork 7 [(30, fork 8 [(6, fork 10 [(57, fork 11 [(20, leaf)])])])])])])])]), (57, fork 5 [(61, fork 11 [(1, fork 6 [(32, fork 7 [(56, fork 9 [(6, fork 0 [(36, fork 1 [(47, fork 3 [(52, leaf)])]), (47, fork 2 [(36, fork 3 [(43, leaf)])])])])]), (43, fork 0 [(47, fork 2 [(52, fork 7 [(56, fork 8 [(32, fork 9 [(22, leaf)])])])])]), (56, fork 8 [(32, fork 9 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(52, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])]), (61, fork 10 [(57, fork 11 [(5, fork 6 [(32, fork 7 [(58, fork 9 [(6, fork 0 [(36, fork 1 [(47, fork 3 [(52, leaf)])]), (47, fork 2 [(36, fork 3 [(43, leaf)])])])])]), (43, fork 0 [(47, fork 2 [(52, fork 7 [(58, fork 8 [(32, fork 9 [(22, leaf)])])])])]), (58, fork 8 [(32, fork 9 [(30, fork 0 [(37, fork 1 [(47, fork 3 [(52, leaf)])]), (47, fork 2 [(37, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0643 : recipe0643.Good 0 640579 := by decide +kernel

-- (13,644) K9007214368129077
def recipe0644 : Recipe 12 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed070, seed076, seed119, seed156, seed157, seed228, seed242]
  tree := fork 5 [(35, fork 4 [(26, fork 0 [(27, fork 2 [(11, fork 3 [(30, fork 7 [(49, fork 8 [(14, fork 10 [(24, fork 11 [(45, leaf)])])])])])])]), (45, fork 2 [(9, fork 3 [(54, fork 6 [(11, fork 7 [(1, fork 0 [(27, fork 8 [(44, fork 9 [(24, leaf)])]), (44, fork 1 [(27, fork 9 [(12, leaf)])])])])])]), (11, fork 3 [(54, fork 7 [(49, fork 10 [(9, fork 0 [(27, fork 8 [(44, fork 9 [(26, leaf)])]), (44, fork 1 [(27, fork 9 [(14, leaf)])])])])])]), (54, fork 6 [(11, fork 7 [(7, fork 10 [(9, fork 0 [(27, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(27, fork 9 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0644 : recipe0644.Good 0 545131 := by decide +kernel

-- (13,645) K9007270792800053
def recipe0645 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed035, seed040, seed062, seed063, seed064, seed066, seed157]
  tree := fork 0 [(39, fork 2 [(31, fork 3 [(59, fork 4 [(60, fork 9 [(8, fork 1 [(40, fork 5 [(33, fork 6 [(42, fork 7 [(50, leaf)])])]), (42, fork 5 [(49, fork 7 [(34, fork 8 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0645 : recipe0645.Good 1 857761 := by decide +kernel

-- (13,646) K9007680291212887
def recipe0646 : Recipe 13 where
  seeds := ![seed009, seed013, seed022, seed023, seed068, seed154, seed155, seed156, seed157, seed199, seed228, seed246, seed247]
  tree := fork 4 [(29, fork 9 [(61, fork 2 [(23, fork 8 [(28, fork 11 [(17, fork 12 [(55, fork 1 [(47, fork 5 [(48, fork 7 [(46, leaf)])]), (48, fork 3 [(47, fork 7 [(38, leaf)])])])])])]), (55, fork 11 [(25, fork 0 [(23, fork 8 [(28, fork 1 [(15, fork 5 [(48, fork 7 [(46, leaf)])]), (48, fork 3 [(15, fork 7 [(38, leaf)])])])]), (46, fork 1 [(15, fork 5 [(38, fork 6 [(23, fork 8 [(12, leaf)])])])])])])])]), (61, fork 10 [(29, fork 2 [(23, fork 8 [(30, fork 11 [(19, fork 12 [(55, fork 1 [(47, fork 5 [(48, fork 7 [(46, leaf)])]), (48, fork 3 [(47, fork 7 [(38, leaf)])])])])])]), (55, fork 11 [(27, fork 0 [(23, fork 8 [(30, fork 1 [(15, fork 5 [(48, fork 7 [(46, leaf)])]), (48, fork 3 [(15, fork 7 [(38, leaf)])])])]), (46, fork 1 [(15, fork 5 [(38, fork 6 [(23, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0646 : recipe0646.Good 0 543831 := by decide +kernel

-- (13,647) K9007697521411347
def recipe0647 : Recipe 11 where
  seeds := ![seed009, seed023, seed035, seed037, seed040, seed064, seed066, seed156, seed157, seed165, seed166]
  tree := fork 1 [(15, fork 0 [(17, fork 3 [(35, fork 8 [(24, fork 2 [(25, fork 4 [(29, fork 6 [(50, fork 7 [(34, fork 9 [(27, leaf)])])])]), (27, fork 4 [(60, fork 5 [(25, fork 6 [(19, fork 7 [(32, leaf)])])])])])])]), (19, fork 2 [(27, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 7 [(32, fork 8 [(26, fork 10 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0647 : recipe0647.Good 1 853457 := by decide +kernel

-- (13,648) K9008161327548277
def recipe0648 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed051, seed052, seed068, seed155, seed157, seed228]
  tree := fork 7 [(61, fork 8 [(48, fork 9 [(14, fork 10 [(1, fork 2 [(27, fork 1 [(46, fork 4 [(11, fork 5 [(39, fork 6 [(31, leaf)])])])]), (31, fork 5 [(7, fork 0 [(27, fork 1 [(46, fork 4 [(11, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0648 : recipe0648.Good 0 544299 := by decide +kernel

-- (13,649) K9008305211968729
def recipe0649 : Recipe 9 where
  seeds := ![seed009, seed035, seed045, seed047, seed155, seed157, seed228, seed246, seed274]
  tree := fork 0 [(44, fork 1 [(38, fork 2 [(37, fork 3 [(34, fork 4 [(50, fork 5 [(14, fork 6 [(13, fork 7 [(3, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0649 : recipe0649.Good 0 2297095 := by decide +kernel

-- (13,650) K9009398285338471
def recipe0650 : Recipe 13 where
  seeds := ![seed003, seed010, seed012, seed018, seed022, seed024, seed042, seed045, seed092, seed094, seed154, seed156, seed157]
  tree := fork 8 [(3, fork 3 [(51, fork 4 [(55, fork 7 [(5, fork 0 [(17, fork 11 [(46, fork 2 [(15, fork 10 [(48, fork 12 [(28, leaf)])]), (48, fork 5 [(15, fork 12 [(16, leaf)])])])]), (46, fork 1 [(17, fork 2 [(15, fork 10 [(48, fork 12 [(14, leaf)])]), (48, fork 5 [(15, fork 12 [(6, leaf)])])])])])])]), (55, fork 6 [(51, fork 7 [(53, fork 0 [(17, fork 11 [(46, fork 2 [(15, fork 10 [(48, fork 12 [(28, leaf)])]), (48, fork 5 [(15, fork 12 [(16, leaf)])])])]), (46, fork 1 [(17, fork 2 [(15, fork 10 [(48, fork 12 [(14, leaf)])]), (48, fork 5 [(15, fork 12 [(6, leaf)])])])])])])])]), (16, fork 0 [(17, fork 2 [(48, fork 5 [(28, fork 9 [(3, fork 11 [(6, fork 3 [(51, fork 4 [(55, fork 7 [(5, leaf)])]), (55, fork 6 [(51, fork 7 [(20, leaf)])])])])])])])]), (17, fork 9 [(3, fork 11 [(46, fork 2 [(29, fork 10 [(48, fork 12 [(28, fork 3 [(51, fork 4 [(55, fork 7 [(5, leaf)])]), (55, fork 6 [(51, fork 7 [(21, leaf)])])])])]), (48, fork 5 [(29, fork 12 [(16, fork 3 [(51, fork 4 [(55, fork 7 [(5, leaf)])]), (55, fork 6 [(51, fork 7 [(21, leaf)])])])])])])])]), (51, fork 4 [(55, fork 7 [(5, fork 9 [(3, fork 0 [(17, fork 11 [(46, fork 2 [(13, fork 10 [(48, fork 12 [(28, leaf)])]), (48, fork 5 [(13, fork 12 [(16, leaf)])])])]), (46, fork 1 [(17, fork 2 [(13, fork 10 [(48, fork 12 [(12, leaf)])]), (48, fork 5 [(13, fork 12 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0650 : recipe0650.Good 0 157813 := by decide +kernel

-- (13,651) K9012705410221379
def recipe0651 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed136, seed153, seed157, seed164, seed166]
  tree := fork 1 [(56, fork 6 [(63, fork 2 [(11, fork 0 [(42, fork 3 [(53, fork 4 [(34, fork 5 [(35, fork 7 [(10, fork 8 [(27, leaf)])])])])])]), (27, fork 0 [(19, fork 3 [(37, fork 4 [(50, fork 5 [(51, fork 7 [(26, fork 9 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0651 : recipe0651.Good 1 2991361 := by decide +kernel

-- (13,652) K9013804917655363
def recipe0652 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed040, seed064, seed066, seed114]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(10, fork 3 [(62, fork 4 [(59, fork 5 [(53, fork 6 [(34, fork 7 [(26, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0652 : recipe0652.Good 1 1934482 := by decide +kernel

-- (13,653) K9024860163281191
def recipe0653 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed155, seed157, seed199, seed228, seed246]
  tree := fork 5 [(33, fork 6 [(48, fork 4 [(29, fork 7 [(12, fork 8 [(34, fork 10 [(1, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])]), (34, fork 7 [(14, fork 9 [(29, fork 10 [(3, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0653 : recipe0653.Good 0 544391 := by decide +kernel

def packetsFrom0640To0653 : List Packet :=
  [⟨5066558172122631, 1, 857613, _, recipe0640, checked0640⟩,
   ⟨5138090851190027, 1, 1905677, _, recipe0641, checked0641⟩,
   ⟨5349128364251405, 1, 885913, _, recipe0642, checked0642⟩,
   ⟨9007206237248785, 0, 640579, _, recipe0643, checked0643⟩,
   ⟨9007214368129077, 0, 545131, _, recipe0644, checked0644⟩,
   ⟨9007270792800053, 1, 857761, _, recipe0645, checked0645⟩,
   ⟨9007680291212887, 0, 543831, _, recipe0646, checked0646⟩,
   ⟨9007697521411347, 1, 853457, _, recipe0647, checked0647⟩,
   ⟨9008161327548277, 0, 544299, _, recipe0648, checked0648⟩,
   ⟨9008305211968729, 0, 2297095, _, recipe0649, checked0649⟩,
   ⟨9009398285338471, 0, 157813, _, recipe0650, checked0650⟩,
   ⟨9012705410221379, 1, 2991361, _, recipe0651, checked0651⟩,
   ⟨9013804917655363, 1, 1934482, _, recipe0652, checked0652⟩,
   ⟨9024860163281191, 0, 544391, _, recipe0653, checked0653⟩]

end QubitSettings.Seven.Census.Thirteen
