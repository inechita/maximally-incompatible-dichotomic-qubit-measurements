import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,320) K18709416120351
def recipe0320 : Recipe 9 where
  seeds := ![seed010, seed022, seed035, seed040, seed046, seed052, seed063, seed064, seed090]
  tree := fork 0 [(24, fork 1 [(8, fork 2 [(59, fork 3 [(12, fork 4 [(48, fork 5 [(7, fork 6 [(46, fork 7 [(50, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0320 : recipe0320.Good 1 874540 := by decide +kernel

-- (13,321) K18897873666471
def recipe0321 : Recipe 9 where
  seeds := ![seed010, seed016, seed035, seed040, seed063, seed064, seed077, seed090, seed157]
  tree := fork 0 [(23, fork 1 [(40, fork 2 [(43, fork 3 [(5, fork 4 [(42, fork 5 [(50, fork 6 [(39, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0321 : recipe0321.Good 1 889381 := by decide +kernel

-- (13,322) K18983793591047
def recipe0322 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed016, seed035, seed040, seed064, seed157, seed166, seed228]
  tree := fork 3 [(56, fork 6 [(50, fork 9 [(1, fork 0 [(35, fork 1 [(39, fork 2 [(23, fork 4 [(59, fork 5 [(53, fork 7 [(30, leaf)])])])])]), (39, fork 2 [(19, fork 4 [(27, fork 5 [(37, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0322 : recipe0322.Good 1 886531 := by decide +kernel

-- (13,323) K19804099318791
def recipe0323 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed037, seed040, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(33, fork 5 [(37, fork 6 [(26, fork 7 [(34, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0323 : recipe0323.Good 2 853401 := by decide +kernel

-- (13,324) K26388280979997
def recipe0324 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed065, seed068, seed070, seed146, seed156, seed157]
  tree := fork 8 [(63, fork 2 [(37, fork 3 [(52, fork 4 [(45, fork 5 [(39, fork 7 [(58, fork 0 [(19, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(19, fork 10 [(14, leaf)])])])])])])]), (39, fork 3 [(52, fork 4 [(57, fork 6 [(37, fork 7 [(35, fork 0 [(19, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(19, fork 10 [(14, leaf)])])])])])])]), (52, fork 4 [(41, fork 5 [(39, fork 6 [(37, fork 7 [(43, fork 0 [(19, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(19, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0324 : recipe0324.Good 0 2704225 := by decide +kernel

-- (13,325) K28587304227597
def recipe0325 : Recipe 10 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed051, seed064, seed156, seed157, seed228]
  tree := fork 2 [(51, fork 5 [(7, fork 6 [(61, fork 7 [(32, fork 8 [(30, fork 9 [(1, fork 0 [(27, fork 1 [(47, fork 4 [(11, leaf)])]), (47, fork 3 [(27, fork 4 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0325 : recipe0325.Good 1 91723 := by decide +kernel

-- (13,326) K29703995724037
def recipe0326 : Recipe 10 where
  seeds := ![seed010, seed021, seed022, seed040, seed044, seed063, seed064, seed089, seed090, seed157]
  tree := fork 1 [(39, fork 2 [(40, fork 5 [(49, fork 6 [(50, fork 9 [(0, fork 0 [(19, fork 3 [(44, fork 4 [(31, fork 7 [(3, leaf)])])]), (31, fork 3 [(5, fork 7 [(35, fork 8 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0326 : recipe0326.Good 1 611109 := by decide +kernel

-- (13,327) K35196183617747
def recipe0327 : Recipe 12 where
  seeds := ![seed009, seed035, seed040, seed064, seed089, seed090, seed134, seed153, seed155, seed157, seed166, seed195]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(50, fork 4 [(3, fork 6 [(48, fork 7 [(63, fork 9 [(26, fork 10 [(46, leaf)])])])])])])])]), (46, fork 9 [(14, fork 2 [(5, fork 4 [(35, fork 8 [(48, fork 3 [(13, fork 1 [(38, fork 5 [(37, fork 7 [(63, leaf)])])]), (38, fork 5 [(27, fork 7 [(59, fork 11 [(13, leaf)])])])])])]), (13, fork 1 [(38, fork 4 [(34, fork 5 [(37, fork 6 [(5, fork 7 [(63, fork 8 [(50, leaf)])])])])])]), (37, fork 1 [(27, fork 3 [(13, fork 4 [(3, fork 6 [(5, fork 7 [(63, fork 8 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0327 : recipe0327.Good 1 2952453 := by decide +kernel

-- (13,328) K35365029482797
def recipe0328 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed035, seed064, seed066, seed157, seed223, seed228, seed234]
  tree := fork 5 [(34, fork 7 [(14, fork 9 [(5, fork 4 [(36, fork 1 [(46, fork 3 [(53, fork 6 [(37, fork 8 [(39, fork 10 [(59, leaf)])])])])]), (59, fork 6 [(33, fork 8 [(56, fork 0 [(36, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(36, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0328 : recipe0328.Good 1 378499 := by decide +kernel

-- (13,329) K35373639270439
def recipe0329 : Recipe 10 where
  seeds := ![seed009, seed035, seed040, seed064, seed135, seed156, seed157, seed164, seed169, seed228]
  tree := fork 1 [(11, fork 2 [(53, fork 8 [(7, fork 9 [(1, fork 0 [(42, fork 3 [(34, fork 4 [(32, fork 6 [(10, fork 7 [(47, leaf)])])])]), (47, fork 3 [(50, fork 4 [(51, fork 5 [(42, fork 6 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0329 : recipe0329.Good 1 861259 := by decide +kernel

-- (13,330) K35425177305115
def recipe0330 : Recipe 9 where
  seeds := ![seed007, seed009, seed040, seed063, seed064, seed090, seed155, seed157, seed195]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 5 [(11, fork 6 [(48, fork 7 [(8, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0330 : recipe0330.Good 1 2694661 := by decide +kernel

-- (13,331) K35605329543283
def recipe0331 : Recipe 10 where
  seeds := ![seed009, seed022, seed045, seed154, seed155, seed156, seed157, seed227, seed228, seed246]
  tree := fork 1 [(55, fork 2 [(59, fork 7 [(33, fork 8 [(29, fork 9 [(3, fork 0 [(46, fork 3 [(38, fork 4 [(47, fork 6 [(14, leaf)])])]), (47, fork 3 [(50, fork 5 [(46, fork 6 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0331 : recipe0331.Good 0 150727 := by decide +kernel

-- (13,332) K35665442439733
def recipe0332 : Recipe 13 where
  seeds := ![seed003, seed010, seed018, seed022, seed024, seed042, seed045, seed150, seed156, seed157, seed228, seed229, seed283]
  tree := fork 7 [(23, fork 4 [(31, fork 5 [(19, fork 6 [(52, fork 8 [(38, fork 9 [(22, fork 10 [(17, fork 11 [(54, fork 12 [(56, leaf)])])])])])])])]), (56, fork 8 [(6, fork 0 [(38, fork 4 [(15, fork 1 [(30, fork 10 [(1, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])]), (30, fork 10 [(16, fork 11 [(15, fork 2 [(18, fork 3 [(22, fork 6 [(59, leaf)])]), (22, fork 5 [(18, fork 6 [(52, leaf)])])])])])])]), (38, fork 9 [(6, fork 4 [(15, fork 1 [(31, fork 10 [(1, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])]), (31, fork 10 [(17, fork 11 [(15, fork 2 [(19, fork 3 [(23, fork 6 [(59, leaf)])]), (23, fork 5 [(19, fork 6 [(52, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0332 : recipe0332.Good 0 188531 := by decide +kernel

-- (13,333) K35674049019987
def recipe0333 : Recipe 12 where
  seeds := ![seed009, seed022, seed068, seed154, seed155, seed156, seed157, seed199, seed227, seed228, seed246, seed262]
  tree := fork 1 [(55, fork 0 [(46, fork 3 [(38, fork 2 [(29, fork 10 [(25, fork 4 [(28, fork 7 [(14, fork 8 [(12, fork 11 [(47, leaf)])])]), (47, fork 6 [(28, fork 7 [(61, fork 8 [(33, leaf)])])])])]), (61, fork 4 [(47, fork 6 [(14, fork 8 [(33, fork 9 [(29, fork 10 [(27, leaf)])])])])])])]), (47, fork 3 [(48, fork 5 [(46, fork 8 [(33, fork 2 [(29, fork 6 [(28, fork 7 [(61, fork 10 [(25, leaf)])])]), (61, fork 6 [(30, fork 9 [(29, fork 10 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0333 : recipe0333.Good 0 543943 := by decide +kernel

-- (13,334) K35678343987267
def recipe0334 : Recipe 12 where
  seeds := ![seed009, seed022, seed064, seed066, seed154, seed155, seed156, seed157, seed227, seed228, seed246, seed259]
  tree := fork 1 [(21, fork 2 [(29, fork 3 [(47, fork 4 [(48, fork 6 [(46, fork 7 [(28, fork 8 [(5, fork 10 [(17, fork 11 [(55, leaf)])])])])])])])]), (55, fork 10 [(27, fork 2 [(29, fork 3 [(61, fork 8 [(5, fork 0 [(21, fork 4 [(48, fork 6 [(46, fork 7 [(28, leaf)])])]), (46, fork 4 [(38, fork 5 [(21, fork 7 [(14, leaf)])])])])])]), (38, fork 0 [(46, fork 3 [(61, fork 5 [(48, fork 7 [(14, fork 8 [(36, fork 9 [(29, leaf)])])])])])]), (61, fork 8 [(37, fork 9 [(29, fork 0 [(46, fork 4 [(38, fork 5 [(47, fork 7 [(14, leaf)])])]), (47, fork 4 [(48, fork 6 [(46, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0334 : recipe0334.Good 1 85191 := by decide +kernel

-- (13,335) K36290334830821
def recipe0335 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed045, seed133, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(58, fork 5 [(60, fork 10 [(29, fork 6 [(34, fork 7 [(50, fork 9 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (50, fork 8 [(34, fork 9 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0335 : recipe0335.Good 0 413251 := by decide +kernel

-- (13,336) K36290337055239
def recipe0336 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed040, seed062, seed063, seed064, seed066, seed157, seed169]
  tree := fork 1 [(15, fork 2 [(27, fork 3 [(60, fork 8 [(24, fork 9 [(7, fork 0 [(17, fork 4 [(49, fork 6 [(34, fork 7 [(19, leaf)])])]), (19, fork 4 [(33, fork 5 [(17, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0336 : recipe0336.Good 1 857241 := by decide +kernel

-- (13,337) K36290370667013
def recipe0337 : Recipe 10 where
  seeds := ![seed009, seed010, seed040, seed062, seed063, seed064, seed066, seed090, seed157, seed195]
  tree := fork 1 [(31, fork 2 [(5, fork 7 [(11, fork 8 [(8, fork 9 [(63, fork 0 [(43, fork 3 [(33, fork 4 [(46, fork 5 [(54, leaf)])])]), (46, fork 3 [(49, fork 5 [(38, fork 6 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0337 : recipe0337.Good 1 2692261 := by decide +kernel

-- (13,338) K36290606411781
def recipe0338 : Recipe 11 where
  seeds := ![seed010, seed016, seed040, seed044, seed063, seed064, seed089, seed090, seed104, seed157, seed219]
  tree := fork 1 [(40, fork 4 [(46, fork 5 [(54, fork 0 [(23, fork 6 [(43, fork 7 [(27, fork 2 [(36, fork 8 [(63, fork 9 [(0, leaf)])])]), (36, fork 8 [(5, fork 9 [(4, fork 10 [(27, leaf)])])])])]), (27, fork 2 [(36, fork 3 [(23, fork 6 [(11, fork 8 [(63, fork 9 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0338 : recipe0338.Good 1 2724133 := by decide +kernel

-- (13,339) K37490775556123
def recipe0339 : Recipe 12 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed023, seed064, seed157, seed223, seed225, seed228, seed229]
  tree := fork 6 [(61, fork 7 [(30, fork 3 [(37, fork 2 [(19, fork 5 [(47, fork 4 [(21, fork 8 [(17, fork 9 [(53, fork 11 [(5, leaf)])])]), (53, fork 8 [(56, fork 10 [(21, fork 11 [(51, leaf)])])])])]), (51, fork 1 [(19, fork 4 [(53, fork 5 [(15, fork 8 [(56, fork 10 [(5, leaf)])])])])])]), (53, fork 0 [(37, fork 8 [(56, fork 2 [(23, fork 5 [(43, fork 10 [(21, fork 11 [(51, leaf)])])]), (51, fork 1 [(23, fork 5 [(15, fork 10 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0339 : recipe0339.Good 1 124435 := by decide +kernel

def packetsFrom0320To0339 : List Packet :=
  [⟨18709416120351, 1, 874540, _, recipe0320, checked0320⟩,
   ⟨18897873666471, 1, 889381, _, recipe0321, checked0321⟩,
   ⟨18983793591047, 1, 886531, _, recipe0322, checked0322⟩,
   ⟨19804099318791, 2, 853401, _, recipe0323, checked0323⟩,
   ⟨26388280979997, 0, 2704225, _, recipe0324, checked0324⟩,
   ⟨28587304227597, 1, 91723, _, recipe0325, checked0325⟩,
   ⟨29703995724037, 1, 611109, _, recipe0326, checked0326⟩,
   ⟨35196183617747, 1, 2952453, _, recipe0327, checked0327⟩,
   ⟨35365029482797, 1, 378499, _, recipe0328, checked0328⟩,
   ⟨35373639270439, 1, 861259, _, recipe0329, checked0329⟩,
   ⟨35425177305115, 1, 2694661, _, recipe0330, checked0330⟩,
   ⟨35605329543283, 0, 150727, _, recipe0331, checked0331⟩,
   ⟨35665442439733, 0, 188531, _, recipe0332, checked0332⟩,
   ⟨35674049019987, 0, 543943, _, recipe0333, checked0333⟩,
   ⟨35678343987267, 1, 85191, _, recipe0334, checked0334⟩,
   ⟨36290334830821, 0, 413251, _, recipe0335, checked0335⟩,
   ⟨36290337055239, 1, 857241, _, recipe0336, checked0336⟩,
   ⟨36290370667013, 1, 2692261, _, recipe0337, checked0337⟩,
   ⟨36290606411781, 1, 2724133, _, recipe0338, checked0338⟩,
   ⟨37490775556123, 1, 124435, _, recipe0339, checked0339⟩]

end QubitSettings.Seven.Census.Thirteen
