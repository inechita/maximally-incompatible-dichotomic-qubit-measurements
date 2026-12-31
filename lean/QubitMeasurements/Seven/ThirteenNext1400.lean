import QubitMeasurements.Seven.ThirteenNext1380
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1400) K13835140793533203779
def recipe1400 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed037, seed064, seed066, seed108, seed114]
  tree := fork 0 [(17, fork 1 [(53, fork 2 [(14, fork 3 [(36, fork 4 [(35, fork 5 [(34, fork 6 [(26, fork 7 [(56, fork 8 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1400 : recipe1400.Good 1 378258 := by decide +kernel

-- (13,1401) K13835217321259438099
def recipe1401 : Recipe 11 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed064, seed068, seed156, seed157, seed199]
  tree := fork 6 [(57, fork 7 [(5, fork 10 [(3, fork 0 [(31, fork 8 [(32, fork 9 [(28, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])]), (32, fork 3 [(31, fork 9 [(12, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1401 : recipe1401.Good 0 607845 := by decide +kernel

-- (13,1402) K13835234883385163793
def recipe1402 : Recipe 9 where
  seeds := ![seed010, seed016, seed024, seed035, seed040, seed044, seed063, seed064, seed157]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(59, fork 4 [(37, fork 5 [(35, fork 6 [(49, fork 7 [(50, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1402 : recipe1402.Good 1 889137 := by decide +kernel

-- (13,1403) K13835252230753619987
def recipe1403 : Recipe 11 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed064, seed156, seed157, seed223, seed228]
  tree := fork 6 [(61, fork 9 [(56, fork 10 [(5, fork 0 [(31, fork 7 [(32, fork 8 [(30, fork 1 [(37, fork 2 [(47, fork 5 [(53, leaf)])]), (47, fork 4 [(37, fork 5 [(43, leaf)])])])])]), (32, fork 3 [(31, fork 8 [(14, fork 1 [(37, fork 2 [(47, fork 5 [(53, leaf)])]), (47, fork 4 [(37, fork 5 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1403 : recipe1403.Good 1 116323 := by decide +kernel

-- (13,1404) K13835410764725223425
def recipe1404 : Recipe 9 where
  seeds := ![seed010, seed014, seed016, seed024, seed031, seed040, seed044, seed144, seed157]
  tree := fork 0 [(19, fork 1 [(58, fork 2 [(57, fork 3 [(11, fork 4 [(54, fork 5 [(37, fork 6 [(43, fork 7 [(51, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1404 : recipe1404.Good 2 1786161 := by decide +kernel

-- (13,1405) K13853213500786409547
def recipe1405 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed153, seed155, seed157]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(27, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(63, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1405 : recipe1405.Good 1 2985089 := by decide +kernel

-- (13,1406) K13853213672320598115
def recipe1406 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed017, seed018, seed021, seed022, seed064, seed157, seed223, seed228]
  tree := fork 7 [(61, fork 8 [(30, fork 9 [(56, fork 10 [(5, fork 3 [(35, fork 4 [(51, fork 1 [(37, fork 2 [(47, fork 6 [(53, leaf)])]), (47, fork 5 [(37, fork 6 [(43, leaf)])])])]), (51, fork 0 [(35, fork 1 [(37, fork 2 [(44, fork 6 [(53, leaf)])]), (44, fork 5 [(37, fork 6 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1406 : recipe1406.Good 1 124675 := by decide +kernel

-- (13,1407) K13871086852375971075
def recipe1407 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed147, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(57, fork 6 [(63, fork 7 [(48, fork 8 [(14, fork 9 [(5, fork 1 [(36, fork 2 [(44, fork 4 [(11, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1407 : recipe1407.Good 1 2182915 := by decide +kernel

-- (13,1408) K13871157221136924929
def recipe1408 : Recipe 10 where
  seeds := ![seed016, seed040, seed063, seed064, seed089, seed090, seed095, seed157, seed210, seed220]
  tree := fork 1 [(5, fork 2 [(46, fork 4 [(43, fork 5 [(27, fork 9 [(63, fork 3 [(9, fork 6 [(40, fork 7 [(24, fork 8 [(54, leaf)])])]), (54, fork 0 [(9, fork 6 [(23, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1408 : recipe1408.Good 1 2724109 := by decide +kernel

-- (13,1409) K13874464569243860999
def recipe1409 : Recipe 9 where
  seeds := ![seed007, seed009, seed032, seed035, seed063, seed064, seed157, seed169, seed191]
  tree := fork 0 [(37, fork 1 [(40, fork 2 [(51, fork 3 [(11, fork 4 [(53, fork 5 [(13, fork 6 [(8, fork 7 [(5, fork 8 [(62, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1409 : recipe1409.Good 1 1390089 := by decide +kernel

-- (13,1410) K13883753234910217219
def recipe1410 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(55, fork 3 [(15, fork 4 [(5, fork 5 [(38, fork 6 [(33, fork 7 [(27, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1410 : recipe1410.Good 1 640149 := by decide +kernel

-- (13,1411) K14169450671211807783
def recipe1411 : Recipe 10 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed024, seed027, seed052, seed054, seed064]
  tree := fork 0 [(35, fork 1 [(37, fork 2 [(46, fork 6 [(63, fork 9 [(57, fork 3 [(16, fork 4 [(52, fork 5 [(24, fork 8 [(4, leaf)])])]), (24, fork 4 [(11, fork 7 [(16, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1411 : recipe1411.Good 1 2179576 := by decide +kernel

-- (13,1412) K14411604599557324867
def recipe1412 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed035, seed040, seed063, seed064, seed157, seed166]
  tree := fork 7 [(49, fork 8 [(50, fork 0 [(35, fork 5 [(59, fork 6 [(60, fork 9 [(30, fork 1 [(19, fork 3 [(39, fork 4 [(40, leaf)])]), (39, fork 2 [(19, fork 4 [(55, leaf)])])])])])]), (39, fork 2 [(19, fork 4 [(55, fork 5 [(27, fork 6 [(37, fork 9 [(26, fork 10 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1412 : recipe1412.Good 1 874241 := by decide +kernel

-- (13,1413) K14414966876054884373
def recipe1413 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed064, seed066, seed157, seed228]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1413 : recipe1413.Good 1 885923 := by decide +kernel

-- (13,1414) K14555641692242839123
def recipe1414 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed017, seed018, seed021, seed022, seed064, seed155, seed157, seed228]
  tree := fork 7 [(61, fork 8 [(48, fork 9 [(14, fork 10 [(5, fork 3 [(35, fork 4 [(51, fork 1 [(37, fork 2 [(46, fork 6 [(53, leaf)])]), (46, fork 5 [(37, fork 6 [(42, leaf)])])])]), (51, fork 0 [(35, fork 1 [(37, fork 2 [(44, fork 6 [(53, leaf)])]), (44, fork 5 [(37, fork 6 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1414 : recipe1414.Good 1 93955 := by decide +kernel

-- (13,1415) K14988156581261095307
def recipe1415 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed051, seed064, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(7, fork 6 [(61, fork 7 [(48, fork 8 [(14, fork 9 [(1, fork 1 [(27, fork 2 [(44, fork 4 [(11, leaf)])]), (44, fork 3 [(27, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1415 : recipe1415.Good 1 85771 := by decide +kernel

-- (13,1416) K15024009250261176523
def recipe1416 : Recipe 11 where
  seeds := ![seed009, seed013, seed023, seed045, seed154, seed155, seed156, seed157, seed228, seed246, seed272]
  tree := fork 3 [(58, fork 8 [(29, fork 9 [(3, fork 10 [(63, fork 0 [(23, fork 7 [(30, fork 1 [(15, fork 4 [(54, fork 6 [(46, leaf)])]), (54, fork 2 [(15, fork 6 [(38, leaf)])])])]), (46, fork 1 [(15, fork 4 [(38, fork 5 [(23, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1416 : recipe1416.Good 0 2231383 := by decide +kernel

-- (13,1417) K15564440312265049115
def recipe1417 : Recipe 9 where
  seeds := ![seed022, seed154, seed156, seed157, seed227, seed228, seed246, seed248, seed286]
  tree := fork 0 [(43, fork 1 [(50, fork 2 [(46, fork 3 [(30, fork 4 [(45, fork 5 [(29, fork 6 [(27, fork 7 [(7, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1417 : recipe1417.Good 1 2115791 := by decide +kernel

-- (13,1418) K15583862085586321433
def recipe1418 : Recipe 10 where
  seeds := ![seed009, seed016, seed022, seed040, seed064, seed066, seed090, seed157, seed228, seed246]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(55, fork 4 [(38, fork 5 [(33, fork 7 [(14, fork 3 [(5, fork 6 [(36, fork 9 [(1, leaf)])]), (36, fork 8 [(5, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1418 : recipe1418.Good 1 640135 := by decide +kernel

-- (13,1419) K15637342331177406483
def recipe1419 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed035, seed064, seed157, seed223, seed228]
  tree := fork 0 [(35, fork 5 [(59, fork 6 [(61, fork 7 [(30, fork 8 [(56, fork 9 [(5, fork 1 [(37, fork 2 [(44, fork 4 [(53, leaf)])]), (44, fork 3 [(37, fork 4 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1419 : recipe1419.Good 1 378627 := by decide +kernel

def packetsFrom1400To1419 : List Packet :=
  [⟨13835140793533203779, 1, 378258, _, recipe1400, checked1400⟩,
   ⟨13835217321259438099, 0, 607845, _, recipe1401, checked1401⟩,
   ⟨13835234883385163793, 1, 889137, _, recipe1402, checked1402⟩,
   ⟨13835252230753619987, 1, 116323, _, recipe1403, checked1403⟩,
   ⟨13835410764725223425, 2, 1786161, _, recipe1404, checked1404⟩,
   ⟨13853213500786409547, 1, 2985089, _, recipe1405, checked1405⟩,
   ⟨13853213672320598115, 1, 124675, _, recipe1406, checked1406⟩,
   ⟨13871086852375971075, 1, 2182915, _, recipe1407, checked1407⟩,
   ⟨13871157221136924929, 1, 2724109, _, recipe1408, checked1408⟩,
   ⟨13874464569243860999, 1, 1390089, _, recipe1409, checked1409⟩,
   ⟨13883753234910217219, 1, 640149, _, recipe1410, checked1410⟩,
   ⟨14169450671211807783, 1, 2179576, _, recipe1411, checked1411⟩,
   ⟨14411604599557324867, 1, 874241, _, recipe1412, checked1412⟩,
   ⟨14414966876054884373, 1, 885923, _, recipe1413, checked1413⟩,
   ⟨14555641692242839123, 1, 93955, _, recipe1414, checked1414⟩,
   ⟨14988156581261095307, 1, 85771, _, recipe1415, checked1415⟩,
   ⟨15024009250261176523, 0, 2231383, _, recipe1416, checked1416⟩,
   ⟨15564440312265049115, 1, 2115791, _, recipe1417, checked1417⟩,
   ⟨15583862085586321433, 1, 640135, _, recipe1418, checked1418⟩,
   ⟨15637342331177406483, 1, 378627, _, recipe1419, checked1419⟩]

end QubitSettings.Seven.Census.Thirteen
