import QubitMeasurements.Seven.ThirteenNext1199
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1219) K5620500048719642963
def recipe1219 : Recipe 11 where
  seeds := ![seed007, seed009, seed032, seed035, seed040, seed063, seed064, seed155, seed157, seed163, seed164]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(51, fork 8 [(8, fork 3 [(9, fork 4 [(13, fork 5 [(34, fork 7 [(50, fork 9 [(11, leaf)])])])]), (11, fork 4 [(60, fork 5 [(42, fork 6 [(9, fork 7 [(48, leaf)])])])])])])]), (42, fork 2 [(49, fork 3 [(11, fork 4 [(53, fork 6 [(34, fork 7 [(48, fork 8 [(10, fork 10 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1219 : recipe1219.Good 1 867841 := by decide +kernel

-- (13,1220) K5621055284928660563
def recipe1220 : Recipe 11 where
  seeds := ![seed009, seed022, seed068, seed154, seed155, seed156, seed157, seed199, seed228, seed246, seed248]
  tree := fork 1 [(55, fork 10 [(7, fork 0 [(46, fork 3 [(38, fork 4 [(47, fork 2 [(29, fork 6 [(12, fork 7 [(61, fork 9 [(25, leaf)])])]), (61, fork 6 [(14, fork 8 [(29, fork 9 [(27, leaf)])])])])])]), (47, fork 3 [(48, fork 5 [(46, fork 2 [(29, fork 6 [(28, fork 7 [(61, fork 9 [(25, leaf)])])]), (61, fork 6 [(30, fork 8 [(29, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1220 : recipe1220.Good 0 543823 := by decide +kernel

-- (13,1221) K5764607525467046221
def recipe1221 : Recipe 9 where
  seeds := ![seed009, seed010, seed035, seed045, seed047, seed155, seed157, seed228, seed246]
  tree := fork 0 [(44, fork 1 [(31, fork 2 [(57, fork 3 [(37, fork 4 [(35, fork 5 [(50, fork 6 [(14, fork 7 [(13, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1221 : recipe1221.Good 0 199975 := by decide +kernel

-- (13,1222) K5764607529500868771
def recipe1222 : Recipe 9 where
  seeds := ![seed009, seed023, seed035, seed037, seed040, seed134, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(33, fork 4 [(37, fork 5 [(48, fork 6 [(26, fork 7 [(34, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1222 : recipe1222.Good 2 789913 := by decide +kernel

-- (13,1223) K5764748260539453923
def recipe1223 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed153, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(63, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1223 : recipe1223.Good 1 2983185 := by decide +kernel

-- (13,1224) K5764748810295202127
def recipe1224 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed040, seed062, seed063, seed064, seed066, seed153, seed157]
  tree := fork 1 [(15, fork 2 [(27, fork 3 [(60, fork 8 [(63, fork 9 [(24, fork 0 [(17, fork 4 [(49, fork 6 [(34, fork 7 [(23, leaf)])])]), (23, fork 4 [(33, fork 5 [(17, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1224 : recipe1224.Good 1 2954385 := by decide +kernel

-- (13,1225) K5764779137042481181
def recipe1225 : Recipe 11 where
  seeds := ![seed009, seed010, seed040, seed044, seed064, seed089, seed090, seed155, seed157, seed228, seed246]
  tree := fork 0 [(46, fork 4 [(57, fork 7 [(48, fork 8 [(14, fork 1 [(27, fork 2 [(37, fork 3 [(31, fork 5 [(11, fork 9 [(1, leaf)])])])]), (31, fork 5 [(35, fork 2 [(5, fork 6 [(37, fork 10 [(1, leaf)])]), (37, fork 9 [(5, fork 10 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1225 : recipe1225.Good 1 593191 := by decide +kernel

-- (13,1226) K5765105601801686281
def recipe1226 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(56, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1226 : recipe1226.Good 1 889893 := by decide +kernel

-- (13,1227) K5765733440390766619
def recipe1227 : Recipe 12 where
  seeds := ![seed009, seed018, seed022, seed023, seed042, seed045, seed135, seed156, seed157, seed228, seed229, seed276]
  tree := fork 7 [(34, fork 3 [(15, fork 0 [(47, fork 6 [(60, fork 8 [(30, fork 9 [(29, fork 1 [(50, fork 2 [(55, fork 5 [(58, leaf)])]), (55, fork 4 [(50, fork 5 [(53, leaf)])])])])])])]), (47, fork 9 [(17, fork 6 [(19, fork 2 [(23, fork 5 [(58, fork 8 [(18, fork 10 [(50, fork 11 [(60, leaf)])])])])]), (60, fork 8 [(30, fork 10 [(15, fork 1 [(19, fork 2 [(23, fork 5 [(58, leaf)])]), (23, fork 4 [(19, fork 5 [(53, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1227 : recipe1227.Good 0 418899 := by decide +kernel

-- (13,1228) K5783062830001459715
def recipe1228 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed044, seed064, seed157, seed166, seed228]
  tree := fork 2 [(56, fork 4 [(37, fork 6 [(50, fork 9 [(1, fork 0 [(19, fork 3 [(27, fork 5 [(31, fork 7 [(26, fork 8 [(47, leaf)])])])]), (47, fork 1 [(19, fork 3 [(59, fork 5 [(35, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1228 : recipe1228.Good 1 886051 := by decide +kernel

-- (13,1229) K5784874086429626887
def recipe1229 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed153, seed157, seed164, seed228]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(11, fork 3 [(53, fork 4 [(34, fork 5 [(63, fork 6 [(10, fork 7 [(51, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1229 : recipe1229.Good 1 2991107 := by decide +kernel

-- (13,1230) K5836666219288133667
def recipe1230 : Recipe 11 where
  seeds := ![seed009, seed022, seed035, seed040, seed064, seed089, seed090, seed134, seed155, seed157, seed166]
  tree := fork 1 [(55, fork 0 [(19, fork 2 [(27, fork 3 [(37, fork 4 [(50, fork 5 [(3, fork 7 [(48, fork 9 [(26, fork 10 [(46, leaf)])])])])])])]), (46, fork 9 [(14, fork 2 [(27, fork 3 [(37, fork 4 [(57, fork 5 [(3, fork 7 [(59, fork 8 [(19, leaf)])])])])]), (57, fork 3 [(13, fork 5 [(34, fork 6 [(27, fork 7 [(59, fork 8 [(50, leaf)])])])])]), (59, fork 3 [(5, fork 4 [(57, fork 5 [(35, fork 6 [(27, fork 8 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1230 : recipe1230.Good 1 871685 := by decide +kernel

-- (13,1231) K6052842387427821607
def recipe1231 : Recipe 11 where
  seeds := ![seed003, seed010, seed022, seed045, seed068, seed070, seed076, seed150, seed156, seed157, seed180]
  tree := fork 2 [(54, fork 4 [(45, fork 6 [(49, fork 3 [(36, fork 1 [(19, fork 5 [(38, fork 7 [(44, fork 9 [(6, fork 10 [(59, leaf)])])])])]), (59, fork 5 [(35, fork 7 [(56, fork 0 [(19, fork 8 [(36, fork 9 [(30, leaf)])]), (36, fork 1 [(19, fork 9 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1231 : recipe1231.Good 0 708961 := by decide +kernel

-- (13,1232) K6090275174895845387
def recipe1232 : Recipe 9 where
  seeds := ![seed003, seed010, seed016, seed031, seed035, seed036, seed040, seed064, seed090]
  tree := fork 0 [(42, fork 1 [(16, fork 2 [(56, fork 3 [(62, fork 4 [(43, fork 5 [(39, fork 6 [(5, fork 7 [(50, fork 8 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1232 : recipe1232.Good 1 1933924 := by decide +kernel

-- (13,1233) K6093370295858561315
def recipe1233 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed064, seed153, seed157, seed169]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(11, fork 3 [(60, fork 4 [(49, fork 5 [(50, fork 6 [(63, fork 7 [(8, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1233 : recipe1233.Good 1 2954761 := by decide +kernel

-- (13,1234) K6341068276478516507
def recipe1234 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed040, seed064, seed115, seed156, seed157, seed228]
  tree := fork 2 [(39, fork 3 [(43, fork 5 [(60, fork 0 [(19, fork 8 [(46, fork 4 [(15, fork 6 [(57, fork 9 [(30, fork 10 [(1, leaf)])])]), (30, fork 6 [(18, fork 7 [(15, fork 10 [(16, leaf)])])])])]), (46, fork 1 [(19, fork 4 [(14, fork 6 [(6, fork 7 [(15, fork 10 [(0, leaf)])])]), (15, fork 6 [(57, fork 9 [(14, fork 10 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1234 : recipe1234.Good 1 606835 := by decide +kernel

-- (13,1235) K6341068276562398491
def recipe1235 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed046, seed133, seed154, seed156, seed157]
  tree := fork 2 [(39, fork 3 [(41, fork 4 [(45, fork 5 [(49, fork 6 [(59, fork 7 [(50, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1235 : recipe1235.Good 1 809569 := by decide +kernel

-- (13,1236) K6341075980526813459
def recipe1236 : Recipe 9 where
  seeds := ![seed009, seed023, seed035, seed040, seed134, seed136, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(48, fork 5 [(51, fork 6 [(26, fork 7 [(34, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1236 : recipe1236.Good 2 806169 := by decide +kernel

-- (13,1237) K6341085868749291539
def recipe1237 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed064, seed066, seed155, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(59, fork 3 [(60, fork 4 [(34, fork 5 [(33, fork 6 [(48, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1237 : recipe1237.Good 1 855683 := by decide +kernel

-- (13,1238) K6341144141639978267
def recipe1238 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed090, seed157, seed228, seed246]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(59, fork 4 [(34, fork 5 [(33, fork 7 [(14, fork 3 [(5, fork 6 [(53, fork 9 [(1, leaf)])]), (53, fork 8 [(5, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1238 : recipe1238.Good 1 885895 := by decide +kernel

def packetsFrom1219To1238 : List Packet :=
  [⟨5620500048719642963, 1, 867841, _, recipe1219, checked1219⟩,
   ⟨5621055284928660563, 0, 543823, _, recipe1220, checked1220⟩,
   ⟨5764607525467046221, 0, 199975, _, recipe1221, checked1221⟩,
   ⟨5764607529500868771, 2, 789913, _, recipe1222, checked1222⟩,
   ⟨5764748260539453923, 1, 2983185, _, recipe1223, checked1223⟩,
   ⟨5764748810295202127, 1, 2954385, _, recipe1224, checked1224⟩,
   ⟨5764779137042481181, 1, 593191, _, recipe1225, checked1225⟩,
   ⟨5765105601801686281, 1, 889893, _, recipe1226, checked1226⟩,
   ⟨5765733440390766619, 0, 418899, _, recipe1227, checked1227⟩,
   ⟨5783062830001459715, 1, 886051, _, recipe1228, checked1228⟩,
   ⟨5784874086429626887, 1, 2991107, _, recipe1229, checked1229⟩,
   ⟨5836666219288133667, 1, 871685, _, recipe1230, checked1230⟩,
   ⟨6052842387427821607, 0, 708961, _, recipe1231, checked1231⟩,
   ⟨6090275174895845387, 1, 1933924, _, recipe1232, checked1232⟩,
   ⟨6093370295858561315, 1, 2954761, _, recipe1233, checked1233⟩,
   ⟨6341068276478516507, 1, 606835, _, recipe1234, checked1234⟩,
   ⟨6341068276562398491, 1, 809569, _, recipe1235, checked1235⟩,
   ⟨6341075980526813459, 2, 806169, _, recipe1236, checked1236⟩,
   ⟨6341085868749291539, 1, 855683, _, recipe1237, checked1237⟩,
   ⟨6341144141639978267, 1, 885895, _, recipe1238, checked1238⟩]

end QubitSettings.Seven.Census.Thirteen
