import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1280) K6981987007761219619
def recipe1280 : Recipe 12 where
  seeds := ![seed010, seed015, seed018, seed021, seed022, seed032, seed035, seed063, seed064, seed107, seed113, seed117]
  tree := fork 0 [(30, fork 9 [(56, fork 3 [(10, fork 2 [(40, fork 5 [(14, fork 6 [(43, fork 8 [(2, fork 10 [(42, fork 11 [(37, leaf)])])])])])]), (37, fork 10 [(5, fork 6 [(4, fork 4 [(43, fork 1 [(14, fork 2 [(51, fork 8 [(2, leaf)])]), (51, fork 7 [(14, fork 8 [(50, leaf)])])])]), (43, fork 5 [(4, fork 1 [(10, fork 2 [(40, fork 8 [(2, leaf)])]), (40, fork 7 [(10, fork 8 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1280 : recipe1280.Good 1 389666 := by decide +kernel

-- (13,1281) K6989605331143884807
def recipe1281 : Recipe 9 where
  seeds := ![seed009, seed016, seed040, seed063, seed064, seed088, seed090, seed157, seed195]
  tree := fork 0 [(43, fork 1 [(56, fork 2 [(5, fork 3 [(49, fork 4 [(54, fork 5 [(51, fork 6 [(11, fork 7 [(30, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1281 : recipe1281.Good 1 2733061 := by decide +kernel

-- (13,1282) K7003378908439512071
def recipe1282 : Recipe 10 where
  seeds := ![seed009, seed016, seed022, seed040, seed064, seed066, seed090, seed095, seed157, seed210]
  tree := fork 0 [(46, fork 2 [(55, fork 3 [(5, fork 5 [(33, fork 6 [(27, fork 4 [(25, fork 7 [(56, fork 8 [(24, fork 9 [(38, leaf)])])]), (38, fork 1 [(25, fork 7 [(7, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1282 : recipe1282.Good 1 640141 := by decide +kernel

-- (13,1283) K7007882495450489351
def recipe1283 : Recipe 10 where
  seeds := ![seed009, seed045, seed154, seed155, seed156, seed157, seed226, seed228, seed246, seed272]
  tree := fork 1 [(58, fork 6 [(49, fork 7 [(13, fork 8 [(3, fork 9 [(63, fork 0 [(44, fork 2 [(38, fork 3 [(45, fork 5 [(14, leaf)])])]), (45, fork 2 [(54, fork 4 [(44, fork 5 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1283 : recipe1283.Good 0 2235463 := by decide +kernel

-- (13,1284) K7012386095346287111
def recipe1284 : Recipe 11 where
  seeds := ![seed016, seed035, seed040, seed063, seed064, seed090, seed095, seed157, seed169, seed209, seed210]
  tree := fork 3 [(46, fork 9 [(63, fork 1 [(9, fork 2 [(13, fork 5 [(27, fork 6 [(40, fork 7 [(24, fork 8 [(43, fork 10 [(50, leaf)])])])])])]), (27, fork 2 [(37, fork 8 [(43, fork 4 [(9, fork 6 [(40, fork 7 [(24, fork 10 [(50, leaf)])])]), (50, fork 0 [(9, fork 6 [(19, fork 7 [(26, leaf)])])])])])]), (43, fork 2 [(5, fork 5 [(27, fork 4 [(9, fork 6 [(40, fork 7 [(24, fork 10 [(50, leaf)])])]), (50, fork 0 [(9, fork 6 [(23, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1284 : recipe1284.Good 1 2985997 := by decide +kernel

-- (13,1285) K7061644217377886535
def recipe1285 : Recipe 12 where
  seeds := ![seed009, seed035, seed040, seed064, seed090, seed155, seed157, seed169, seed210, seed228, seed246, seed248]
  tree := fork 0 [(46, fork 5 [(48, fork 1 [(25, fork 2 [(29, fork 4 [(27, fork 6 [(8, fork 7 [(59, fork 8 [(34, fork 11 [(1, leaf)])])])])])]), (27, fork 2 [(60, fork 7 [(59, fork 3 [(25, fork 6 [(8, fork 8 [(34, fork 11 [(1, leaf)])])]), (34, fork 6 [(10, fork 9 [(25, fork 11 [(3, leaf)])])])])])]), (59, fork 4 [(27, fork 2 [(60, fork 3 [(25, fork 6 [(8, fork 8 [(34, fork 11 [(1, leaf)])])]), (34, fork 6 [(14, fork 9 [(25, fork 11 [(7, leaf)])])])])]), (60, fork 10 [(27, fork 3 [(29, fork 6 [(12, fork 8 [(34, fork 11 [(5, leaf)])])]), (34, fork 6 [(14, fork 9 [(29, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1285 : recipe1285.Good 1 855055 := by decide +kernel

-- (13,1286) K7061698100376650055
def recipe1286 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1286 : recipe1286.Good 1 885909 := by decide +kernel

-- (13,1287) K7061714584780018695
def recipe1287 : Recipe 9 where
  seeds := ![seed003, seed010, seed016, seed022, seed031, seed040, seed056, seed060, seed090]
  tree := fork 0 [(34, fork 1 [(16, fork 2 [(57, fork 3 [(43, fork 4 [(6, fork 5 [(5, fork 6 [(48, fork 7 [(51, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1287 : recipe1287.Good 2 1689700 := by decide +kernel

-- (13,1288) K7205759404614886695
def recipe1288 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed068, seed156, seed157, seed199, seed228, seed246]
  tree := fork 4 [(57, fork 6 [(32, fork 5 [(5, fork 7 [(28, fork 8 [(58, fork 10 [(1, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])]), (58, fork 7 [(30, fork 9 [(5, fork 10 [(3, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1288 : recipe1288.Good 0 607815 := by decide +kernel

-- (13,1289) K7205759405152022791
def recipe1289 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(3, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1289 : recipe1289.Good 1 886405 := by decide +kernel

-- (13,1290) K7205760521289601079
def recipe1290 : Recipe 10 where
  seeds := ![seed010, seed022, seed035, seed040, seed044, seed046, seed063, seed064, seed089, seed090]
  tree := fork 1 [(40, fork 2 [(59, fork 5 [(48, fork 6 [(46, fork 7 [(50, fork 0 [(26, fork 3 [(44, fork 4 [(31, fork 8 [(3, leaf)])])]), (31, fork 3 [(12, fork 8 [(35, fork 9 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1290 : recipe1290.Good 1 874788 := by decide +kernel

-- (13,1291) K7205847502161974567
def recipe1291 : Recipe 10 where
  seeds := ![seed009, seed010, seed022, seed040, seed062, seed063, seed064, seed066, seed090, seed157]
  tree := fork 1 [(31, fork 2 [(55, fork 3 [(5, fork 8 [(3, fork 9 [(0, fork 0 [(46, fork 4 [(49, fork 6 [(38, fork 7 [(47, leaf)])])]), (47, fork 4 [(33, fork 5 [(46, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1291 : recipe1291.Good 1 611493 := by decide +kernel

-- (13,1292) K7349875701060993287
def recipe1292 : Recipe 10 where
  seeds := ![seed009, seed035, seed040, seed064, seed066, seed090, seed155, seed157, seed169, seed210]
  tree := fork 0 [(46, fork 4 [(33, fork 6 [(48, fork 7 [(8, fork 1 [(25, fork 2 [(29, fork 5 [(27, fork 8 [(59, fork 9 [(34, leaf)])])])]), (27, fork 2 [(60, fork 3 [(25, fork 8 [(59, fork 9 [(3, leaf)])])])]), (59, fork 2 [(5, fork 3 [(25, fork 5 [(27, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1292 : recipe1292.Good 1 855181 := by decide +kernel

-- (13,1293) K7349875708610609415
def recipe1293 : Recipe 12 where
  seeds := ![seed009, seed035, seed040, seed064, seed089, seed090, seed134, seed155, seed157, seed166, seed169, seed210]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(50, fork 4 [(3, fork 6 [(48, fork 8 [(26, fork 9 [(46, fork 10 [(7, leaf)])])])])])])])]), (46, fork 8 [(8, fork 1 [(25, fork 2 [(13, fork 5 [(27, fork 4 [(34, fork 6 [(35, fork 7 [(50, fork 10 [(7, leaf)])])]), (35, fork 7 [(48, fork 10 [(59, fork 11 [(34, leaf)])])])])])]), (27, fork 2 [(37, fork 3 [(25, fork 4 [(3, fork 6 [(35, fork 7 [(19, fork 10 [(7, leaf)])])]), (35, fork 7 [(48, fork 10 [(59, fork 11 [(3, leaf)])])])])])]), (59, fork 2 [(5, fork 3 [(25, fork 4 [(35, fork 5 [(27, fork 7 [(48, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1293 : recipe1293.Good 1 855309 := by decide +kernel

-- (13,1294) K7439946584433164807
def recipe1294 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed064, seed154, seed156, seed157, seed228]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(60, fork 5 [(57, fork 6 [(48, fork 9 [(1, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1294 : recipe1294.Good 1 608867 := by decide +kernel

-- (13,1295) K8070450532572332039
def recipe1295 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed035, seed040, seed089, seed090, seed134, seed157, seed166, seed228, seed246]
  tree := fork 7 [(48, fork 2 [(19, fork 0 [(39, fork 3 [(27, fork 4 [(37, fork 5 [(3, fork 8 [(26, fork 9 [(40, fork 10 [(1, leaf)])])])])])])]), (40, fork 3 [(57, fork 8 [(14, fork 0 [(34, fork 1 [(39, fork 4 [(13, fork 6 [(61, fork 11 [(1, leaf)])]), (61, fork 10 [(13, fork 11 [(3, leaf)])])])]), (39, fork 5 [(34, fork 4 [(13, fork 6 [(37, fork 11 [(1, leaf)])]), (37, fork 10 [(13, fork 11 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1295 : recipe1295.Good 2 790279 := by decide +kernel

-- (13,1296) K8070450808249913671
def recipe1296 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed010, seed035, seed040, seed044, seed064, seed134, seed155, seed157, seed166]
  tree := fork 2 [(19, fork 0 [(39, fork 4 [(27, fork 5 [(37, fork 6 [(31, fork 7 [(50, fork 8 [(48, fork 10 [(26, fork 11 [(40, leaf)])])])])])])])]), (40, fork 10 [(14, fork 4 [(27, fork 0 [(39, fork 5 [(37, fork 6 [(31, fork 7 [(57, fork 8 [(59, fork 9 [(19, leaf)])])])])])]), (57, fork 8 [(59, fork 9 [(50, fork 0 [(34, fork 1 [(39, fork 3 [(31, fork 5 [(61, leaf)])])]), (39, fork 3 [(27, fork 5 [(37, fork 6 [(34, leaf)])])])])])]), (59, fork 7 [(57, fork 9 [(48, fork 0 [(35, fork 1 [(39, fork 3 [(31, fork 5 [(60, leaf)])])]), (39, fork 3 [(27, fork 5 [(37, fork 6 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1296 : recipe1296.Good 1 855841 := by decide +kernel

-- (13,1297) K8070522210957132839
def recipe1297 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed063, seed089, seed090, seed134, seed157, seed163, seed166, seed169]
  tree := fork 10 [(7, fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(49, fork 4 [(3, fork 6 [(48, fork 7 [(26, fork 9 [(40, leaf)])])])])])])]), (40, fork 1 [(9, fork 2 [(13, fork 7 [(8, fork 3 [(34, fork 5 [(3, fork 6 [(35, fork 8 [(49, leaf)])])]), (49, fork 4 [(34, fork 5 [(19, fork 6 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1297 : recipe1297.Good 2 793869 := by decide +kernel

-- (13,1298) K8088464931077292103
def recipe1298 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(23, fork 1 [(56, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1298 : recipe1298.Good 1 889877 := by decide +kernel

-- (13,1299) K8088781800559608327
def recipe1299 : Recipe 11 where
  seeds := ![seed009, seed018, seed022, seed023, seed035, seed040, seed050, seed064, seed066, seed157, seed164]
  tree := fork 7 [(34, fork 8 [(33, fork 0 [(17, fork 4 [(59, fork 9 [(24, fork 1 [(51, fork 2 [(55, fork 3 [(15, fork 5 [(60, leaf)])])]), (55, fork 3 [(42, fork 5 [(53, fork 6 [(51, leaf)])])])])])]), (42, fork 1 [(55, fork 4 [(11, fork 5 [(53, fork 6 [(15, fork 9 [(10, fork 10 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1299 : recipe1299.Good 1 877713 := by decide +kernel

def packetsFrom1280To1299 : List Packet :=
  [⟨6981987007761219619, 1, 389666, _, recipe1280, checked1280⟩,
   ⟨6989605331143884807, 1, 2733061, _, recipe1281, checked1281⟩,
   ⟨7003378908439512071, 1, 640141, _, recipe1282, checked1282⟩,
   ⟨7007882495450489351, 0, 2235463, _, recipe1283, checked1283⟩,
   ⟨7012386095346287111, 1, 2985997, _, recipe1284, checked1284⟩,
   ⟨7061644217377886535, 1, 855055, _, recipe1285, checked1285⟩,
   ⟨7061698100376650055, 1, 885909, _, recipe1286, checked1286⟩,
   ⟨7061714584780018695, 2, 1689700, _, recipe1287, checked1287⟩,
   ⟨7205759404614886695, 0, 607815, _, recipe1288, checked1288⟩,
   ⟨7205759405152022791, 1, 886405, _, recipe1289, checked1289⟩,
   ⟨7205760521289601079, 1, 874788, _, recipe1290, checked1290⟩,
   ⟨7205847502161974567, 1, 611493, _, recipe1291, checked1291⟩,
   ⟨7349875701060993287, 1, 855181, _, recipe1292, checked1292⟩,
   ⟨7349875708610609415, 1, 855309, _, recipe1293, checked1293⟩,
   ⟨7439946584433164807, 1, 608867, _, recipe1294, checked1294⟩,
   ⟨8070450532572332039, 2, 790279, _, recipe1295, checked1295⟩,
   ⟨8070450808249913671, 1, 855841, _, recipe1296, checked1296⟩,
   ⟨8070522210957132839, 2, 793869, _, recipe1297, checked1297⟩,
   ⟨8088464931077292103, 1, 889877, _, recipe1298, checked1298⟩,
   ⟨8088781800559608327, 1, 877713, _, recipe1299, checked1299⟩]

end QubitSettings.Seven.Census.Thirteen
