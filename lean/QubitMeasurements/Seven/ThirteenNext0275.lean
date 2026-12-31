import QubitMeasurements.Seven.ThirteenNext0260
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,275) K4473342668339
def recipe0275 : Recipe 15 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed148, seed149, seed150, seed152, seed154, seed155, seed156, seed157, seed228]
  tree := fork 14 [(13, fork 6 [(34, fork 3 [(31, fork 7 [(50, fork 9 [(58, fork 13 [(6, fork 1 [(38, fork 2 [(46, fork 5 [(54, leaf)])]), (46, fork 4 [(38, fork 5 [(43, leaf)])])])])]), (58, fork 11 [(50, fork 13 [(14, fork 1 [(38, fork 2 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(38, fork 5 [(42, leaf)])])])])])])]), (42, fork 1 [(46, fork 3 [(31, fork 4 [(55, fork 7 [(58, fork 10 [(34, fork 11 [(43, fork 13 [(14, leaf)])])])])])])]), (50, fork 8 [(34, fork 3 [(31, fork 9 [(58, fork 13 [(6, fork 1 [(38, fork 2 [(47, fork 5 [(54, leaf)])]), (47, fork 4 [(38, fork 5 [(43, leaf)])])])])])]), (43, fork 1 [(47, fork 4 [(54, fork 9 [(58, fork 0 [(31, fork 12 [(34, fork 13 [(22, leaf)])]), (34, fork 3 [(31, fork 13 [(6, leaf)])])])])])]), (58, fork 0 [(31, fork 12 [(34, fork 13 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(54, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])]), (34, fork 3 [(31, fork 13 [(6, fork 1 [(39, fork 2 [(47, fork 5 [(54, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])]), (58, fork 3 [(30, fork 0 [(31, fork 10 [(50, fork 12 [(14, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])]), (31, fork 10 [(34, fork 11 [(50, fork 13 [(14, fork 1 [(39, fork 2 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(39, fork 5 [(42, leaf)])])])])]), (50, fork 12 [(34, fork 13 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0275 : recipe0275.Good 0 52835 := by decide +kernel

-- (13,276) K4473896313649
def recipe0276 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed090, seed100, seed123]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(30, fork 3 [(59, fork 4 [(5, fork 5 [(50, fork 6 [(26, fork 7 [(32, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0276 : recipe0276.Good 1 1934406 := by decide +kernel

-- (13,277) K4621502260755
def recipe0277 : Recipe 9 where
  seeds := ![seed010, seed016, seed024, seed040, seed044, seed063, seed064, seed102, seed157]
  tree := fork 0 [(19, fork 1 [(40, fork 2 [(11, fork 3 [(36, fork 4 [(43, fork 5 [(46, fork 6 [(54, fork 7 [(63, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0277 : recipe0277.Good 1 2724145 := by decide +kernel

-- (13,278) K4700037578839
def recipe0278 : Recipe 9 where
  seeds := ![seed003, seed009, seed010, seed016, seed022, seed040, seed063, seed090, seed113]
  tree := fork 0 [(32, fork 1 [(47, fork 2 [(30, fork 3 [(56, fork 4 [(55, fork 5 [(4, fork 6 [(14, fork 7 [(3, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0278 : recipe0278.Good 2 627814 := by decide +kernel

-- (13,279) K5093916214299
def recipe0279 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed063, seed064, seed153, seed157, seed169, seed191]
  tree := fork 0 [(37, fork 1 [(40, fork 2 [(11, fork 3 [(53, fork 4 [(13, fork 5 [(63, fork 6 [(8, fork 7 [(5, fork 8 [(62, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0279 : recipe0279.Good 1 3479049 := by decide +kernel

-- (13,280) K5239879106983
def recipe0280 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed064, seed068, seed156, seed157, seed228]
  tree := fork 4 [(7, fork 5 [(57, fork 6 [(58, fork 7 [(32, fork 8 [(30, fork 9 [(1, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0280 : recipe0280.Good 0 607819 := by decide +kernel

-- (13,281) K5497563653687
def recipe0281 : Recipe 11 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed035, seed040, seed064, seed066, seed083]
  tree := fork 2 [(48, fork 6 [(59, fork 8 [(34, fork 5 [(14, fork 7 [(60, fork 9 [(33, fork 0 [(17, fork 3 [(39, fork 4 [(42, leaf)])]), (39, fork 1 [(17, fork 4 [(55, leaf)])])])])]), (42, fork 0 [(17, fork 3 [(55, fork 7 [(21, fork 9 [(23, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0281 : recipe0281.Good 1 872080 := by decide +kernel

-- (13,282) K5497565611607
def recipe0282 : Recipe 13 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed052, seed068, seed070, seed156, seed157, seed227, seed228, seed242]
  tree := fork 4 [(11, fork 6 [(26, fork 2 [(27, fork 8 [(14, fork 11 [(24, fork 5 [(7, fork 0 [(30, fork 7 [(61, fork 10 [(45, leaf)])])]), (30, fork 7 [(35, fork 10 [(33, fork 12 [(7, leaf)])])])])])])]), (45, fork 0 [(33, fork 5 [(7, fork 7 [(61, fork 11 [(1, fork 2 [(27, fork 8 [(44, fork 9 [(26, leaf)])]), (44, fork 3 [(27, fork 9 [(14, leaf)])])])])])])]), (61, fork 0 [(35, fork 5 [(7, fork 8 [(14, fork 2 [(46, fork 1 [(26, fork 10 [(45, fork 11 [(24, leaf)])]), (45, fork 3 [(26, fork 11 [(1, leaf)])])])]), (46, fork 9 [(14, fork 1 [(27, fork 10 [(45, fork 11 [(25, leaf)])]), (45, fork 3 [(27, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0282 : recipe0282.Good 0 541163 := by decide +kernel

-- (13,283) K5497565750069
def recipe0283 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed022, seed024, seed040, seed052, seed054, seed064, seed156, seed157, seed182]
  tree := fork 5 [(60, fork 0 [(27, fork 3 [(11, fork 6 [(17, fork 7 [(15, fork 8 [(25, fork 9 [(46, fork 10 [(24, fork 11 [(33, leaf)])])])])])])]), (33, fork 8 [(57, fork 3 [(11, fork 6 [(55, fork 7 [(15, fork 1 [(27, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 2 [(27, fork 10 [(0, leaf)])])])])]), (55, fork 4 [(11, fork 7 [(7, fork 1 [(17, fork 9 [(46, fork 10 [(16, leaf)])]), (46, fork 2 [(17, fork 10 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0283 : recipe0283.Good 1 606457 := by decide +kernel

-- (13,284) K5506155431219
def recipe0284 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed068, seed147, seed156, seed157, seed228]
  tree := fork 4 [(57, fork 5 [(58, fork 6 [(63, fork 7 [(32, fork 8 [(30, fork 9 [(1, fork 0 [(19, fork 2 [(27, fork 3 [(43, leaf)])]), (27, fork 1 [(19, fork 3 [(52, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0284 : recipe0284.Good 0 2704963 := by decide +kernel

-- (13,285) K5511521239271
def recipe0285 : Recipe 9 where
  seeds := ![seed002, seed003, seed010, seed012, seed022, seed024, seed035, seed040, seed064]
  tree := fork 0 [(33, fork 1 [(46, fork 2 [(16, fork 3 [(48, fork 4 [(55, fork 5 [(14, fork 6 [(59, fork 7 [(60, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0285 : recipe0285.Good 1 870640 := by decide +kernel

-- (13,286) K5532189462951
def recipe0286 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed150, seed152, seed156, seed157, seed228, seed256, seed271]
  tree := fork 11 [(63, fork 2 [(22, fork 0 [(31, fork 3 [(52, fork 5 [(43, fork 6 [(30, fork 7 [(6, fork 9 [(20, fork 10 [(50, leaf)])])])])])])]), (50, fork 9 [(5, fork 3 [(37, fork 4 [(52, fork 5 [(58, fork 0 [(31, fork 7 [(38, fork 8 [(30, leaf)])]), (38, fork 1 [(31, fork 8 [(6, leaf)])])])])]), (38, fork 1 [(31, fork 4 [(52, fork 5 [(46, fork 6 [(37, fork 8 [(6, leaf)])])])])]), (52, fork 5 [(43, fork 6 [(37, fork 0 [(31, fork 7 [(38, fork 8 [(22, leaf)])]), (38, fork 1 [(31, fork 8 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0286 : recipe0286.Good 0 2155107 := by decide +kernel

-- (13,287) K5544822702235
def recipe0287 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed040, seed064, seed066, seed157]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(15, fork 3 [(62, fork 4 [(59, fork 5 [(53, fork 6 [(34, fork 7 [(33, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0287 : recipe0287.Good 1 1934481 := by decide +kernel

-- (13,288) K5566281289003
def recipe0288 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed035, seed040, seed063, seed064, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(55, fork 3 [(27, fork 4 [(37, fork 5 [(49, fork 6 [(50, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0288 : recipe0288.Good 1 906497 := by decide +kernel

-- (13,289) K5566281419539
def recipe0289 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed023, seed035, seed040, seed063, seed064, seed157]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(56, fork 3 [(15, fork 4 [(59, fork 5 [(5, fork 6 [(49, fork 7 [(50, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0289 : recipe0289.Good 1 890385 := by decide +kernel

-- (13,290) K5643594629429
def recipe0290 : Recipe 10 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed064, seed153, seed155, seed157, seed163]
  tree := fork 0 [(39, fork 1 [(40, fork 6 [(63, fork 8 [(8, fork 2 [(9, fork 3 [(13, fork 4 [(34, fork 7 [(50, fork 9 [(11, leaf)])])])]), (11, fork 3 [(60, fork 4 [(49, fork 5 [(9, fork 7 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0290 : recipe0290.Good 1 2956801 := by decide +kernel

-- (13,291) K6605667305235
def recipe0291 : Recipe 10 where
  seeds := ![seed007, seed009, seed032, seed035, seed063, seed064, seed155, seed157, seed226, seed228]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(51, fork 3 [(11, fork 4 [(10, fork 5 [(61, fork 6 [(30, fork 8 [(53, fork 9 [(8, leaf)])])])]), (53, fork 5 [(61, fork 6 [(48, fork 7 [(10, fork 9 [(5, leaf)])])])]), (61, fork 6 [(50, fork 7 [(10, fork 8 [(53, fork 9 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0291 : recipe0291.Good 1 343555 := by decide +kernel

def packetsFrom0275To0291 : List Packet :=
  [⟨4473342668339, 0, 52835, _, recipe0275, checked0275⟩,
   ⟨4473896313649, 1, 1934406, _, recipe0276, checked0276⟩,
   ⟨4621502260755, 1, 2724145, _, recipe0277, checked0277⟩,
   ⟨4700037578839, 2, 627814, _, recipe0278, checked0278⟩,
   ⟨5093916214299, 1, 3479049, _, recipe0279, checked0279⟩,
   ⟨5239879106983, 0, 607819, _, recipe0280, checked0280⟩,
   ⟨5497563653687, 1, 872080, _, recipe0281, checked0281⟩,
   ⟨5497565611607, 0, 541163, _, recipe0282, checked0282⟩,
   ⟨5497565750069, 1, 606457, _, recipe0283, checked0283⟩,
   ⟨5506155431219, 0, 2704963, _, recipe0284, checked0284⟩,
   ⟨5511521239271, 1, 870640, _, recipe0285, checked0285⟩,
   ⟨5532189462951, 0, 2155107, _, recipe0286, checked0286⟩,
   ⟨5544822702235, 1, 1934481, _, recipe0287, checked0287⟩,
   ⟨5566281289003, 1, 906497, _, recipe0288, checked0288⟩,
   ⟨5566281419539, 1, 890385, _, recipe0289, checked0289⟩,
   ⟨5643594629429, 1, 2956801, _, recipe0290, checked0290⟩,
   ⟨6605667305235, 1, 343555, _, recipe0291, checked0291⟩]

end QubitSettings.Seven.Census.Thirteen
