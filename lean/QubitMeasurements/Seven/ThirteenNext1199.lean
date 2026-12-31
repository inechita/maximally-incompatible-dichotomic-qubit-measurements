import QubitMeasurements.Seven.ThirteenNext1180
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1199) K5191524497296195607
def recipe1199 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed062, seed063, seed064, seed066, seed090, seed157, seed169, seed210]
  tree := fork 8 [(24, fork 0 [(46, fork 3 [(49, fork 6 [(47, fork 1 [(25, fork 2 [(29, fork 7 [(27, fork 9 [(59, fork 10 [(34, leaf)])])])]), (27, fork 2 [(60, fork 5 [(25, fork 9 [(59, fork 10 [(3, leaf)])])])]), (59, fork 2 [(5, fork 5 [(25, fork 7 [(27, fork 10 [(7, leaf)])])])])])])]), (47, fork 3 [(33, fork 4 [(46, fork 1 [(9, fork 2 [(13, fork 7 [(27, fork 9 [(59, fork 10 [(50, leaf)])])])]), (27, fork 2 [(60, fork 5 [(9, fork 9 [(59, fork 10 [(3, leaf)])])])]), (59, fork 2 [(5, fork 5 [(9, fork 7 [(27, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1199 : recipe1199.Good 1 857229 := by decide +kernel

-- (13,1200) K5191524530582192151
def recipe1200 : Recipe 12 where
  seeds := ![seed009, seed035, seed037, seed040, seed062, seed063, seed064, seed066, seed089, seed090, seed157, seed166]
  tree := fork 3 [(5, fork 10 [(24, fork 1 [(27, fork 2 [(59, fork 8 [(3, fork 0 [(19, fork 4 [(37, fork 5 [(46, fork 6 [(50, leaf)])])]), (46, fork 4 [(49, fork 6 [(38, fork 7 [(19, leaf)])])])])])]), (38, fork 0 [(46, fork 2 [(59, fork 4 [(49, fork 7 [(50, fork 8 [(34, fork 9 [(27, leaf)])])])])])]), (59, fork 8 [(35, fork 9 [(27, fork 0 [(46, fork 4 [(49, fork 6 [(38, fork 7 [(47, leaf)])])]), (47, fork 4 [(33, fork 5 [(46, fork 6 [(50, leaf)])])])])])])])]), (37, fork 0 [(19, fork 1 [(27, fork 2 [(33, fork 5 [(49, fork 6 [(50, fork 8 [(3, fork 10 [(26, fork 11 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1200 : recipe1200.Good 1 857477 := by decide +kernel

-- (13,1201) K5206165657481121299
def recipe1201 : Recipe 10 where
  seeds := ![seed010, seed016, seed022, seed040, seed044, seed063, seed064, seed089, seed090, seed157]
  tree := fork 1 [(56, fork 2 [(55, fork 5 [(49, fork 6 [(50, fork 9 [(0, fork 0 [(27, fork 3 [(37, fork 4 [(31, fork 7 [(3, leaf)])])]), (31, fork 3 [(5, fork 7 [(35, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1201 : recipe1201.Good 1 643365 := by decide +kernel

-- (13,1202) K5206231623883820567
def recipe1202 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed090, seed155, seed157]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(59, fork 3 [(5, fork 4 [(34, fork 5 [(33, fork 6 [(3, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1202 : recipe1202.Good 1 887941 := by decide +kernel

-- (13,1203) K5207574058862903827
def recipe1203 : Recipe 10 where
  seeds := ![seed009, seed035, seed037, seed062, seed063, seed064, seed066, seed157, seed169, seed190]
  tree := fork 1 [(27, fork 2 [(35, fork 7 [(24, fork 8 [(5, fork 9 [(62, fork 0 [(17, fork 3 [(53, fork 5 [(29, fork 6 [(44, leaf)])])]), (44, fork 3 [(37, fork 4 [(17, fork 5 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1203 : recipe1203.Good 1 1381769 := by decide +kernel

-- (13,1204) K5209257393984454739
def recipe1204 : Recipe 13 where
  seeds := ![seed004, seed006, seed007, seed009, seed035, seed037, seed040, seed064, seed066, seed134, seed155, seed157, seed166]
  tree := fork 6 [(37, fork 1 [(39, fork 4 [(27, fork 5 [(33, fork 3 [(19, fork 7 [(50, fork 9 [(48, fork 11 [(26, fork 12 [(44, leaf)])])])]), (44, fork 7 [(61, fork 9 [(60, fork 10 [(19, fork 11 [(14, leaf)])])])])])])])]), (44, fork 0 [(37, fork 1 [(46, fork 4 [(27, fork 5 [(40, fork 7 [(61, fork 9 [(60, fork 10 [(19, fork 11 [(14, leaf)])])])])])])])]), (60, fork 10 [(48, fork 11 [(14, fork 4 [(27, fork 5 [(59, fork 0 [(37, fork 1 [(39, fork 3 [(44, fork 7 [(61, leaf)])])]), (39, fork 3 [(46, fork 7 [(34, fork 8 [(37, leaf)])])])])]), (59, fork 2 [(27, fork 0 [(33, fork 1 [(35, fork 3 [(40, fork 7 [(61, leaf)])])]), (35, fork 3 [(42, fork 7 [(34, fork 8 [(33, leaf)])])])])])])])]), (61, fork 1 [(34, fork 9 [(60, fork 10 [(50, fork 11 [(14, fork 0 [(33, fork 2 [(37, fork 3 [(40, fork 4 [(57, leaf)])])]), (37, fork 3 [(44, fork 4 [(27, fork 5 [(33, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1204 : recipe1204.Good 1 855937 := by decide +kernel

-- (13,1205) K5210664769942719511
def recipe1205 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed066, seed155, seed157]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1205 : recipe1205.Good 1 888449 := by decide +kernel

-- (13,1206) K5249226887922712579
def recipe1206 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed064, seed068, seed156, seed157, seed199, seed203]
  tree := fork 2 [(39, fork 5 [(57, fork 6 [(5, fork 3 [(20, fork 0 [(17, fork 4 [(28, fork 7 [(4, fork 9 [(16, fork 10 [(43, leaf)])])])])]), (43, fork 4 [(15, fork 9 [(3, fork 0 [(17, fork 7 [(46, fork 8 [(20, leaf)])]), (46, fork 1 [(17, fork 8 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1206 : recipe1206.Good 0 606837 := by decide +kernel

-- (13,1207) K5260218668100354323
def recipe1207 : Recipe 10 where
  seeds := ![seed009, seed016, seed040, seed063, seed064, seed090, seed095, seed157, seed195, seed210]
  tree := fork 0 [(43, fork 2 [(5, fork 3 [(49, fork 5 [(27, fork 8 [(63, fork 4 [(9, fork 6 [(56, fork 7 [(24, fork 9 [(54, leaf)])])]), (54, fork 1 [(9, fork 6 [(7, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1207 : recipe1207.Good 1 2724877 := by decide +kernel

-- (13,1208) K5262743141412388883
def recipe1208 : Recipe 9 where
  seeds := ![seed010, seed022, seed031, seed040, seed044, seed046, seed052, seed063, seed113]
  tree := fork 0 [(26, fork 1 [(8, fork 2 [(62, fork 3 [(45, fork 4 [(35, fork 5 [(48, fork 6 [(7, fork 7 [(2, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1208 : recipe1208.Good 2 1612074 := by decide +kernel

-- (13,1209) K5332267483208351831
def recipe1209 : Recipe 11 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed052, seed068, seed070, seed146, seed156, seed157]
  tree := fork 4 [(11, fork 5 [(7, fork 8 [(63, fork 0 [(33, fork 6 [(45, fork 7 [(35, fork 2 [(27, fork 9 [(44, fork 10 [(24, leaf)])]), (44, fork 3 [(27, fork 10 [(14, leaf)])])])])]), (35, fork 1 [(33, fork 6 [(58, fork 2 [(25, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 3 [(25, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1209 : recipe1209.Good 0 2638313 := by decide +kernel

-- (13,1210) K5332269665051739413
def recipe1210 : Recipe 10 where
  seeds := ![seed005, seed009, seed010, seed016, seed022, seed040, seed046, seed063, seed090, seed113]
  tree := fork 1 [(47, fork 2 [(30, fork 7 [(14, fork 8 [(3, fork 9 [(1, fork 0 [(48, fork 3 [(56, fork 4 [(55, fork 5 [(4, leaf)])])]), (56, fork 4 [(8, fork 5 [(12, fork 6 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1210 : recipe1210.Good 2 629798 := by decide +kernel

-- (13,1211) K5332337893845369107
def recipe1211 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed037, seed040, seed064, seed066, seed157, seed166, seed169]
  tree := fork 1 [(56, fork 2 [(27, fork 9 [(7, fork 0 [(19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 7 [(26, fork 8 [(46, leaf)])])])])]), (46, fork 3 [(35, fork 4 [(53, fork 5 [(34, fork 6 [(19, fork 7 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1211 : recipe1211.Good 1 886153 := by decide +kernel

-- (13,1212) K5351407771961000471
def recipe1212 : Recipe 10 where
  seeds := ![seed009, seed040, seed062, seed063, seed064, seed066, seed090, seed155, seed157, seed195]
  tree := fork 1 [(5, fork 6 [(27, fork 7 [(48, fork 8 [(8, fork 9 [(63, fork 0 [(40, fork 2 [(33, fork 3 [(46, fork 4 [(9, leaf)])])]), (46, fork 2 [(49, fork 4 [(38, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1212 : recipe1212.Good 1 2694277 := by decide +kernel

-- (13,1213) K5404329491415695635
def recipe1213 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed066, seed157, seed169]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(11, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1213 : recipe1213.Good 1 886409 := by decide +kernel

-- (13,1214) K5476378256142827779
def recipe1214 : Recipe 10 where
  seeds := ![seed010, seed022, seed040, seed044, seed062, seed063, seed064, seed089, seed090, seed157]
  tree := fork 1 [(55, fork 4 [(33, fork 5 [(46, fork 6 [(50, fork 9 [(0, fork 0 [(27, fork 2 [(44, fork 3 [(31, fork 7 [(3, leaf)])])]), (31, fork 2 [(5, fork 7 [(35, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1214 : recipe1214.Good 1 610725 := by decide +kernel

-- (13,1215) K5476385144111628371
def recipe1215 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed035, seed040, seed064, seed066, seed083, seed157]
  tree := fork 5 [(59, fork 7 [(34, fork 10 [(0, fork 4 [(15, fork 6 [(60, fork 8 [(33, fork 0 [(17, fork 2 [(39, fork 3 [(42, leaf)])]), (39, fork 1 [(17, fork 3 [(55, leaf)])])])])]), (42, fork 0 [(17, fork 2 [(55, fork 6 [(21, fork 8 [(23, fork 9 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1215 : recipe1215.Good 1 870033 := by decide +kernel

-- (13,1216) K5476450835636437063
def recipe1216 : Recipe 10 where
  seeds := ![seed009, seed031, seed035, seed040, seed064, seed066, seed156, seed157, seed165, seed169]
  tree := fork 0 [(17, fork 1 [(62, fork 7 [(24, fork 9 [(7, fork 2 [(25, fork 3 [(29, fork 5 [(50, fork 6 [(34, fork 8 [(27, leaf)])])])]), (27, fork 3 [(53, fork 4 [(25, fork 5 [(33, fork 6 [(32, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1216 : recipe1216.Good 1 1901769 := by decide +kernel

-- (13,1217) K5476457467065925659
def recipe1217 : Recipe 11 where
  seeds := ![seed009, seed035, seed037, seed040, seed089, seed090, seed134, seed157, seed166, seed228, seed246]
  tree := fork 2 [(33, fork 6 [(48, fork 0 [(19, fork 1 [(27, fork 3 [(37, fork 4 [(3, fork 7 [(26, fork 8 [(46, fork 9 [(1, leaf)])])])])])]), (46, fork 1 [(38, fork 4 [(34, fork 7 [(14, fork 3 [(13, fork 5 [(37, fork 10 [(1, leaf)])]), (37, fork 9 [(13, fork 10 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1217 : recipe1217.Good 2 789895 := by decide +kernel

-- (13,1218) K5494391545460491783
def recipe1218 : Recipe 10 where
  seeds := ![seed005, seed010, seed016, seed022, seed035, seed040, seed046, seed063, seed064, seed090]
  tree := fork 1 [(31, fork 4 [(59, fork 7 [(46, fork 8 [(50, fork 9 [(3, fork 0 [(48, fork 2 [(56, fork 3 [(55, fork 5 [(5, leaf)])])]), (56, fork 3 [(40, fork 5 [(12, fork 6 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1218 : recipe1218.Good 1 907300 := by decide +kernel

def packetsFrom1199To1218 : List Packet :=
  [⟨5191524497296195607, 1, 857229, _, recipe1199, checked1199⟩,
   ⟨5191524530582192151, 1, 857477, _, recipe1200, checked1200⟩,
   ⟨5206165657481121299, 1, 643365, _, recipe1201, checked1201⟩,
   ⟨5206231623883820567, 1, 887941, _, recipe1202, checked1202⟩,
   ⟨5207574058862903827, 1, 1381769, _, recipe1203, checked1203⟩,
   ⟨5209257393984454739, 1, 855937, _, recipe1204, checked1204⟩,
   ⟨5210664769942719511, 1, 888449, _, recipe1205, checked1205⟩,
   ⟨5249226887922712579, 0, 606837, _, recipe1206, checked1206⟩,
   ⟨5260218668100354323, 1, 2724877, _, recipe1207, checked1207⟩,
   ⟨5262743141412388883, 2, 1612074, _, recipe1208, checked1208⟩,
   ⟨5332267483208351831, 0, 2638313, _, recipe1209, checked1209⟩,
   ⟨5332269665051739413, 2, 629798, _, recipe1210, checked1210⟩,
   ⟨5332337893845369107, 1, 886153, _, recipe1211, checked1211⟩,
   ⟨5351407771961000471, 1, 2694277, _, recipe1212, checked1212⟩,
   ⟨5404329491415695635, 1, 886409, _, recipe1213, checked1213⟩,
   ⟨5476378256142827779, 1, 610725, _, recipe1214, checked1214⟩,
   ⟨5476385144111628371, 1, 870033, _, recipe1215, checked1215⟩,
   ⟨5476450835636437063, 1, 1901769, _, recipe1216, checked1216⟩,
   ⟨5476457467065925659, 2, 789895, _, recipe1217, checked1217⟩,
   ⟨5494391545460491783, 1, 907300, _, recipe1218, checked1218⟩]

end QubitSettings.Seven.Census.Thirteen
