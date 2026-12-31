import QubitMeasurements.Seven.ThirteenNext1360
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1380) K11588324997336138323
def recipe1380 : Recipe 11 where
  seeds := ![seed001, seed002, seed003, seed010, seed024, seed040, seed044, seed064, seed072, seed082, seed115]
  tree := fork 8 [(63, fork 10 [(1, fork 2 [(19, fork 0 [(33, fork 4 [(26, fork 5 [(37, fork 6 [(16, fork 7 [(18, fork 9 [(46, leaf)])])])])])]), (46, fork 4 [(14, fork 7 [(6, fork 0 [(33, fork 3 [(19, fork 5 [(37, fork 6 [(43, leaf)])])]), (43, fork 1 [(33, fork 3 [(16, fork 5 [(52, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1380 : recipe1380.Good 1 2687474 := by decide +kernel

-- (13,1381) K11648841911170695309
def recipe1381 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed129, seed133, seed154, seed156, seed157]
  tree := fork 2 [(39, fork 3 [(41, fork 4 [(61, fork 5 [(56, fork 6 [(59, fork 7 [(50, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1381 : recipe1381.Good 1 838241 := by decide +kernel

-- (13,1382) K11673330440472952867
def recipe1382 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed037, seed040, seed064, seed066, seed067]
  tree := fork 0 [(17, fork 1 [(24, fork 2 [(14, fork 3 [(27, fork 4 [(35, fork 5 [(53, fork 6 [(34, fork 7 [(26, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1382 : recipe1382.Good 1 2983312 := by decide +kernel

-- (13,1383) K11709359031203266915
def recipe1383 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed050, seed064, seed157, seed164, seed228]
  tree := fork 1 [(56, fork 4 [(53, fork 6 [(34, fork 9 [(1, fork 0 [(23, fork 2 [(42, fork 3 [(59, fork 5 [(51, fork 7 [(30, leaf)])])])]), (42, fork 3 [(11, fork 5 [(15, fork 7 [(10, fork 8 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1383 : recipe1383.Good 1 893971 := by decide +kernel

-- (13,1384) K11709361230189699427
def recipe1384 : Recipe 9 where
  seeds := ![seed010, seed016, seed022, seed031, seed040, seed044, seed052, seed137, seed157]
  tree := fork 0 [(27, fork 1 [(57, fork 2 [(11, fork 3 [(46, fork 4 [(37, fork 5 [(34, fork 6 [(7, fork 7 [(48, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1384 : recipe1384.Good 2 1673513 := by decide +kernel

-- (13,1385) K11732440060857942083
def recipe1385 : Recipe 10 where
  seeds := ![seed009, seed022, seed040, seed064, seed089, seed090, seed155, seed157, seed228, seed246]
  tree := fork 0 [(46, fork 1 [(55, fork 3 [(57, fork 4 [(35, fork 6 [(48, fork 7 [(14, fork 2 [(5, fork 5 [(37, fork 9 [(1, leaf)])]), (37, fork 8 [(5, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1385 : recipe1385.Good 1 609543 := by decide +kernel

-- (13,1386) K11817674348272025637
def recipe1386 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed147, seed154, seed155, seed156, seed157, seed199]
  tree := fork 4 [(29, fork 5 [(63, fork 10 [(3, fork 6 [(32, fork 7 [(48, fork 9 [(12, fork 0 [(25, fork 1 [(46, fork 3 [(9, leaf)])]), (46, fork 2 [(25, fork 3 [(40, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(9, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1386 : recipe1386.Good 0 2641477 := by decide +kernel

-- (13,1387) K12105714324229066759
def recipe1387 : Recipe 9 where
  seeds := ![seed009, seed010, seed040, seed064, seed066, seed088, seed090, seed155, seed157]
  tree := fork 0 [(42, fork 1 [(31, fork 2 [(5, fork 3 [(38, fork 4 [(33, fork 5 [(51, fork 6 [(11, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1387 : recipe1387.Good 1 601253 := by decide +kernel

-- (13,1388) K12106247570222874631
def recipe1388 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed153, seed157, seed164]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(11, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(63, fork 7 [(10, fork 8 [(51, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1388 : recipe1388.Good 1 2991233 := by decide +kernel

-- (13,1389) K12393906174641055253
def recipe1389 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed035, seed064, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(59, fork 6 [(61, fork 7 [(48, fork 8 [(14, fork 9 [(5, fork 1 [(37, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(37, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1389 : recipe1389.Good 1 347907 := by decide +kernel

-- (13,1390) K12394752807067189287
def recipe1390 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed066, seed153, seed157, seed164]
  tree := fork 3 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(63, fork 0 [(17, fork 1 [(42, fork 2 [(27, fork 4 [(51, fork 8 [(24, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 8 [(10, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1390 : recipe1390.Good 1 2958481 := by decide +kernel

-- (13,1391) K12725483697090002957
def recipe1391 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed068, seed150, seed156, seed157, seed227, seed228]
  tree := fork 3 [(51, fork 4 [(52, fork 5 [(61, fork 6 [(56, fork 7 [(6, fork 1 [(38, fork 0 [(30, fork 9 [(33, fork 10 [(28, leaf)])]), (33, fork 2 [(30, fork 10 [(1, leaf)])])])]), (38, fork 8 [(6, fork 0 [(31, fork 9 [(33, fork 10 [(25, leaf)])]), (33, fork 2 [(31, fork 10 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1391 : recipe1391.Good 0 581859 := by decide +kernel

-- (13,1392) K13010899392277774625
def recipe1392 : Recipe 9 where
  seeds := ![seed010, seed016, seed022, seed031, seed040, seed044, seed137, seed142, seed157]
  tree := fork 0 [(27, fork 1 [(57, fork 2 [(11, fork 3 [(38, fork 4 [(37, fork 5 [(34, fork 6 [(48, fork 7 [(51, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1392 : recipe1392.Good 2 1689889 := by decide +kernel

-- (13,1393) K13258634802338201625
def recipe1393 : Recipe 12 where
  seeds := ![seed009, seed035, seed040, seed064, seed090, seed156, seed157, seed169, seed210, seed228, seed246, seed248]
  tree := fork 0 [(47, fork 5 [(32, fork 1 [(25, fork 2 [(29, fork 4 [(27, fork 6 [(24, fork 7 [(59, fork 8 [(50, fork 11 [(1, leaf)])])])])])]), (27, fork 2 [(60, fork 7 [(59, fork 3 [(25, fork 6 [(24, fork 8 [(50, fork 11 [(1, leaf)])])]), (50, fork 6 [(26, fork 9 [(25, fork 11 [(3, leaf)])])])])])]), (59, fork 4 [(27, fork 2 [(60, fork 3 [(25, fork 6 [(24, fork 8 [(50, fork 11 [(1, leaf)])])]), (50, fork 6 [(30, fork 9 [(25, fork 11 [(7, leaf)])])])])]), (60, fork 10 [(27, fork 3 [(29, fork 6 [(28, fork 8 [(50, fork 11 [(5, leaf)])])]), (50, fork 6 [(30, fork 9 [(29, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1393 : recipe1393.Good 1 853071 := by decide +kernel

-- (13,1394) K13259181143653093403
def recipe1394 : Recipe 11 where
  seeds := ![seed009, seed013, seed023, seed035, seed040, seed050, seed064, seed066, seed155, seed157, seed164]
  tree := fork 4 [(53, fork 6 [(34, fork 7 [(33, fork 0 [(17, fork 1 [(48, fork 2 [(42, fork 3 [(59, fork 5 [(51, fork 9 [(24, leaf)])])])])]), (42, fork 9 [(10, fork 3 [(11, fork 5 [(15, fork 8 [(48, fork 10 [(59, leaf)])])]), (59, fork 1 [(11, fork 5 [(51, fork 8 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1394 : recipe1394.Good 1 863377 := by decide +kernel

-- (13,1395) K13260849102842763789
def recipe1395 : Recipe 10 where
  seeds := ![seed009, seed045, seed148, seed154, seed155, seed156, seed157, seed228, seed246, seed272]
  tree := fork 1 [(53, fork 2 [(56, fork 7 [(29, fork 8 [(3, fork 9 [(63, fork 0 [(45, fork 3 [(54, fork 5 [(46, fork 6 [(30, leaf)])])]), (46, fork 3 [(38, fork 4 [(45, fork 6 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1395 : recipe1395.Good 0 2264135 := by decide +kernel

-- (13,1396) K13331499394961375245
def recipe1396 : Recipe 9 where
  seeds := ![seed005, seed010, seed016, seed035, seed040, seed044, seed063, seed064, seed157]
  tree := fork 0 [(48, fork 1 [(19, fork 2 [(40, fork 3 [(59, fork 4 [(37, fork 5 [(35, fork 6 [(46, fork 7 [(50, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1396 : recipe1396.Good 1 891169 := by decide +kernel

-- (13,1397) K13835058075146416963
def recipe1397 : Recipe 10 where
  seeds := ![seed005, seed009, seed010, seed016, seed040, seed063, seed064, seed090, seed155, seed157]
  tree := fork 2 [(31, fork 4 [(5, fork 7 [(11, fork 0 [(48, fork 1 [(47, fork 3 [(56, fork 5 [(49, fork 6 [(54, fork 9 [(0, leaf)])])])])]), (49, fork 1 [(46, fork 3 [(56, fork 6 [(38, fork 8 [(48, fork 9 [(14, leaf)])])])])]), (56, fork 1 [(40, fork 5 [(49, fork 6 [(9, fork 8 [(48, fork 9 [(8, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1397 : recipe1397.Good 1 629797 := by decide +kernel

-- (13,1398) K13835058127223413767
def recipe1398 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed044, seed052, seed063, seed113]
  tree := fork 0 [(47, fork 1 [(26, fork 2 [(56, fork 3 [(11, fork 4 [(37, fork 5 [(35, fork 6 [(7, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1398 : recipe1398.Good 2 628010 := by decide +kernel

-- (13,1399) K13835062456013083939
def recipe1399 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed064, seed156, seed157, seed223, seed228]
  tree := fork 4 [(15, fork 5 [(61, fork 6 [(32, fork 7 [(30, fork 8 [(56, fork 9 [(5, fork 0 [(19, fork 2 [(37, fork 3 [(23, leaf)])]), (37, fork 1 [(19, fork 3 [(53, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1399 : recipe1399.Good 1 116307 := by decide +kernel

def packetsFrom1380To1399 : List Packet :=
  [⟨11588324997336138323, 1, 2687474, _, recipe1380, checked1380⟩,
   ⟨11648841911170695309, 1, 838241, _, recipe1381, checked1381⟩,
   ⟨11673330440472952867, 1, 2983312, _, recipe1382, checked1382⟩,
   ⟨11709359031203266915, 1, 893971, _, recipe1383, checked1383⟩,
   ⟨11709361230189699427, 2, 1673513, _, recipe1384, checked1384⟩,
   ⟨11732440060857942083, 1, 609543, _, recipe1385, checked1385⟩,
   ⟨11817674348272025637, 0, 2641477, _, recipe1386, checked1386⟩,
   ⟨12105714324229066759, 1, 601253, _, recipe1387, checked1387⟩,
   ⟨12106247570222874631, 1, 2991233, _, recipe1388, checked1388⟩,
   ⟨12393906174641055253, 1, 347907, _, recipe1389, checked1389⟩,
   ⟨12394752807067189287, 1, 2958481, _, recipe1390, checked1390⟩,
   ⟨12725483697090002957, 0, 581859, _, recipe1391, checked1391⟩,
   ⟨13010899392277774625, 2, 1689889, _, recipe1392, checked1392⟩,
   ⟨13258634802338201625, 1, 853071, _, recipe1393, checked1393⟩,
   ⟨13259181143653093403, 1, 863377, _, recipe1394, checked1394⟩,
   ⟨13260849102842763789, 0, 2264135, _, recipe1395, checked1395⟩,
   ⟨13331499394961375245, 1, 891169, _, recipe1396, checked1396⟩,
   ⟨13835058075146416963, 1, 629797, _, recipe1397, checked1397⟩,
   ⟨13835058127223413767, 2, 628010, _, recipe1398, checked1398⟩,
   ⟨13835062456013083939, 1, 116307, _, recipe1399, checked1399⟩]

end QubitSettings.Seven.Census.Thirteen
