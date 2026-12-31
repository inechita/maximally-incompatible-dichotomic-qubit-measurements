import QubitMeasurements.Seven.ThirteenNext1280
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1300) K8219350863680962631
def recipe1300 : Recipe 12 where
  seeds := ![seed009, seed022, seed068, seed154, seed155, seed156, seed157, seed198, seed199, seed228, seed246, seed263]
  tree := fork 1 [(55, fork 0 [(44, fork 3 [(36, fork 2 [(13, fork 4 [(47, fork 6 [(12, fork 7 [(35, fork 8 [(37, fork 10 [(25, leaf)])])])])]), (37, fork 10 [(27, fork 4 [(30, fork 7 [(14, fork 9 [(12, fork 11 [(47, leaf)])])]), (47, fork 6 [(30, fork 7 [(35, fork 9 [(13, leaf)])])])])])])]), (47, fork 3 [(48, fork 5 [(44, fork 7 [(35, fork 2 [(13, fork 6 [(28, fork 8 [(37, fork 10 [(25, leaf)])])]), (37, fork 6 [(30, fork 9 [(13, fork 10 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1300 : recipe1300.Good 0 544071 := by decide +kernel

-- (13,1301) K8358699621572153383
def recipe1301 : Recipe 11 where
  seeds := ![seed009, seed016, seed022, seed040, seed063, seed064, seed090, seed095, seed157, seed210, seed217]
  tree := fork 0 [(47, fork 6 [(27, fork 2 [(9, fork 3 [(13, fork 4 [(25, fork 7 [(56, fork 8 [(24, fork 9 [(50, fork 10 [(55, leaf)])])])])])]), (55, fork 3 [(5, fork 4 [(49, fork 5 [(9, fork 7 [(56, fork 8 [(24, fork 9 [(50, leaf)])])]), (50, fork 1 [(9, fork 7 [(7, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1301 : recipe1301.Good 1 644109 := by decide +kernel

-- (13,1302) K8503077571469058567
def recipe1302 : Recipe 11 where
  seeds := ![seed004, seed006, seed007, seed009, seed023, seed040, seed064, seed066, seed073, seed083, seed114]
  tree := fork 8 [(63, fork 10 [(1, fork 2 [(17, fork 0 [(35, fork 4 [(42, fork 5 [(21, fork 6 [(34, fork 7 [(23, fork 9 [(27, leaf)])])])])])]), (27, fork 4 [(14, fork 5 [(52, fork 0 [(30, fork 1 [(35, fork 3 [(23, fork 6 [(6, leaf)])])]), (35, fork 3 [(17, fork 6 [(34, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1302 : recipe1302.Good 1 2688914 := by decide +kernel

-- (13,1303) K9223372764935621643
def recipe1303 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed040, seed064, seed088, seed090, seed157, seed228, seed246]
  tree := fork 0 [(43, fork 1 [(31, fork 2 [(56, fork 4 [(54, fork 5 [(51, fork 7 [(14, fork 3 [(5, fork 6 [(53, fork 9 [(1, leaf)])]), (53, fork 8 [(5, fork 9 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1303 : recipe1303.Good 1 631847 := by decide +kernel

-- (13,1304) K9223374276949758467
def recipe1304 : Recipe 9 where
  seeds := ![seed010, seed016, seed024, seed031, seed040, seed044, seed137, seed144, seed157]
  tree := fork 0 [(19, fork 1 [(57, fork 2 [(11, fork 3 [(38, fork 4 [(37, fork 5 [(42, fork 6 [(48, fork 7 [(51, fork 8 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1304 : recipe1304.Good 2 1657137 := by decide +kernel

-- (13,1305) K9223442476499487835
def recipe1305 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed045, seed047, seed134, seed155, seed157, seed228, seed273]
  tree := fork 5 [(60, fork 6 [(50, fork 7 [(14, fork 8 [(13, fork 9 [(63, fork 0 [(34, fork 1 [(38, fork 2 [(40, fork 3 [(58, leaf)])])]), (38, fork 2 [(44, fork 3 [(37, fork 4 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1305 : recipe1305.Good 0 2494211 := by decide +kernel

-- (13,1306) K9223512777569602275
def recipe1306 : Recipe 10 where
  seeds := ![seed009, seed045, seed047, seed148, seed154, seed155, seed156, seed157, seed228, seed272]
  tree := fork 1 [(37, fork 2 [(35, fork 3 [(56, fork 8 [(25, fork 9 [(63, fork 0 [(44, fork 4 [(38, fork 5 [(45, fork 7 [(14, leaf)])])]), (45, fork 4 [(54, fork 6 [(44, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1306 : recipe1306.Good 0 2264387 := by decide +kernel

-- (13,1307) K9223512785080839687
def recipe1307 : Recipe 10 where
  seeds := ![seed009, seed035, seed037, seed040, seed089, seed090, seed134, seed157, seed166, seed169]
  tree := fork 2 [(33, fork 6 [(48, fork 9 [(7, fork 0 [(19, fork 1 [(27, fork 3 [(37, fork 4 [(3, fork 7 [(26, fork 8 [(46, leaf)])])])])]), (46, fork 1 [(25, fork 3 [(13, fork 4 [(34, fork 5 [(19, fork 7 [(8, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1307 : recipe1307.Good 2 789901 := by decide +kernel

-- (13,1308) K9223512829105036293
def recipe1308 : Recipe 11 where
  seeds := ![seed009, seed010, seed035, seed040, seed044, seed064, seed134, seed155, seed157, seed166, seed169]
  tree := fork 3 [(37, fork 10 [(7, fork 0 [(19, fork 2 [(27, fork 4 [(31, fork 5 [(50, fork 6 [(48, fork 8 [(26, fork 9 [(46, leaf)])])])])])]), (46, fork 8 [(10, fork 1 [(19, fork 2 [(27, fork 4 [(31, fork 5 [(50, fork 6 [(48, leaf)])])])]), (27, fork 4 [(31, fork 5 [(9, fork 6 [(11, fork 7 [(19, leaf)])])])]), (31, fork 2 [(27, fork 5 [(34, fork 6 [(35, fork 7 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1308 : recipe1308.Good 1 855337 := by decide +kernel

-- (13,1309) K9223512961443704865
def recipe1309 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed040, seed063, seed064, seed090, seed157, seed195]
  tree := fork 0 [(39, fork 1 [(43, fork 2 [(56, fork 3 [(5, fork 4 [(49, fork 5 [(54, fork 6 [(11, fork 7 [(30, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1309 : recipe1309.Good 1 2725381 := by decide +kernel

-- (13,1310) K9223513395116903621
def recipe1310 : Recipe 10 where
  seeds := ![seed010, seed022, seed035, seed040, seed052, seed062, seed063, seed064, seed157, seed169]
  tree := fork 3 [(60, fork 5 [(33, fork 6 [(46, fork 7 [(50, fork 0 [(24, fork 1 [(8, fork 2 [(27, fork 4 [(31, fork 9 [(0, leaf)])])])]), (27, fork 1 [(11, fork 4 [(31, fork 8 [(24, fork 9 [(59, leaf)])])])]), (31, fork 1 [(55, fork 2 [(27, fork 8 [(24, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1310 : recipe1310.Good 1 872617 := by decide +kernel

-- (13,1311) K9223513876010905813
def recipe1311 : Recipe 9 where
  seeds := ![seed009, seed022, seed040, seed064, seed066, seed089, seed090, seed155, seed157]
  tree := fork 0 [(46, fork 1 [(55, fork 2 [(5, fork 3 [(38, fork 4 [(33, fork 5 [(35, fork 6 [(27, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1311 : recipe1311.Good 1 609669 := by decide +kernel

-- (13,1312) K9223530507256501269
def recipe1312 : Recipe 9 where
  seeds := ![seed009, seed040, seed063, seed064, seed090, seed155, seed157, seed195, seed210]
  tree := fork 0 [(40, fork 1 [(5, fork 2 [(49, fork 3 [(9, fork 4 [(27, fork 5 [(48, fork 6 [(8, fork 7 [(63, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1312 : recipe1312.Good 1 2694157 := by decide +kernel

-- (13,1313) K9232562863143453699
def recipe1313 : Recipe 10 where
  seeds := ![seed009, seed022, seed035, seed045, seed154, seed155, seed156, seed157, seed228, seed246]
  tree := fork 1 [(55, fork 2 [(57, fork 3 [(58, fork 8 [(29, fork 9 [(3, fork 0 [(46, fork 4 [(34, fork 5 [(47, fork 7 [(14, leaf)])])]), (47, fork 4 [(50, fork 6 [(46, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1313 : recipe1313.Good 0 216135 := by decide +kernel

-- (13,1314) K9232578256306242563
def recipe1314 : Recipe 10 where
  seeds := ![seed009, seed016, seed022, seed023, seed035, seed040, seed064, seed066, seed108, seed114]
  tree := fork 0 [(17, fork 3 [(14, fork 6 [(34, fork 7 [(30, fork 1 [(56, fork 2 [(55, fork 4 [(59, fork 5 [(60, fork 9 [(1, leaf)])])])]), (60, fork 2 [(53, fork 4 [(36, fork 8 [(56, fork 9 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1314 : recipe1314.Good 1 902290 := by decide +kernel

-- (13,1315) K9232801628963243023
def recipe1315 : Recipe 9 where
  seeds := ![seed007, seed009, seed010, seed016, seed035, seed040, seed064, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(31, fork 3 [(56, fork 4 [(59, fork 5 [(53, fork 6 [(50, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1315 : recipe1315.Good 1 886307 := by decide +kernel

-- (13,1316) K9241527483432763467
def recipe1316 : Recipe 9 where
  seeds := ![seed009, seed035, seed040, seed064, seed066, seed153, seed155, seed157, seed169]
  tree := fork 0 [(46, fork 1 [(27, fork 2 [(60, fork 3 [(34, fork 4 [(33, fork 5 [(63, fork 6 [(48, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1316 : recipe1316.Good 1 2952329 := by decide +kernel

-- (13,1317) K9241527653893472355
def recipe1317 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed064, seed157, seed223, seed224, seed228]
  tree := fork 6 [(61, fork 7 [(14, fork 10 [(5, fork 0 [(35, fork 3 [(31, fork 8 [(56, fork 1 [(37, fork 2 [(44, fork 5 [(53, leaf)])]), (44, fork 4 [(37, fork 5 [(43, leaf)])])])])]), (43, fork 1 [(44, fork 3 [(23, fork 4 [(53, fork 8 [(40, fork 9 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1317 : recipe1317.Good 1 116515 := by decide +kernel

-- (13,1318) K9259400853340422663
def recipe1318 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed134, seed155, seed157, seed166, seed169]
  tree := fork 1 [(56, fork 2 [(27, fork 3 [(37, fork 9 [(7, fork 0 [(19, fork 4 [(50, fork 5 [(48, fork 7 [(26, fork 8 [(46, leaf)])])])]), (46, fork 4 [(34, fork 5 [(35, fork 6 [(19, fork 7 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1318 : recipe1318.Good 1 888073 := by decide +kernel

-- (13,1319) K9259400887584948421
def recipe1319 : Recipe 9 where
  seeds := ![seed009, seed035, seed040, seed134, seed136, seed157, seed166, seed169, seed228]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(48, fork 4 [(51, fork 5 [(26, fork 6 [(34, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1319 : recipe1319.Good 2 806155 := by decide +kernel

def packetsFrom1300To1319 : List Packet :=
  [⟨8219350863680962631, 0, 544071, _, recipe1300, checked1300⟩,
   ⟨8358699621572153383, 1, 644109, _, recipe1301, checked1301⟩,
   ⟨8503077571469058567, 1, 2688914, _, recipe1302, checked1302⟩,
   ⟨9223372764935621643, 1, 631847, _, recipe1303, checked1303⟩,
   ⟨9223374276949758467, 2, 1657137, _, recipe1304, checked1304⟩,
   ⟨9223442476499487835, 0, 2494211, _, recipe1305, checked1305⟩,
   ⟨9223512777569602275, 0, 2264387, _, recipe1306, checked1306⟩,
   ⟨9223512785080839687, 2, 789901, _, recipe1307, checked1307⟩,
   ⟨9223512829105036293, 1, 855337, _, recipe1308, checked1308⟩,
   ⟨9223512961443704865, 1, 2725381, _, recipe1309, checked1309⟩,
   ⟨9223513395116903621, 1, 872617, _, recipe1310, checked1310⟩,
   ⟨9223513876010905813, 1, 609669, _, recipe1311, checked1311⟩,
   ⟨9223530507256501269, 1, 2694157, _, recipe1312, checked1312⟩,
   ⟨9232562863143453699, 0, 216135, _, recipe1313, checked1313⟩,
   ⟨9232578256306242563, 1, 902290, _, recipe1314, checked1314⟩,
   ⟨9232801628963243023, 1, 886307, _, recipe1315, checked1315⟩,
   ⟨9241527483432763467, 1, 2952329, _, recipe1316, checked1316⟩,
   ⟨9241527653893472355, 1, 116515, _, recipe1317, checked1317⟩,
   ⟨9259400853340422663, 1, 888073, _, recipe1318, checked1318⟩,
   ⟨9259400887584948421, 2, 806155, _, recipe1319, checked1319⟩]

end QubitSettings.Seven.Census.Thirteen
