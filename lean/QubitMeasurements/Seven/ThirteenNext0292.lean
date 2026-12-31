import QubitMeasurements.Seven.ThirteenNext0275
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,292) K8796161519155
def recipe0292 : Recipe 13 where
  seeds := ![seed000, seed001, seed002, seed003, seed010, seed021, seed022, seed064, seed065, seed068, seed070, seed156, seed157]
  tree := fork 12 [(14, fork 4 [(16, fork 3 [(44, fork 7 [(41, fork 0 [(33, fork 5 [(55, fork 8 [(57, fork 9 [(45, fork 10 [(43, leaf)])])])])]), (45, fork 8 [(57, fork 10 [(58, fork 0 [(33, fork 5 [(37, fork 6 [(41, leaf)])]), (37, fork 1 [(33, fork 6 [(55, leaf)])])])])]), (57, fork 9 [(45, fork 10 [(46, fork 0 [(33, fork 5 [(39, fork 6 [(41, leaf)])]), (39, fork 1 [(33, fork 6 [(55, leaf)])])])])])]), (46, fork 2 [(44, fork 7 [(57, fork 9 [(58, fork 0 [(35, fork 5 [(39, fork 6 [(43, leaf)])]), (39, fork 1 [(35, fork 6 [(55, leaf)])])])])])])])]), (16, fork 11 [(14, fork 3 [(17, fork 2 [(19, fork 7 [(57, fork 9 [(58, fork 0 [(35, fork 5 [(39, fork 6 [(43, leaf)])]), (39, fork 1 [(35, fork 6 [(55, leaf)])])])])])]), (19, fork 7 [(41, fork 0 [(33, fork 5 [(55, fork 8 [(57, fork 9 [(45, fork 10 [(43, leaf)])])])])]), (45, fork 8 [(57, fork 10 [(58, fork 0 [(33, fork 5 [(37, fork 6 [(41, leaf)])]), (37, fork 1 [(33, fork 6 [(55, leaf)])])])])]), (57, fork 9 [(45, fork 10 [(17, fork 0 [(33, fork 5 [(39, fork 6 [(41, leaf)])]), (39, fork 1 [(33, fork 6 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0292 : recipe0292.Good 0 607201 := by decide +kernel

-- (13,293) K8811394945053
def recipe0293 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed076, seed152, seed157, seed199, seed228, seed246]
  tree := fork 5 [(49, fork 6 [(56, fork 4 [(13, fork 7 [(4, fork 8 [(50, fork 10 [(1, fork 0 [(38, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(38, fork 3 [(41, leaf)])])])])])]), (50, fork 7 [(6, fork 9 [(13, fork 10 [(3, fork 0 [(38, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(38, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0293 : recipe0293.Good 0 579079 := by decide +kernel

-- (13,294) K8811663366929
def recipe0294 : Recipe 10 where
  seeds := ![seed003, seed010, seed018, seed022, seed052, seed064, seed068, seed070, seed156, seed157]
  tree := fork 2 [(51, fork 3 [(11, fork 4 [(7, fork 5 [(57, fork 6 [(37, fork 7 [(35, fork 0 [(27, fork 8 [(36, fork 9 [(24, leaf)])]), (36, fork 1 [(27, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0294 : recipe0294.Good 0 614761 := by decide +kernel

-- (13,295) K8813274279475
def recipe0295 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed064, seed066, seed155, seed157, seed228]
  tree := fork 2 [(31, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(14, fork 9 [(5, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0295 : recipe0295.Good 1 85667 := by decide +kernel

-- (13,296) K8845904645377
def recipe0296 : Recipe 14 where
  seeds := ![seed003, seed010, seed018, seed022, seed029, seed042, seed045, seed052, seed150, seed156, seed157, seed228, seed230, seed257]
  tree := fork 4 [(7, fork 8 [(56, fork 11 [(1, fork 0 [(31, fork 9 [(38, fork 10 [(30, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])]), (38, fork 1 [(31, fork 10 [(6, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])])])])]), (31, fork 9 [(38, fork 10 [(30, fork 11 [(25, fork 8 [(11, fork 2 [(54, fork 5 [(27, fork 12 [(52, fork 13 [(56, leaf)])])])]), (56, fork 12 [(7, fork 2 [(51, fork 3 [(54, fork 6 [(27, leaf)])]), (54, fork 5 [(51, fork 6 [(11, leaf)])])])])])])])]), (56, fork 12 [(1, fork 7 [(7, fork 0 [(25, fork 9 [(38, fork 10 [(24, fork 2 [(9, fork 5 [(51, fork 6 [(11, leaf)])]), (51, fork 3 [(9, fork 6 [(59, leaf)])])])])]), (38, fork 1 [(25, fork 10 [(14, fork 2 [(9, fork 5 [(51, fork 6 [(11, leaf)])]), (51, fork 3 [(9, fork 6 [(59, leaf)])])])])])])]), (7, fork 11 [(1, fork 0 [(31, fork 9 [(38, fork 10 [(30, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(11, leaf)])])])])]), (38, fork 1 [(31, fork 10 [(14, fork 2 [(51, fork 3 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(11, leaf)])])])])])])]), (59, fork 2 [(51, fork 3 [(11, fork 7 [(7, fork 11 [(1, fork 0 [(27, fork 9 [(38, fork 10 [(26, leaf)])]), (38, fork 1 [(27, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0296 : recipe0296.Good 0 188523 := by decide +kernel

-- (13,297) K8874578215443
def recipe0297 : Recipe 9 where
  seeds := ![seed009, seed022, seed064, seed068, seed156, seed157, seed199, seed210, seed266]
  tree := fork 0 [(17, fork 1 [(52, fork 2 [(25, fork 3 [(5, fork 4 [(36, fork 5 [(28, fork 6 [(27, fork 7 [(7, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0297 : recipe0297.Good 0 2704461 := by decide +kernel

-- (13,298) K8942206912825
def recipe0298 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed035, seed064, seed066, seed155, seed157, seed228]
  tree := fork 4 [(59, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(14, fork 9 [(5, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0298 : recipe0298.Good 1 347779 := by decide +kernel

-- (13,299) K9097044099591
def recipe0299 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed063, seed064, seed157, seed169, seed191, seed210]
  tree := fork 0 [(37, fork 1 [(40, fork 2 [(11, fork 3 [(53, fork 4 [(13, fork 5 [(8, fork 6 [(5, fork 7 [(62, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0299 : recipe0299.Good 1 1381901 := by decide +kernel

-- (13,300) K9509077582855
def recipe0300 : Recipe 9 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed156, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(49, fork 4 [(50, fork 5 [(32, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0300 : recipe0300.Good 1 857417 := by decide +kernel

-- (13,301) K9902056540851
def recipe0301 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed045, seed068, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(59, fork 5 [(61, fork 10 [(1, fork 6 [(32, fork 7 [(48, fork 9 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0301 : recipe0301.Good 0 675395 := by decide +kernel

-- (13,302) K9902184474915
def recipe0302 : Recipe 11 where
  seeds := ![seed007, seed009, seed035, seed063, seed064, seed156, seed157, seed168, seed169, seed189, seed191]
  tree := fork 2 [(11, fork 3 [(53, fork 4 [(13, fork 9 [(32, fork 0 [(37, fork 1 [(40, fork 6 [(8, fork 8 [(5, fork 10 [(62, leaf)])])])])]), (62, fork 0 [(26, fork 1 [(47, fork 5 [(8, fork 7 [(37, fork 8 [(28, leaf)])])])]), (37, fork 1 [(47, fork 5 [(32, fork 6 [(26, fork 8 [(5, leaf)])])])]), (47, fork 5 [(40, fork 6 [(26, fork 7 [(37, fork 8 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0302 : recipe0302.Good 1 1381961 := by decide +kernel

-- (13,303) K9904206123419
def recipe0303 : Recipe 10 where
  seeds := ![seed002, seed003, seed010, seed022, seed045, seed052, seed068, seed076, seed156, seed157]
  tree := fork 0 [(33, fork 3 [(9, fork 4 [(59, fork 5 [(7, fork 6 [(50, fork 7 [(49, fork 1 [(25, fork 8 [(38, fork 9 [(24, leaf)])]), (38, fork 2 [(25, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0303 : recipe0303.Good 0 676073 := by decide +kernel

-- (13,304) K9942875504851
def recipe0304 : Recipe 9 where
  seeds := ![seed010, seed016, seed024, seed031, seed034, seed035, seed040, seed044, seed064]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(46, fork 4 [(33, fork 5 [(59, fork 6 [(37, fork 7 [(42, fork 8 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0304 : recipe0304.Good 1 1933744 := by decide +kernel

-- (13,305) K12232072365363
def recipe0305 : Recipe 10 where
  seeds := ![seed009, seed010, seed040, seed062, seed063, seed064, seed066, seed088, seed090, seed157]
  tree := fork 1 [(31, fork 2 [(5, fork 7 [(51, fork 8 [(11, fork 9 [(8, fork 0 [(42, fork 3 [(49, fork 5 [(38, fork 6 [(43, leaf)])])]), (43, fork 3 [(33, fork 4 [(42, fork 5 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0305 : recipe0305.Good 1 603301 := by decide +kernel

-- (13,306) K12416768344385
def recipe0306 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed146, seed154, seed156, seed157]
  tree := fork 6 [(58, fork 7 [(63, fork 8 [(48, fork 3 [(11, fork 4 [(39, fork 5 [(43, fork 0 [(27, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 1 [(27, fork 10 [(14, leaf)])])])])]), (43, fork 2 [(11, fork 4 [(7, fork 0 [(19, fork 9 [(46, fork 10 [(30, leaf)])]), (46, fork 1 [(19, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0306 : recipe0306.Good 0 2640489 := by decide +kernel

-- (13,307) K13280995181333
def recipe0307 : Recipe 9 where
  seeds := ![seed009, seed016, seed019, seed022, seed031, seed040, seed059, seed090, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(33, fork 3 [(55, fork 4 [(30, fork 5 [(5, fork 6 [(51, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0307 : recipe0307.Good 2 1688772 := by decide +kernel

-- (13,308) K13537771717149
def recipe0308 : Recipe 9 where
  seeds := ![seed009, seed023, seed031, seed035, seed040, seed064, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(62, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0308 : recipe0308.Good 1 1901849 := by decide +kernel

-- (13,309) K14293652936971
def recipe0309 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed064, seed068, seed157, seed199, seed228, seed246, seed247]
  tree := fork 5 [(57, fork 6 [(5, fork 7 [(28, fork 8 [(58, fork 4 [(15, fork 10 [(1, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(23, leaf)])])])]), (47, fork 2 [(39, fork 3 [(23, fork 10 [(17, fork 11 [(15, leaf)])])])])])])]), (58, fork 7 [(30, fork 9 [(5, fork 4 [(15, fork 10 [(3, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(23, leaf)])])])]), (47, fork 2 [(39, fork 3 [(23, fork 10 [(19, fork 11 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0309 : recipe0309.Good 0 607767 := by decide +kernel

-- (13,310) K15556372856887
def recipe0310 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed023, seed064, seed068, seed156, seed157]
  tree := fork 0 [(35, fork 5 [(15, fork 6 [(57, fork 7 [(58, fork 8 [(32, fork 9 [(30, fork 1 [(19, fork 3 [(27, fork 4 [(23, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0310 : recipe0310.Good 0 608081 := by decide +kernel

def packetsFrom0292To0310 : List Packet :=
  [⟨8796161519155, 0, 607201, _, recipe0292, checked0292⟩,
   ⟨8811394945053, 0, 579079, _, recipe0293, checked0293⟩,
   ⟨8811663366929, 0, 614761, _, recipe0294, checked0294⟩,
   ⟨8813274279475, 1, 85667, _, recipe0295, checked0295⟩,
   ⟨8845904645377, 0, 188523, _, recipe0296, checked0296⟩,
   ⟨8874578215443, 0, 2704461, _, recipe0297, checked0297⟩,
   ⟨8942206912825, 1, 347779, _, recipe0298, checked0298⟩,
   ⟨9097044099591, 1, 1381901, _, recipe0299, checked0299⟩,
   ⟨9509077582855, 1, 857417, _, recipe0300, checked0300⟩,
   ⟨9902056540851, 0, 675395, _, recipe0301, checked0301⟩,
   ⟨9902184474915, 1, 1381961, _, recipe0302, checked0302⟩,
   ⟨9904206123419, 0, 676073, _, recipe0303, checked0303⟩,
   ⟨9942875504851, 1, 1933744, _, recipe0304, checked0304⟩,
   ⟨12232072365363, 1, 603301, _, recipe0305, checked0305⟩,
   ⟨12416768344385, 0, 2640489, _, recipe0306, checked0306⟩,
   ⟨13280995181333, 2, 1688772, _, recipe0307, checked0307⟩,
   ⟨13537771717149, 1, 1901849, _, recipe0308, checked0308⟩,
   ⟨14293652936971, 0, 607767, _, recipe0309, checked0309⟩,
   ⟨15556372856887, 0, 608081, _, recipe0310, checked0310⟩]

end QubitSettings.Seven.Census.Thirteen
