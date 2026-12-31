import QubitMeasurements.Seven.ThirteenNext0340
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,360) K71360898793479
def recipe0360 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed051, seed053, seed068, seed071, seed157, seed199]
  tree := fork 7 [(29, fork 8 [(33, fork 9 [(28, fork 10 [(3, fork 0 [(17, fork 2 [(25, fork 3 [(23, fork 4 [(43, fork 6 [(7, leaf)])]), (43, fork 5 [(23, fork 6 [(15, leaf)])])])]), (25, fork 1 [(17, fork 3 [(9, fork 5 [(55, fork 6 [(15, leaf)])]), (55, fork 4 [(9, fork 6 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0360 : recipe0360.Good 0 542365 := by decide +kernel

-- (13,361) K71474712039491
def recipe0361 : Recipe 11 where
  seeds := ![seed009, seed023, seed035, seed062, seed063, seed064, seed066, seed157, seed169, seed190, seed193]
  tree := fork 2 [(27, fork 7 [(24, fork 8 [(5, fork 0 [(17, fork 1 [(15, fork 3 [(53, fork 5 [(29, fork 6 [(19, fork 9 [(62, leaf)])])])])]), (19, fork 3 [(37, fork 1 [(13, fork 4 [(29, fork 9 [(50, fork 10 [(15, leaf)])])]), (15, fork 4 [(17, fork 5 [(13, fork 9 [(62, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0361 : recipe0361.Good 1 1381529 := by decide +kernel

-- (13,362) K71953671192865
def recipe0362 : Recipe 11 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed053, seed064, seed156, seed157, seed168, seed169]
  tree := fork 4 [(60, fork 6 [(50, fork 1 [(19, fork 8 [(26, fork 10 [(23, fork 3 [(11, fork 5 [(15, fork 7 [(42, fork 9 [(27, leaf)])])]), (27, fork 2 [(11, fork 5 [(39, fork 7 [(32, leaf)])])])])])]), (23, fork 0 [(19, fork 8 [(30, fork 3 [(11, fork 5 [(15, fork 7 [(42, fork 9 [(59, leaf)])])]), (59, fork 2 [(11, fork 5 [(7, fork 7 [(32, leaf)])])])])])]), (42, fork 0 [(19, fork 3 [(11, fork 5 [(15, fork 8 [(10, fork 9 [(32, fork 10 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0362 : recipe0362.Good 1 853593 := by decide +kernel

-- (13,363) K75872749109363
def recipe0363 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed066, seed155, seed157, seed223, seed228]
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(48, fork 7 [(14, fork 8 [(56, fork 9 [(5, fork 0 [(36, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(36, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0363 : recipe0363.Good 1 118403 := by decide +kernel

-- (13,364) K75904975503627
def recipe0364 : Recipe 9 where
  seeds := ![seed018, seed022, seed040, seed135, seed136, seed156, seed157, seed228, seed280]
  tree := fork 0 [(50, fork 1 [(11, fork 2 [(61, fork 3 [(27, fork 4 [(35, fork 5 [(34, fork 6 [(26, fork 7 [(25, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0364 : recipe0364.Good 1 811339 := by decide +kernel

-- (13,365) K77056015598099
def recipe0365 : Recipe 9 where
  seeds := ![seed006, seed007, seed009, seed023, seed031, seed038, seed040, seed063, seed157]
  tree := fork 0 [(35, fork 1 [(27, fork 2 [(23, fork 3 [(11, fork 4 [(54, fork 5 [(51, fork 6 [(5, fork 7 [(57, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0365 : recipe0365.Good 2 1595153 := by decide +kernel

-- (13,366) K79224967942167
def recipe0366 : Recipe 13 where
  seeds := ![seed009, seed018, seed022, seed068, seed154, seed155, seed156, seed157, seed196, seed199, seed228, seed246, seed261]
  tree := fork 0 [(43, fork 1 [(55, fork 4 [(52, fork 3 [(29, fork 6 [(46, fork 7 [(28, fork 8 [(47, fork 9 [(53, fork 11 [(25, leaf)])])])])]), (53, fork 11 [(11, fork 6 [(14, fork 8 [(30, fork 10 [(28, fork 12 [(46, leaf)])])]), (46, fork 7 [(14, fork 8 [(47, fork 10 [(29, leaf)])])])])])])])]), (46, fork 4 [(38, fork 1 [(12, fork 2 [(55, fork 3 [(29, fork 5 [(28, fork 8 [(51, fork 9 [(14, fork 11 [(25, leaf)])])])])])]), (51, fork 2 [(55, fork 5 [(47, fork 3 [(29, fork 7 [(12, fork 9 [(61, fork 11 [(25, leaf)])])]), (61, fork 7 [(14, fork 10 [(29, fork 11 [(27, leaf)])])])])])]), (55, fork 5 [(43, fork 8 [(51, fork 3 [(29, fork 7 [(12, fork 9 [(53, fork 11 [(25, leaf)])])]), (53, fork 7 [(14, fork 10 [(29, fork 11 [(11, leaf)])])])])])])])]), (47, fork 1 [(51, fork 2 [(43, fork 4 [(48, fork 6 [(46, fork 3 [(29, fork 7 [(28, fork 9 [(61, fork 11 [(25, leaf)])])]), (61, fork 7 [(30, fork 10 [(29, fork 11 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0366 : recipe0366.Good 0 552007 := by decide +kernel

-- (13,367) K88175746024531
def recipe0367 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed013, seed023, seed040, seed130, seed134, seed140, seed155, seed157]
  tree := fork 0 [(34, fork 5 [(61, fork 6 [(56, fork 1 [(19, fork 3 [(50, fork 4 [(40, fork 7 [(23, fork 8 [(27, fork 10 [(2, leaf)])])])])]), (27, fork 7 [(59, fork 2 [(19, fork 3 [(50, fork 4 [(40, fork 10 [(2, leaf)])])]), (40, fork 3 [(15, fork 9 [(19, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0367 : recipe0367.Good 1 823057 := by decide +kernel

-- (13,368) K90159954400071
def recipe0368 : Recipe 10 where
  seeds := ![seed009, seed022, seed040, seed064, seed089, seed090, seed156, seed157, seed228, seed246]
  tree := fork 0 [(47, fork 1 [(55, fork 3 [(57, fork 4 [(35, fork 6 [(32, fork 7 [(30, fork 2 [(5, fork 5 [(37, fork 9 [(1, leaf)])]), (37, fork 8 [(5, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0368 : recipe0368.Good 1 607559 := by decide +kernel

-- (13,369) K105553150235463
def recipe0369 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed154, seed156, seed157, seed228, seed242]
  tree := fork 7 [(48, fork 3 [(11, fork 4 [(39, fork 5 [(30, fork 0 [(27, fork 6 [(26, fork 8 [(14, fork 10 [(24, fork 11 [(43, leaf)])])])])]), (43, fork 6 [(61, fork 10 [(1, fork 0 [(27, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(27, fork 9 [(14, leaf)])])])])])])]), (43, fork 2 [(11, fork 4 [(7, fork 6 [(61, fork 10 [(1, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0369 : recipe0369.Good 0 543339 := by decide +kernel

-- (13,370) K105828028133703
def recipe0370 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed068, seed154, seed155, seed156, seed157, seed199]
  tree := fork 4 [(57, fork 5 [(5, fork 10 [(3, fork 6 [(32, fork 7 [(48, fork 9 [(12, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(28, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0370 : recipe0370.Good 0 609861 := by decide +kernel

-- (13,371) K106944686072583
def recipe0371 : Recipe 11 where
  seeds := ![seed010, seed022, seed024, seed040, seed044, seed063, seed064, seed089, seed090, seed157, seed208]
  tree := fork 6 [(50, fork 1 [(23, fork 2 [(31, fork 3 [(5, fork 5 [(17, fork 7 [(35, fork 8 [(19, fork 9 [(16, fork 10 [(55, leaf)])])])])])])]), (55, fork 2 [(15, fork 5 [(49, fork 9 [(0, fork 0 [(19, fork 3 [(44, fork 4 [(23, fork 7 [(3, leaf)])])]), (23, fork 3 [(5, fork 7 [(35, fork 8 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0371 : recipe0371.Good 1 610613 := by decide +kernel

-- (13,372) K123145302730023
def recipe0372 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed068, seed150, seed152, seed156, seed157, seed227, seed228]
  tree := fork 5 [(61, fork 3 [(38, fork 4 [(54, fork 6 [(46, fork 7 [(39, fork 9 [(6, fork 0 [(31, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(31, fork 11 [(1, leaf)])])])])])])]), (39, fork 4 [(54, fork 6 [(56, fork 8 [(6, fork 1 [(38, fork 0 [(30, fork 10 [(33, fork 11 [(28, leaf)])]), (33, fork 2 [(30, fork 11 [(1, leaf)])])])]), (38, fork 9 [(6, fork 0 [(31, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(31, fork 11 [(1, leaf)])])])])])])]), (54, fork 6 [(43, fork 7 [(39, fork 8 [(6, fork 1 [(38, fork 0 [(22, fork 10 [(33, fork 11 [(20, leaf)])]), (33, fork 2 [(22, fork 11 [(1, leaf)])])])]), (38, fork 9 [(6, fork 0 [(31, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(31, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0372 : recipe0372.Good 0 574179 := by decide +kernel

-- (13,373) K125344359518535
def recipe0373 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed064, seed066, seed083, seed090, seed157]
  tree := fork 3 [(59, fork 5 [(34, fork 8 [(3, fork 9 [(0, fork 0 [(17, fork 2 [(42, fork 4 [(21, fork 6 [(23, fork 7 [(39, leaf)])])])]), (39, fork 1 [(17, fork 2 [(15, fork 4 [(5, fork 6 [(33, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0373 : recipe0373.Good 1 853653 := by decide +kernel

-- (13,374) K140747152418563
def recipe0374 : Recipe 13 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed076, seed154, seed155, seed156, seed157, seed174, seed226, seed228]
  tree := fork 4 [(13, fork 11 [(1, fork 6 [(32, fork 9 [(12, fork 5 [(40, fork 0 [(44, fork 2 [(9, fork 7 [(41, fork 10 [(61, leaf)])])])]), (61, fork 7 [(50, fork 0 [(39, fork 1 [(44, fork 3 [(9, leaf)])]), (44, fork 2 [(39, fork 3 [(40, leaf)])])])])])]), (50, fork 5 [(61, fork 8 [(32, fork 9 [(30, fork 0 [(39, fork 1 [(45, fork 3 [(9, leaf)])]), (45, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])]), (45, fork 2 [(39, fork 3 [(41, fork 5 [(61, fork 6 [(50, fork 8 [(44, fork 9 [(30, fork 11 [(47, fork 12 [(13, leaf)])])])])])])])]), (50, fork 5 [(61, fork 8 [(32, fork 9 [(30, fork 11 [(48, fork 12 [(13, fork 0 [(39, fork 1 [(45, fork 3 [(54, leaf)])]), (45, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])]), (61, fork 11 [(49, fork 12 [(13, fork 6 [(32, fork 7 [(50, fork 9 [(14, fork 0 [(39, fork 1 [(44, fork 3 [(55, leaf)])]), (44, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (50, fork 8 [(32, fork 9 [(30, fork 0 [(39, fork 1 [(45, fork 3 [(55, leaf)])]), (45, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0374 : recipe0374.Good 0 548419 := by decide +kernel

-- (13,375) K140747168908519
def recipe0375 : Recipe 12 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed070, seed076, seed156, seed157, seed198, seed199, seed213]
  tree := fork 2 [(9, fork 6 [(49, fork 4 [(13, fork 9 [(35, fork 3 [(7, fork 10 [(45, fork 0 [(25, fork 7 [(44, fork 8 [(28, leaf)])]), (44, fork 1 [(25, fork 8 [(12, leaf)])])])]), (28, fork 0 [(25, fork 7 [(12, fork 10 [(24, fork 11 [(7, leaf)])])])])])]), (45, fork 3 [(7, fork 5 [(13, fork 9 [(3, fork 0 [(27, fork 7 [(44, fork 8 [(24, leaf)])]), (44, fork 1 [(27, fork 8 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0375 : recipe0375.Good 0 545133 := by decide +kernel

def packetsFrom0360To0375 : List Packet :=
  [⟨71360898793479, 0, 542365, _, recipe0360, checked0360⟩,
   ⟨71474712039491, 1, 1381529, _, recipe0361, checked0361⟩,
   ⟨71953671192865, 1, 853593, _, recipe0362, checked0362⟩,
   ⟨75872749109363, 1, 118403, _, recipe0363, checked0363⟩,
   ⟨75904975503627, 1, 811339, _, recipe0364, checked0364⟩,
   ⟨77056015598099, 2, 1595153, _, recipe0365, checked0365⟩,
   ⟨79224967942167, 0, 552007, _, recipe0366, checked0366⟩,
   ⟨88175746024531, 1, 823057, _, recipe0367, checked0367⟩,
   ⟨90159954400071, 1, 607559, _, recipe0368, checked0368⟩,
   ⟨105553150235463, 0, 543339, _, recipe0369, checked0369⟩,
   ⟨105828028133703, 0, 609861, _, recipe0370, checked0370⟩,
   ⟨106944686072583, 1, 610613, _, recipe0371, checked0371⟩,
   ⟨123145302730023, 0, 574179, _, recipe0372, checked0372⟩,
   ⟨125344359518535, 1, 853653, _, recipe0373, checked0373⟩,
   ⟨140747152418563, 0, 548419, _, recipe0374, checked0374⟩,
   ⟨140747168908519, 0, 545133, _, recipe0375, checked0375⟩]

end QubitSettings.Seven.Census.Thirteen
