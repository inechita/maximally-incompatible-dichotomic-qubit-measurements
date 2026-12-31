import QubitMeasurements.Seven.ThirteenNext0240
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,260) K3337195557129
def recipe0260 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed037, seed040, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(62, fork 4 [(27, fork 5 [(33, fork 6 [(37, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0260 : recipe0260.Good 2 1901969 := by decide +kernel

-- (13,261) K3371554048605
def recipe0261 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed068, seed156, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(57, fork 6 [(58, fork 7 [(32, fork 8 [(30, fork 9 [(1, fork 1 [(19, fork 3 [(27, fork 4 [(23, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0261 : recipe0261.Good 0 608067 := by decide +kernel

-- (13,262) K3371560862363
def recipe0262 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed068, seed155, seed157, seed199, seed228, seed246]
  tree := fork 0 [(35, fork 6 [(48, fork 5 [(13, fork 7 [(12, fork 8 [(61, fork 10 [(1, fork 1 [(36, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])]), (61, fork 7 [(14, fork 9 [(13, fork 10 [(3, fork 1 [(36, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0262 : recipe0262.Good 0 544519 := by decide +kernel

-- (13,263) K3371734729025
def recipe0263 : Recipe 10 where
  seeds := ![seed009, seed022, seed035, seed040, seed063, seed064, seed089, seed090, seed157, seed166]
  tree := fork 1 [(55, fork 4 [(49, fork 5 [(50, fork 0 [(19, fork 2 [(27, fork 3 [(37, fork 6 [(3, fork 8 [(26, fork 9 [(47, leaf)])])])])]), (47, fork 2 [(59, fork 3 [(5, fork 6 [(35, fork 7 [(19, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0263 : recipe0263.Good 1 873733 := by decide +kernel

-- (13,264) K3646428023367
def recipe0264 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed011, seed013, seed023, seed040, seed134, seed140, seed155, seed157]
  tree := fork 0 [(34, fork 3 [(49, fork 6 [(61, fork 1 [(19, fork 4 [(50, fork 5 [(40, fork 7 [(23, fork 8 [(27, fork 10 [(2, leaf)])])])])]), (27, fork 7 [(59, fork 2 [(19, fork 4 [(50, fork 5 [(40, fork 10 [(2, leaf)])])]), (40, fork 4 [(9, fork 9 [(19, fork 10 [(8, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0264 : recipe0264.Good 1 794385 := by decide +kernel

-- (13,265) K4054466167253
def recipe0265 : Recipe 10 where
  seeds := ![seed010, seed022, seed024, seed040, seed062, seed063, seed064, seed090, seed157, seed208]
  tree := fork 3 [(5, fork 4 [(33, fork 6 [(50, fork 1 [(23, fork 2 [(31, fork 5 [(17, fork 7 [(19, fork 8 [(16, fork 9 [(55, leaf)])])])])]), (55, fork 0 [(23, fork 2 [(15, fork 5 [(46, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0265 : recipe0265.Good 1 610485 := by decide +kernel

-- (13,266) K4398050319643
def recipe0266 : Recipe 13 where
  seeds := ![seed003, seed010, seed022, seed040, seed052, seed064, seed090, seed156, seed157, seed210, seed228, seed246, seed248]
  tree := fork 2 [(8, fork 0 [(46, fork 1 [(24, fork 3 [(12, fork 4 [(55, fork 5 [(9, fork 6 [(11, fork 9 [(14, fork 12 [(1, leaf)])])])])])])])]), (9, fork 3 [(13, fork 4 [(55, fork 6 [(11, fork 9 [(57, fork 12 [(1, fork 0 [(25, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(25, fork 8 [(8, leaf)])])])])])])])]), (11, fork 3 [(60, fork 4 [(55, fork 5 [(9, fork 9 [(57, fork 12 [(1, fork 0 [(27, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(27, fork 8 [(8, leaf)])])])])]), (57, fork 10 [(9, fork 12 [(3, fork 0 [(27, fork 7 [(46, fork 8 [(26, leaf)])]), (46, fork 1 [(27, fork 8 [(14, leaf)])])])])])])])]), (55, fork 6 [(11, fork 3 [(60, fork 5 [(9, fork 9 [(57, fork 12 [(1, fork 0 [(31, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(31, fork 8 [(8, leaf)])])])])]), (57, fork 10 [(9, fork 12 [(7, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])]), (60, fork 11 [(11, fork 5 [(13, fork 9 [(57, fork 12 [(5, fork 0 [(31, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(31, fork 8 [(12, leaf)])])])])]), (57, fork 10 [(13, fork 12 [(7, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0266 : recipe0266.Good 1 606319 := by decide +kernel

-- (13,267) K4415497573659
def recipe0267 : Recipe 12 where
  seeds := ![seed009, seed018, seed022, seed023, seed042, seed045, seed150, seed156, seed157, seed228, seed229, seed283]
  tree := fork 7 [(38, fork 3 [(15, fork 0 [(47, fork 6 [(56, fork 8 [(30, fork 9 [(29, fork 1 [(51, fork 2 [(54, fork 5 [(59, leaf)])]), (54, fork 4 [(51, fork 5 [(52, leaf)])])])])])])]), (47, fork 9 [(17, fork 6 [(23, fork 4 [(19, fork 5 [(52, fork 8 [(22, fork 10 [(54, fork 11 [(56, leaf)])])])])]), (56, fork 8 [(30, fork 10 [(15, fork 1 [(19, fork 2 [(23, fork 5 [(59, leaf)])]), (23, fork 4 [(19, fork 5 [(52, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0267 : recipe0267.Good 0 189523 := by decide +kernel

-- (13,268) K4425161900087
def recipe0268 : Recipe 10 where
  seeds := ![seed007, seed009, seed032, seed035, seed040, seed063, seed064, seed157, seed164, seed228]
  tree := fork 0 [(39, fork 3 [(11, fork 9 [(1, fork 1 [(40, fork 2 [(51, fork 4 [(60, fork 5 [(42, fork 6 [(50, fork 7 [(30, leaf)])])])])]), (42, fork 2 [(49, fork 4 [(53, fork 6 [(34, fork 7 [(10, fork 8 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0268 : recipe0268.Good 1 865795 := by decide +kernel

-- (13,269) K4425177564419
def recipe0269 : Recipe 10 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed064, seed068, seed156, seed157, seed228]
  tree := fork 2 [(51, fork 3 [(39, fork 4 [(43, fork 5 [(57, fork 6 [(58, fork 9 [(1, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0269 : recipe0269.Good 0 615011 := by decide +kernel

-- (13,270) K4425192183047
def recipe0270 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed066, seed114, seed157, seed228]
  tree := fork 1 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 0 [(17, fork 2 [(46, fork 6 [(23, fork 7 [(1, fork 8 [(0, leaf)])])])]), (23, fork 2 [(46, fork 7 [(33, fork 8 [(30, fork 9 [(17, leaf)])])])]), (46, fork 6 [(23, fork 7 [(15, fork 8 [(14, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0270 : recipe0270.Good 1 885907 := by decide +kernel

-- (13,271) K4425445999875
def recipe0271 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed064, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(7, fork 5 [(61, fork 10 [(1, fork 6 [(32, fork 7 [(48, fork 9 [(14, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(42, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(30, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0271 : recipe0271.Good 1 85579 := by decide +kernel

-- (13,272) K4459269783591
def recipe0272 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed090, seed157, seed163, seed169]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(9, fork 3 [(13, fork 4 [(34, fork 5 [(3, fork 6 [(8, fork 7 [(48, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0272 : recipe0272.Good 2 794125 := by decide +kernel

-- (13,273) K4469049790007
def recipe0273 : Recipe 14 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed075, seed076, seed155, seed157, seed174, seed226, seed228, seed236]
  tree := fork 11 [(1, fork 9 [(12, fork 4 [(13, fork 6 [(33, fork 7 [(34, fork 8 [(48, fork 0 [(38, fork 1 [(44, fork 3 [(9, leaf)])]), (44, fork 2 [(38, fork 3 [(40, leaf)])])])]), (40, fork 0 [(44, fork 2 [(9, fork 8 [(41, fork 10 [(34, leaf)])])])])])]), (34, fork 5 [(13, fork 6 [(49, fork 8 [(48, fork 0 [(38, fork 1 [(46, fork 3 [(9, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])]), (46, fork 2 [(38, fork 3 [(40, fork 4 [(34, fork 5 [(44, fork 6 [(14, fork 8 [(6, fork 12 [(12, fork 13 [(49, leaf)])])]), (49, fork 8 [(48, fork 9 [(14, fork 12 [(1, leaf)])])])])])])])]), (48, fork 9 [(6, fork 12 [(1, fork 4 [(34, fork 5 [(50, fork 6 [(49, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])]), (50, fork 6 [(33, fork 7 [(34, fork 0 [(38, fork 1 [(44, fork 3 [(54, leaf)])]), (44, fork 2 [(38, fork 3 [(41, leaf)])])])])])])])]), (49, fork 4 [(34, fork 5 [(33, fork 8 [(48, fork 9 [(14, fork 12 [(1, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0273 : recipe0273.Good 0 548483 := by decide +kernel

-- (13,274) K4471197927737
def recipe0274 : Recipe 10 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed064, seed066, seed157, seed223, seed228]
  tree := fork 2 [(51, fork 5 [(34, fork 6 [(33, fork 7 [(14, fork 8 [(56, fork 9 [(5, fork 0 [(36, fork 1 [(46, fork 4 [(53, leaf)])]), (46, fork 3 [(36, fork 4 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0274 : recipe0274.Good 1 124547 := by decide +kernel

def packetsFrom0260To0274 : List Packet :=
  [⟨3337195557129, 2, 1901969, _, recipe0260, checked0260⟩,
   ⟨3371554048605, 0, 608067, _, recipe0261, checked0261⟩,
   ⟨3371560862363, 0, 544519, _, recipe0262, checked0262⟩,
   ⟨3371734729025, 1, 873733, _, recipe0263, checked0263⟩,
   ⟨3646428023367, 1, 794385, _, recipe0264, checked0264⟩,
   ⟨4054466167253, 1, 610485, _, recipe0265, checked0265⟩,
   ⟨4398050319643, 1, 606319, _, recipe0266, checked0266⟩,
   ⟨4415497573659, 0, 189523, _, recipe0267, checked0267⟩,
   ⟨4425161900087, 1, 865795, _, recipe0268, checked0268⟩,
   ⟨4425177564419, 0, 615011, _, recipe0269, checked0269⟩,
   ⟨4425192183047, 1, 885907, _, recipe0270, checked0270⟩,
   ⟨4425445999875, 1, 85579, _, recipe0271, checked0271⟩,
   ⟨4459269783591, 2, 794125, _, recipe0272, checked0272⟩,
   ⟨4469049790007, 0, 548483, _, recipe0273, checked0273⟩,
   ⟨4471197927737, 1, 124547, _, recipe0274, checked0274⟩]

end QubitSettings.Seven.Census.Thirteen
