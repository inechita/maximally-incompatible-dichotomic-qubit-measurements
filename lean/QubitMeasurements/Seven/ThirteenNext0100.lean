import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,100) K189264889131
def recipe0100 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed035, seed040, seed064, seed153, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(55, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(63, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0100 : recipe0100.Good 1 2999553 := by decide +kernel

-- (13,101) K189266986251
def recipe0101 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed040, seed064, seed090, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(15, fork 3 [(30, fork 4 [(59, fork 5 [(5, fork 6 [(50, fork 7 [(26, fork 8 [(32, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0101 : recipe0101.Good 1 1934420 := by decide +kernel

-- (13,102) K197652395527
def recipe0102 : Recipe 12 where
  seeds := ![seed003, seed010, seed024, seed040, seed044, seed054, seed064, seed072, seed082, seed089, seed090, seed097]
  tree := fork 7 [(63, fork 0 [(19, fork 2 [(26, fork 3 [(37, fork 4 [(16, fork 5 [(7, fork 6 [(18, fork 8 [(46, fork 9 [(3, leaf)])])])])])])]), (46, fork 2 [(8, fork 6 [(54, fork 1 [(16, fork 9 [(43, fork 3 [(4, fork 10 [(37, fork 11 [(7, leaf)])]), (37, fork 5 [(4, fork 11 [(19, leaf)])])])]), (19, fork 3 [(37, fork 4 [(16, fork 5 [(7, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0102 : recipe0102.Good 1 2687356 := by decide +kernel

-- (13,103) K197837985063
def recipe0103 : Recipe 11 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed068, seed071, seed155, seed157, seed228]
  tree := fork 8 [(48, fork 9 [(14, fork 10 [(1, fork 0 [(33, fork 1 [(35, fork 6 [(61, fork 2 [(36, fork 3 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])]), (35, fork 6 [(34, fork 7 [(33, fork 2 [(38, fork 3 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(38, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0103 : recipe0103.Good 0 544643 := by decide +kernel

-- (13,104) K197854040583
def recipe0104 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0104 : recipe0104.Good 1 886041 := by decide +kernel

-- (13,105) K212617694883
def recipe0105 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed040, seed046, seed134, seed155, seed157, seed161]
  tree := fork 6 [(49, fork 7 [(59, fork 9 [(14, fork 0 [(34, fork 5 [(13, fork 8 [(50, fork 1 [(27, fork 2 [(46, fork 4 [(9, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])]), (46, fork 3 [(27, fork 4 [(40, fork 5 [(44, fork 8 [(19, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0105 : recipe0105.Good 1 810753 := by decide +kernel

-- (13,106) K212752597131
def recipe0106 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed068, seed146, seed156, seed157, seed228]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(57, fork 5 [(58, fork 6 [(63, fork 9 [(1, fork 0 [(19, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(19, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0106 : recipe0106.Good 0 2703971 := by decide +kernel

-- (13,107) K212769055239
def recipe0107 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed035, seed063, seed064, seed157, seed169, seed228, seed244]
  tree := fork 0 [(35, fork 2 [(40, fork 3 [(11, fork 5 [(50, fork 1 [(26, fork 4 [(10, fork 7 [(30, fork 8 [(8, fork 9 [(37, leaf)])])])]), (37, fork 4 [(53, fork 6 [(26, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0107 : recipe0107.Good 1 333579 := by decide +kernel

-- (13,108) K214816396311
def recipe0108 : Recipe 11 where
  seeds := ![seed005, seed009, seed016, seed035, seed040, seed063, seed064, seed090, seed155, seed157, seed163]
  tree := fork 7 [(3, fork 3 [(9, fork 0 [(56, fork 1 [(40, fork 4 [(13, fork 5 [(34, fork 8 [(50, fork 9 [(8, fork 10 [(59, leaf)])])])])])])]), (59, fork 4 [(5, fork 0 [(48, fork 1 [(47, fork 2 [(56, fork 5 [(49, fork 6 [(50, fork 9 [(30, leaf)])])])])]), (49, fork 1 [(46, fork 2 [(56, fork 6 [(34, fork 8 [(48, fork 9 [(14, leaf)])])])])]), (56, fork 1 [(40, fork 5 [(49, fork 6 [(9, fork 8 [(48, fork 9 [(8, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0108 : recipe0108.Good 1 891909 := by decide +kernel

-- (13,109) K214833041439
def recipe0109 : Recipe 11 where
  seeds := ![seed009, seed023, seed035, seed040, seed062, seed063, seed064, seed066, seed156, seed157, seed165]
  tree := fork 1 [(15, fork 9 [(24, fork 2 [(25, fork 0 [(17, fork 3 [(29, fork 4 [(49, fork 7 [(50, fork 8 [(34, fork 10 [(59, leaf)])])])])])]), (59, fork 3 [(60, fork 8 [(32, fork 0 [(17, fork 4 [(49, fork 6 [(25, fork 7 [(23, leaf)])])]), (23, fork 4 [(33, fork 5 [(17, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0109 : recipe0109.Good 1 857297 := by decide +kernel

-- (13,110) K214834085919
def recipe0110 : Recipe 12 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed023, seed035, seed040, seed050, seed064, seed066, seed083]
  tree := fork 6 [(59, fork 9 [(34, fork 0 [(17, fork 3 [(39, fork 10 [(33, fork 2 [(51, fork 4 [(55, fork 5 [(15, fork 7 [(60, leaf)])])]), (55, fork 5 [(42, fork 7 [(21, fork 8 [(51, leaf)])])])])]), (55, fork 5 [(42, fork 7 [(21, fork 8 [(51, fork 10 [(23, fork 11 [(39, leaf)])])])])])]), (39, fork 1 [(17, fork 10 [(33, fork 2 [(51, fork 4 [(55, fork 5 [(15, fork 7 [(60, leaf)])])]), (55, fork 5 [(10, fork 7 [(53, fork 8 [(51, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0110 : recipe0110.Good 1 878224 := by decide +kernel

-- (13,111) K223455749655
def recipe0111 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed040, seed134, seed155, seed157, seed161, seed228]
  tree := fork 6 [(59, fork 8 [(14, fork 10 [(1, fork 0 [(34, fork 5 [(61, fork 7 [(50, fork 1 [(27, fork 2 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])]), (46, fork 3 [(27, fork 4 [(40, fork 5 [(44, fork 7 [(19, fork 9 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0111 : recipe0111.Good 1 806659 := by decide +kernel

def packetsFrom0100To0111 : List Packet :=
  [⟨189264889131, 1, 2999553, _, recipe0100, checked0100⟩,
   ⟨189266986251, 1, 1934420, _, recipe0101, checked0101⟩,
   ⟨197652395527, 1, 2687356, _, recipe0102, checked0102⟩,
   ⟨197837985063, 0, 544643, _, recipe0103, checked0103⟩,
   ⟨197854040583, 1, 886041, _, recipe0104, checked0104⟩,
   ⟨212617694883, 1, 810753, _, recipe0105, checked0105⟩,
   ⟨212752597131, 0, 2703971, _, recipe0106, checked0106⟩,
   ⟨212769055239, 1, 333579, _, recipe0107, checked0107⟩,
   ⟨214816396311, 1, 891909, _, recipe0108, checked0108⟩,
   ⟨214833041439, 1, 857297, _, recipe0109, checked0109⟩,
   ⟨214834085919, 1, 878224, _, recipe0110, checked0110⟩,
   ⟨223455749655, 1, 806659, _, recipe0111, checked0111⟩]

end QubitSettings.Seven.Census.Thirteen
