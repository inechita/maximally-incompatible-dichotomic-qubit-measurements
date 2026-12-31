import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1040) K2449976895429685477
def recipe1040 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed035, seed040, seed064, seed066, seed157]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(55, fork 3 [(15, fork 4 [(59, fork 5 [(5, fork 6 [(34, fork 7 [(33, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1040 : recipe1040.Good 1 902289 := by decide +kernel

-- (13,1041) K2450239672268587239
def recipe1041 : Recipe 12 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed023, seed051, seed053, seed068, seed071, seed157]
  tree := fork 11 [(0, fork 0 [(33, fork 1 [(35, fork 9 [(61, fork 2 [(19, fork 4 [(27, fork 5 [(23, fork 6 [(40, fork 8 [(7, leaf)])]), (40, fork 7 [(23, fork 8 [(15, leaf)])])])]), (27, fork 3 [(19, fork 5 [(11, fork 7 [(55, fork 8 [(15, leaf)])]), (55, fork 6 [(11, fork 8 [(7, leaf)])])])])])])]), (35, fork 9 [(34, fork 10 [(33, fork 2 [(17, fork 4 [(25, fork 5 [(23, fork 6 [(40, fork 8 [(7, leaf)])]), (40, fork 7 [(23, fork 8 [(15, leaf)])])])]), (25, fork 3 [(17, fork 5 [(11, fork 7 [(55, fork 8 [(15, leaf)])]), (55, fork 6 [(11, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1041 : recipe1041.Good 0 542617 := by decide +kernel

-- (13,1042) K2450239680856301799
def recipe1042 : Recipe 10 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed063, seed064, seed079, seed157, seed169]
  tree := fork 3 [(11, fork 6 [(50, fork 0 [(26, fork 1 [(47, fork 2 [(8, fork 4 [(37, fork 5 [(10, fork 7 [(39, fork 9 [(30, leaf)])])])])])]), (37, fork 1 [(47, fork 2 [(60, fork 5 [(53, fork 7 [(39, fork 8 [(26, fork 9 [(5, leaf)])])])])])]), (39, fork 1 [(47, fork 2 [(56, fork 4 [(37, fork 5 [(49, fork 8 [(26, fork 9 [(7, leaf)])])])])])]), (47, fork 2 [(40, fork 4 [(37, fork 5 [(42, fork 7 [(39, fork 8 [(26, fork 9 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1042 : recipe1042.Good 1 890377 := by decide +kernel

-- (13,1043) K2450239685153292519
def recipe1043 : Recipe 10 where
  seeds := ![seed007, seed009, seed032, seed035, seed040, seed063, seed064, seed157, seed164, seed169]
  tree := fork 0 [(39, fork 3 [(11, fork 9 [(7, fork 1 [(40, fork 2 [(51, fork 4 [(60, fork 5 [(42, fork 6 [(50, fork 7 [(8, leaf)])])])])]), (42, fork 2 [(49, fork 4 [(53, fork 6 [(34, fork 7 [(10, fork 8 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1043 : recipe1043.Good 1 865801 := by decide +kernel

-- (13,1044) K2452210045153378385
def recipe1044 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed045, seed047, seed149, seed155, seed157, seed228, seed273]
  tree := fork 5 [(56, fork 6 [(54, fork 7 [(14, fork 8 [(13, fork 9 [(63, fork 0 [(34, fork 1 [(38, fork 2 [(40, fork 3 [(53, leaf)])])]), (38, fork 2 [(44, fork 3 [(36, fork 4 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1044 : recipe1044.Good 0 2264835 := by decide +kernel

-- (13,1045) K2485986994327584999
def recipe1045 : Recipe 10 where
  seeds := ![seed010, seed016, seed022, seed035, seed040, seed044, seed063, seed064, seed089, seed090]
  tree := fork 1 [(56, fork 2 [(55, fork 3 [(59, fork 6 [(49, fork 7 [(50, fork 0 [(26, fork 4 [(37, fork 5 [(31, fork 8 [(3, leaf)])])]), (31, fork 4 [(5, fork 8 [(35, fork 9 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1045 : recipe1045.Good 1 905508 := by decide +kernel

-- (13,1046) K2486586232449400839
def recipe1046 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed037, seed040, seed064, seed066, seed153, seed157, seed166]
  tree := fork 1 [(56, fork 2 [(27, fork 7 [(63, fork 0 [(19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 8 [(26, fork 9 [(46, leaf)])])])])]), (46, fork 3 [(35, fork 4 [(53, fork 5 [(34, fork 6 [(19, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1046 : recipe1046.Good 1 2983297 := by decide +kernel

-- (13,1047) K2567051787601314733
def recipe1047 : Recipe 13 where
  seeds := ![seed000, seed001, seed002, seed003, seed010, seed024, seed040, seed044, seed064, seed065, seed072, seed074, seed082]
  tree := fork 1 [(33, fork 6 [(37, fork 9 [(39, fork 10 [(63, fork 3 [(19, fork 5 [(26, fork 7 [(16, fork 8 [(18, fork 12 [(40, leaf)])])])]), (40, fork 4 [(19, fork 5 [(14, fork 7 [(43, fork 8 [(41, leaf)])])])])])])])]), (40, fork 0 [(33, fork 4 [(19, fork 5 [(14, fork 6 [(44, fork 7 [(43, fork 8 [(41, fork 9 [(46, fork 10 [(63, leaf)])])])])])])])]), (41, fork 4 [(18, fork 5 [(14, fork 9 [(54, fork 0 [(33, fork 3 [(40, fork 6 [(37, fork 7 [(43, fork 10 [(63, leaf)])])])]), (37, fork 3 [(44, fork 7 [(52, fork 10 [(45, fork 11 [(33, leaf)])])])])])])])]), (43, fork 4 [(16, fork 5 [(14, fork 6 [(52, fork 10 [(63, fork 0 [(33, fork 3 [(40, fork 8 [(41, fork 9 [(39, leaf)])])]), (39, fork 2 [(33, fork 3 [(46, fork 8 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1047 : recipe1047.Good 1 2687984 := by decide +kernel

-- (13,1048) K2738188573726552421
def recipe1048 : Recipe 10 where
  seeds := ![seed031, seed032, seed035, seed040, seed063, seed064, seed135, seed156, seed157, seed169]
  tree := fork 0 [(62, fork 2 [(11, fork 5 [(50, fork 8 [(26, fork 9 [(23, fork 1 [(49, fork 3 [(53, fork 6 [(51, fork 7 [(42, leaf)])])]), (51, fork 3 [(37, fork 4 [(49, fork 7 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1048 : recipe1048.Good 1 1912905 := by decide +kernel

-- (13,1049) K2738189673020007285
def recipe1049 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed136, seed157, seed164, seed166, seed228]
  tree := fork 1 [(56, fork 9 [(1, fork 2 [(11, fork 0 [(42, fork 3 [(53, fork 4 [(34, fork 5 [(35, fork 6 [(10, fork 7 [(27, leaf)])])])])])]), (27, fork 0 [(19, fork 3 [(37, fork 4 [(50, fork 5 [(51, fork 6 [(26, fork 8 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1049 : recipe1049.Good 1 894211 := by decide +kernel

-- (13,1050) K2882303761652265495
def recipe1050 : Recipe 12 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed089, seed090, seed134, seed155, seed157, seed163, seed166]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(49, fork 4 [(50, fork 5 [(3, fork 7 [(48, fork 9 [(26, fork 11 [(40, leaf)])])])])])])])]), (40, fork 9 [(8, fork 1 [(9, fork 2 [(13, fork 8 [(50, fork 3 [(34, fork 6 [(3, fork 7 [(35, fork 10 [(49, leaf)])])]), (49, fork 5 [(34, fork 6 [(27, fork 7 [(59, leaf)])])])])])]), (27, fork 2 [(37, fork 3 [(49, fork 4 [(9, fork 5 [(3, fork 7 [(59, fork 8 [(19, leaf)])])])])])]), (59, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 5 [(35, fork 6 [(27, fork 8 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1050 : recipe1050.Good 1 859397 := by decide +kernel

-- (13,1051) K2882315878158828051
def recipe1051 : Recipe 10 where
  seeds := ![seed009, seed022, seed068, seed076, seed156, seed157, seed199, seed228, seed246, seed248]
  tree := fork 0 [(47, fork 1 [(54, fork 3 [(49, fork 4 [(38, fork 9 [(7, fork 2 [(13, fork 5 [(28, fork 6 [(50, fork 8 [(25, leaf)])])]), (50, fork 5 [(30, fork 7 [(13, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1051 : recipe1051.Good 0 545871 := by decide +kernel

-- (13,1052) K2882338945942028343
def recipe1052 : Recipe 10 where
  seeds := ![seed009, seed016, seed018, seed022, seed023, seed035, seed040, seed050, seed064, seed066]
  tree := fork 0 [(17, fork 1 [(56, fork 5 [(59, fork 8 [(34, fork 9 [(33, fork 2 [(51, fork 3 [(55, fork 4 [(15, fork 6 [(5, leaf)])])]), (55, fork 4 [(10, fork 6 [(53, fork 7 [(51, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1052 : recipe1052.Good 1 910480 := by decide +kernel

-- (13,1053) K2882338946057769495
def recipe1053 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed040, seed062, seed063, seed064, seed066, seed090, seed157]
  tree := fork 1 [(15, fork 2 [(59, fork 3 [(5, fork 8 [(3, fork 9 [(24, fork 0 [(17, fork 4 [(49, fork 6 [(34, fork 7 [(23, leaf)])])]), (23, fork 4 [(33, fork 5 [(17, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1053 : recipe1053.Good 1 857237 := by decide +kernel

-- (13,1054) K2882339014778945559
def recipe1054 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed064, seed066, seed157, seed228]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(36, fork 5 [(38, fork 6 [(33, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1054 : recipe1054.Good 1 640163 := by decide +kernel

-- (13,1055) K2882341226517757959
def recipe1055 : Recipe 10 where
  seeds := ![seed009, seed022, seed040, seed063, seed064, seed089, seed090, seed157, seed210, seed217]
  tree := fork 0 [(47, fork 5 [(35, fork 6 [(27, fork 7 [(24, fork 1 [(9, fork 2 [(13, fork 3 [(25, fork 8 [(50, fork 9 [(55, leaf)])])])]), (55, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1055 : recipe1055.Good 1 611597 := by decide +kernel

-- (13,1056) K2882866788914171415
def recipe1056 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed090, seed155, seed157, seed163, seed169, seed210]
  tree := fork 0 [(40, fork 7 [(8, fork 3 [(34, fork 1 [(9, fork 2 [(13, fork 5 [(3, fork 6 [(50, fork 8 [(49, fork 9 [(7, leaf)])])])])])]), (49, fork 6 [(48, fork 1 [(9, fork 2 [(13, fork 5 [(27, fork 9 [(59, fork 10 [(34, leaf)])])])]), (27, fork 2 [(60, fork 4 [(9, fork 9 [(59, fork 10 [(3, leaf)])])])]), (59, fork 2 [(5, fork 4 [(9, fork 5 [(27, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1056 : recipe1056.Good 1 859149 := by decide +kernel

-- (13,1057) K2882875533871415319
def recipe1057 : Recipe 12 where
  seeds := ![seed005, seed010, seed016, seed022, seed031, seed040, seed044, seed046, seed057, seed063, seed089, seed090]
  tree := fork 1 [(27, fork 6 [(31, fork 3 [(41, fork 5 [(45, fork 7 [(55, fork 0 [(56, fork 4 [(62, fork 9 [(57, fork 10 [(3, leaf)])])]), (57, fork 4 [(46, fork 8 [(56, fork 10 [(2, leaf)])])])])])]), (55, fork 2 [(41, fork 5 [(37, fork 0 [(48, fork 4 [(62, fork 9 [(49, fork 10 [(3, leaf)])])]), (49, fork 4 [(46, fork 8 [(48, fork 10 [(2, leaf)])])])])])])])]), (31, fork 11 [(27, fork 3 [(41, fork 5 [(13, fork 7 [(55, fork 0 [(56, fork 4 [(62, fork 9 [(57, fork 10 [(35, leaf)])])]), (57, fork 4 [(46, fork 8 [(56, fork 10 [(34, leaf)])])])])])]), (55, fork 2 [(41, fork 5 [(5, fork 0 [(48, fork 4 [(62, fork 9 [(49, fork 10 [(35, leaf)])])]), (49, fork 4 [(46, fork 8 [(48, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1057 : recipe1057.Good 2 1677604 := by decide +kernel

-- (13,1058) K2882875533871480839
def recipe1058 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed062, seed063, seed064, seed066, seed090, seed153, seed157, seed195]
  tree := fork 2 [(5, fork 9 [(24, fork 0 [(40, fork 3 [(33, fork 4 [(46, fork 5 [(50, fork 1 [(54, fork 7 [(3, fork 8 [(63, leaf)])])]), (54, fork 7 [(27, fork 8 [(59, fork 10 [(50, leaf)])])])])])]), (46, fork 3 [(49, fork 6 [(40, fork 5 [(34, fork 1 [(38, fork 7 [(3, fork 8 [(63, leaf)])])]), (38, fork 7 [(27, fork 8 [(59, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1058 : recipe1058.Good 1 2954373 := by decide +kernel

def packetsFrom1040To1058 : List Packet :=
  [⟨2449976895429685477, 1, 902289, _, recipe1040, checked1040⟩,
   ⟨2450239672268587239, 0, 542617, _, recipe1041, checked1041⟩,
   ⟨2450239680856301799, 1, 890377, _, recipe1042, checked1042⟩,
   ⟨2450239685153292519, 1, 865801, _, recipe1043, checked1043⟩,
   ⟨2452210045153378385, 0, 2264835, _, recipe1044, checked1044⟩,
   ⟨2485986994327584999, 1, 905508, _, recipe1045, checked1045⟩,
   ⟨2486586232449400839, 1, 2983297, _, recipe1046, checked1046⟩,
   ⟨2567051787601314733, 1, 2687984, _, recipe1047, checked1047⟩,
   ⟨2738188573726552421, 1, 1912905, _, recipe1048, checked1048⟩,
   ⟨2738189673020007285, 1, 894211, _, recipe1049, checked1049⟩,
   ⟨2882303761652265495, 1, 859397, _, recipe1050, checked1050⟩,
   ⟨2882315878158828051, 0, 545871, _, recipe1051, checked1051⟩,
   ⟨2882338945942028343, 1, 910480, _, recipe1052, checked1052⟩,
   ⟨2882338946057769495, 1, 857237, _, recipe1053, checked1053⟩,
   ⟨2882339014778945559, 1, 640163, _, recipe1054, checked1054⟩,
   ⟨2882341226517757959, 1, 611597, _, recipe1055, checked1055⟩,
   ⟨2882866788914171415, 1, 859149, _, recipe1056, checked1056⟩,
   ⟨2882875533871415319, 2, 1677604, _, recipe1057, checked1057⟩,
   ⟨2882875533871480839, 1, 2954373, _, recipe1058, checked1058⟩]

end QubitSettings.Seven.Census.Thirteen
