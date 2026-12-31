import QubitMeasurements.Seven.ThirteenNext0959
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,979) K1161928910305232283
def recipe0979 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed035, seed063, seed064, seed107, seed113, seed157, seed228, seed233]
  tree := fork 0 [(37, fork 3 [(52, fork 5 [(50, fork 1 [(23, fork 4 [(53, fork 6 [(31, fork 8 [(30, fork 9 [(5, fork 10 [(40, leaf)])])])])]), (40, fork 6 [(56, fork 2 [(23, fork 4 [(53, fork 8 [(30, fork 9 [(5, leaf)])])]), (30, fork 4 [(14, fork 7 [(23, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0979 : recipe0979.Good 1 366115 := by decide +kernel

-- (13,980) K1172061803025076763
def recipe0980 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(56, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0980 : recipe0980.Good 1 890373 := by decide +kernel

-- (13,981) K1297898709799473243
def recipe0981 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed068, seed155, seed157, seed199, seed228, seed246]
  tree := fork 4 [(57, fork 6 [(48, fork 5 [(5, fork 7 [(12, fork 8 [(58, fork 10 [(1, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])])]), (58, fork 7 [(14, fork 9 [(5, fork 10 [(3, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0981 : recipe0981.Good 0 609799 := by decide +kernel

-- (13,982) K1301540292327967563
def recipe0982 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed147, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(7, fork 5 [(63, fork 10 [(29, fork 6 [(34, fork 7 [(50, fork 9 [(14, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(42, leaf)])])])])]), (50, fork 8 [(34, fork 9 [(30, fork 0 [(19, fork 2 [(27, fork 3 [(43, leaf)])]), (27, fork 1 [(19, fork 3 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0982 : recipe0982.Good 1 2117195 := by decide +kernel

-- (13,983) K1945572631210234653
def recipe0983 : Recipe 9 where
  seeds := ![seed007, seed009, seed010, seed045, seed068, seed155, seed157, seed228, seed230]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(31, fork 3 [(11, fork 4 [(61, fork 5 [(54, fork 6 [(14, fork 7 [(9, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0983 : recipe0983.Good 0 658987 := by decide +kernel

-- (13,984) K2017613732641244475
def recipe0984 : Recipe 10 where
  seeds := ![seed009, seed022, seed045, seed047, seed154, seed155, seed156, seed157, seed228, seed246]
  tree := fork 1 [(55, fork 2 [(37, fork 3 [(35, fork 8 [(13, fork 9 [(3, fork 0 [(44, fork 4 [(38, fork 5 [(45, fork 7 [(14, leaf)])])]), (45, fork 4 [(50, fork 6 [(44, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0984 : recipe0984.Good 0 150855 := by decide +kernel

-- (13,985) K2018738532986454075
def recipe0985 : Recipe 11 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed052, seed063, seed090, seed095, seed113, seed127]
  tree := fork 0 [(47, fork 6 [(14, fork 3 [(8, fork 4 [(12, fork 8 [(56, fork 5 [(30, fork 7 [(26, fork 9 [(24, fork 10 [(55, leaf)])])]), (55, fork 1 [(30, fork 7 [(11, fork 9 [(1, leaf)])])])])])]), (11, fork 1 [(26, fork 2 [(8, fork 4 [(37, fork 5 [(55, fork 8 [(3, fork 9 [(1, leaf)])])])])])]), (55, fork 1 [(30, fork 2 [(8, fork 4 [(4, fork 7 [(11, fork 8 [(7, fork 9 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0985 : recipe0985.Good 2 627758 := by decide +kernel

-- (13,986) K2305843021024883287
def recipe0986 : Recipe 11 where
  seeds := ![seed010, seed016, seed022, seed035, seed040, seed052, seed063, seed064, seed085, seed090, seed095]
  tree := fork 7 [(50, fork 3 [(11, fork 0 [(26, fork 1 [(8, fork 4 [(37, fork 5 [(55, fork 6 [(10, fork 8 [(59, fork 10 [(3, leaf)])])])])])])]), (59, fork 6 [(49, fork 0 [(24, fork 2 [(8, fork 4 [(12, fork 5 [(31, fork 9 [(26, fork 10 [(56, leaf)])])])])]), (26, fork 1 [(24, fork 2 [(11, fork 4 [(37, fork 5 [(31, fork 10 [(3, leaf)])])])])]), (31, fork 1 [(24, fork 2 [(55, fork 4 [(5, fork 9 [(26, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0986 : recipe0986.Good 1 905260 := by decide +kernel

-- (13,987) K2305843021563842615
def recipe0987 : Recipe 12 where
  seeds := ![seed009, seed022, seed064, seed066, seed068, seed156, seed157, seed199, seed227, seed228, seed246, seed259]
  tree := fork 2 [(25, fork 0 [(17, fork 1 [(55, fork 3 [(57, fork 4 [(29, fork 5 [(38, fork 6 [(28, fork 7 [(27, fork 8 [(1, leaf)])])])])])])])]), (29, fork 6 [(28, fork 7 [(58, fork 8 [(5, fork 1 [(21, fork 3 [(47, fork 5 [(46, fork 10 [(17, fork 11 [(55, leaf)])])])]), (55, fork 0 [(21, fork 3 [(57, fork 5 [(38, fork 10 [(25, leaf)])])])])])])])]), (38, fork 0 [(46, fork 1 [(55, fork 3 [(57, fork 8 [(36, fork 4 [(29, fork 6 [(28, fork 7 [(58, fork 10 [(25, leaf)])])]), (58, fork 6 [(14, fork 9 [(29, fork 10 [(27, leaf)])])])])])])])]), (57, fork 0 [(47, fork 1 [(55, fork 5 [(38, fork 8 [(33, fork 4 [(29, fork 6 [(28, fork 7 [(58, fork 10 [(25, leaf)])])]), (58, fork 6 [(30, fork 9 [(29, fork 10 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0987 : recipe0987.Good 0 607431 := by decide +kernel

-- (13,988) K2305843021569458183
def recipe0988 : Recipe 13 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed051, seed053, seed068, seed076, seed157, seed178, seed228, seed241]
  tree := fork 7 [(50, fork 0 [(19, fork 11 [(1, fork 2 [(27, fork 8 [(49, fork 9 [(30, fork 3 [(41, fork 5 [(54, fork 6 [(15, leaf)])]), (54, fork 4 [(41, fork 6 [(7, leaf)])])])])]), (54, fork 4 [(41, fork 6 [(7, fork 8 [(23, fork 9 [(22, fork 10 [(27, leaf)])])])])])])]), (27, fork 9 [(30, fork 1 [(19, fork 8 [(49, fork 11 [(1, fork 3 [(41, fork 5 [(54, fork 6 [(15, leaf)])]), (54, fork 4 [(41, fork 6 [(7, leaf)])])])])]), (41, fork 5 [(54, fork 6 [(15, fork 8 [(11, fork 11 [(9, fork 12 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0988 : recipe0988.Good 0 546331 := by decide +kernel

-- (13,989) K2305843021617364999
def recipe0989 : Recipe 11 where
  seeds := ![seed009, seed022, seed063, seed064, seed068, seed076, seed154, seed155, seed156, seed157, seed199]
  tree := fork 10 [(27, fork 0 [(44, fork 6 [(36, fork 7 [(47, fork 9 [(12, fork 1 [(9, fork 2 [(57, fork 4 [(13, fork 5 [(55, leaf)])])]), (55, fork 2 [(49, fork 3 [(9, fork 4 [(5, leaf)])])])])])])]), (47, fork 6 [(48, fork 8 [(44, fork 9 [(28, fork 1 [(9, fork 2 [(57, fork 4 [(13, fork 5 [(55, leaf)])])]), (55, fork 2 [(49, fork 3 [(9, fork 4 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0989 : recipe0989.Good 0 613445 := by decide +kernel

-- (13,990) K2305843021679297543
def recipe0990 : Recipe 13 where
  seeds := ![seed009, seed023, seed032, seed035, seed040, seed050, seed063, seed064, seed088, seed090, seed157, seed164, seed207]
  tree := fork 2 [(49, fork 7 [(34, fork 3 [(11, fork 0 [(42, fork 4 [(53, fork 5 [(15, fork 8 [(3, fork 10 [(10, fork 11 [(59, leaf)])])])])])]), (59, fork 10 [(30, fork 0 [(21, fork 1 [(42, fork 5 [(5, fork 8 [(23, fork 9 [(53, leaf)])])])]), (23, fork 1 [(42, fork 4 [(21, fork 5 [(51, fork 9 [(3, leaf)])])])]), (42, fork 4 [(21, fork 5 [(15, fork 8 [(23, fork 9 [(11, leaf)])])])])])])])]), (51, fork 0 [(23, fork 1 [(15, fork 3 [(59, fork 4 [(5, fork 6 [(49, fork 7 [(50, fork 9 [(3, fork 10 [(30, leaf)])])])])])])])]), (59, fork 7 [(54, fork 6 [(21, fork 1 [(43, fork 5 [(5, fork 8 [(23, fork 9 [(52, fork 10 [(20, fork 12 [(49, leaf)])])])])])]), (49, fork 10 [(30, fork 0 [(21, fork 1 [(43, fork 5 [(5, fork 8 [(23, fork 9 [(52, leaf)])])])]), (23, fork 1 [(43, fork 4 [(21, fork 5 [(51, fork 9 [(3, leaf)])])])]), (43, fork 4 [(21, fork 5 [(15, fork 8 [(23, fork 9 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0990 : recipe0990.Good 1 865301 := by decide +kernel

-- (13,991) K2305843052487770119
def recipe0991 : Recipe 10 where
  seeds := ![seed009, seed016, seed031, seed040, seed059, seed090, seed095, seed100, seed156, seed157]
  tree := fork 3 [(5, fork 4 [(51, fork 6 [(7, fork 0 [(16, fork 1 [(24, fork 2 [(30, fork 5 [(26, fork 7 [(43, fork 8 [(0, leaf)])])])])]), (43, fork 1 [(25, fork 2 [(54, fork 5 [(11, fork 8 [(34, fork 9 [(16, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0991 : recipe0991.Good 2 1655885 := by decide +kernel

-- (13,992) K2305843215943016531
def recipe0992 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed068, seed071, seed152, seed157, seed199, seed200]
  tree := fork 7 [(56, fork 8 [(4, fork 2 [(29, fork 6 [(13, fork 9 [(34, fork 10 [(31, fork 0 [(38, fork 1 [(46, fork 4 [(54, leaf)])]), (46, fork 3 [(38, fork 4 [(43, leaf)])])])])])]), (31, fork 5 [(29, fork 6 [(33, fork 9 [(3, fork 0 [(38, fork 1 [(46, fork 4 [(54, leaf)])]), (46, fork 3 [(38, fork 4 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0992 : recipe0992.Good 0 575141 := by decide +kernel

-- (13,993) K2305843593883026855
def recipe0993 : Recipe 9 where
  seeds := ![seed009, seed022, seed035, seed037, seed064, seed066, seed157, seed228, seed234]
  tree := fork 0 [(46, fork 1 [(53, fork 2 [(36, fork 3 [(35, fork 4 [(34, fork 5 [(37, fork 6 [(14, fork 7 [(5, fork 8 [(56, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0993 : recipe0993.Good 1 378243 := by decide +kernel

-- (13,994) K2305844108773950215
def recipe0994 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed064, seed065, seed068, seed070, seed156, seed157]
  tree := fork 4 [(15, fork 2 [(37, fork 3 [(55, fork 5 [(45, fork 6 [(39, fork 8 [(58, fork 0 [(19, fork 9 [(44, fork 10 [(16, leaf)])]), (44, fork 1 [(19, fork 10 [(4, leaf)])])])])])])]), (39, fork 3 [(55, fork 5 [(57, fork 7 [(37, fork 8 [(35, fork 0 [(19, fork 9 [(44, fork 10 [(16, leaf)])]), (44, fork 1 [(19, fork 10 [(4, leaf)])])])])])])]), (55, fork 5 [(41, fork 6 [(39, fork 7 [(37, fork 8 [(43, fork 0 [(19, fork 9 [(44, fork 10 [(16, leaf)])]), (44, fork 1 [(19, fork 10 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0994 : recipe0994.Good 0 607089 := by decide +kernel

def packetsFrom0979To0994 : List Packet :=
  [⟨1161928910305232283, 1, 366115, _, recipe0979, checked0979⟩,
   ⟨1172061803025076763, 1, 890373, _, recipe0980, checked0980⟩,
   ⟨1297898709799473243, 0, 609799, _, recipe0981, checked0981⟩,
   ⟨1301540292327967563, 1, 2117195, _, recipe0982, checked0982⟩,
   ⟨1945572631210234653, 0, 658987, _, recipe0983, checked0983⟩,
   ⟨2017613732641244475, 0, 150855, _, recipe0984, checked0984⟩,
   ⟨2018738532986454075, 2, 627758, _, recipe0985, checked0985⟩,
   ⟨2305843021024883287, 1, 905260, _, recipe0986, checked0986⟩,
   ⟨2305843021563842615, 0, 607431, _, recipe0987, checked0987⟩,
   ⟨2305843021569458183, 0, 546331, _, recipe0988, checked0988⟩,
   ⟨2305843021617364999, 0, 613445, _, recipe0989, checked0989⟩,
   ⟨2305843021679297543, 1, 865301, _, recipe0990, checked0990⟩,
   ⟨2305843052487770119, 2, 1655885, _, recipe0991, checked0991⟩,
   ⟨2305843215943016531, 0, 575141, _, recipe0992, checked0992⟩,
   ⟨2305843593883026855, 1, 378243, _, recipe0993, checked0993⟩,
   ⟨2305844108773950215, 0, 607089, _, recipe0994, checked0994⟩]

end QubitSettings.Seven.Census.Thirteen
