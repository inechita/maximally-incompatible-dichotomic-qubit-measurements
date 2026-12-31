import QubitMeasurements.Seven.ThirteenNext0920
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,940) K720731263593414977
def recipe0940 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0940 : recipe0940.Good 1 644133 := by decide +kernel

-- (13,941) K720857421848776385
def recipe0941 : Recipe 11 where
  seeds := ![seed009, seed022, seed035, seed064, seed066, seed155, seed157, seed169, seed170, seed192, seed194]
  tree := fork 2 [(27, fork 3 [(29, fork 4 [(37, fork 0 [(17, fork 1 [(53, fork 6 [(24, fork 7 [(5, fork 9 [(48, fork 10 [(46, leaf)])])])])]), (46, fork 9 [(62, fork 1 [(10, fork 5 [(24, fork 7 [(12, fork 8 [(53, leaf)])])]), (53, fork 5 [(17, fork 6 [(10, fork 7 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0941 : recipe0941.Good 1 1395849 := by decide +kernel

-- (13,942) K720859687527907995
def recipe0942 : Recipe 10 where
  seeds := ![seed009, seed031, seed035, seed040, seed064, seed090, seed156, seed157, seed169, seed210]
  tree := fork 0 [(47, fork 1 [(62, fork 6 [(32, fork 7 [(24, fork 2 [(25, fork 3 [(29, fork 5 [(27, fork 8 [(59, fork 9 [(50, leaf)])])])]), (27, fork 3 [(53, fork 4 [(25, fork 8 [(59, fork 9 [(3, leaf)])])])]), (59, fork 3 [(5, fork 4 [(25, fork 5 [(27, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0942 : recipe0942.Good 1 1901645 := by decide +kernel

-- (13,943) K721000394817274075
def recipe0943 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0943 : recipe0943.Good 1 1934469 := by decide +kernel

-- (13,944) K721003650402520149
def recipe0944 : Recipe 11 where
  seeds := ![seed007, seed009, seed040, seed062, seed063, seed064, seed066, seed090, seed157, seed195, seed197]
  tree := fork 2 [(5, fork 7 [(11, fork 8 [(8, fork 0 [(38, fork 1 [(42, fork 3 [(49, fork 6 [(54, fork 9 [(34, fork 10 [(39, leaf)])])])])]), (39, fork 9 [(63, fork 1 [(42, fork 3 [(49, fork 5 [(38, fork 6 [(43, leaf)])])]), (43, fork 3 [(33, fork 4 [(42, fork 5 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0944 : recipe0944.Good 1 2692741 := by decide +kernel

-- (13,945) K721003650402585669
def recipe0945 : Recipe 10 where
  seeds := ![seed009, seed023, seed040, seed062, seed063, seed064, seed066, seed090, seed157, seed195]
  tree := fork 1 [(15, fork 2 [(5, fork 7 [(27, fork 8 [(24, fork 9 [(63, fork 0 [(17, fork 3 [(49, fork 5 [(38, fork 6 [(23, leaf)])])]), (23, fork 3 [(33, fork 4 [(17, fork 5 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0945 : recipe0945.Good 1 2692245 := by decide +kernel

-- (13,946) K721561145747439835
def recipe0946 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(47, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0946 : recipe0946.Good 1 1938437 := by decide +kernel

-- (13,947) K725923964936915039
def recipe0947 : Recipe 15 where
  seeds := ![seed003, seed010, seed018, seed022, seed042, seed045, seed052, seed092, seed096, seed156, seed157, seed228, seed230, seed246, seed248]
  tree := fork 9 [(14, fork 0 [(46, fork 1 [(24, fork 6 [(28, fork 8 [(30, fork 14 [(1, fork 2 [(9, fork 4 [(13, fork 5 [(11, leaf)])]), (13, fork 3 [(9, fork 5 [(59, leaf)])])])])]), (30, fork 12 [(28, fork 14 [(3, fork 2 [(9, fork 4 [(51, fork 5 [(11, leaf)])]), (51, fork 3 [(9, fork 5 [(26, leaf)])])])])])]), (26, fork 2 [(51, fork 3 [(11, fork 6 [(30, fork 11 [(24, fork 12 [(59, fork 14 [(3, leaf)])])])])])]), (28, fork 7 [(24, fork 8 [(30, fork 14 [(1, fork 2 [(9, fork 4 [(13, fork 5 [(53, leaf)])]), (13, fork 3 [(9, fork 5 [(59, leaf)])])])])]), (30, fork 13 [(24, fork 14 [(7, fork 2 [(13, fork 3 [(55, fork 5 [(59, leaf)])]), (55, fork 4 [(13, fork 5 [(53, leaf)])])])])]), (59, fork 2 [(13, fork 3 [(53, fork 8 [(30, fork 13 [(24, fork 14 [(5, leaf)])])])])])]), (30, fork 11 [(24, fork 12 [(28, fork 14 [(3, fork 2 [(51, fork 3 [(55, fork 5 [(26, leaf)])]), (55, fork 4 [(51, fork 5 [(11, leaf)])])])])]), (28, fork 13 [(24, fork 14 [(7, fork 2 [(51, fork 3 [(55, fork 5 [(59, leaf)])]), (55, fork 4 [(51, fork 5 [(53, leaf)])])])])])])])]), (46, fork 10 [(14, fork 1 [(25, fork 6 [(29, fork 8 [(31, fork 14 [(1, fork 2 [(9, fork 4 [(13, fork 5 [(11, leaf)])]), (13, fork 3 [(9, fork 5 [(59, leaf)])])])])]), (31, fork 12 [(29, fork 14 [(3, fork 2 [(9, fork 4 [(51, fork 5 [(11, leaf)])]), (51, fork 3 [(9, fork 5 [(27, leaf)])])])])])]), (27, fork 2 [(51, fork 3 [(11, fork 6 [(31, fork 11 [(25, fork 12 [(59, fork 14 [(3, leaf)])])])])])]), (29, fork 7 [(25, fork 8 [(31, fork 14 [(1, fork 2 [(9, fork 4 [(13, fork 5 [(53, leaf)])]), (13, fork 3 [(9, fork 5 [(59, leaf)])])])])]), (31, fork 13 [(25, fork 14 [(7, fork 2 [(13, fork 3 [(55, fork 5 [(59, leaf)])]), (55, fork 4 [(13, fork 5 [(53, leaf)])])])])]), (59, fork 2 [(13, fork 3 [(53, fork 8 [(31, fork 13 [(25, fork 14 [(5, leaf)])])])])])]), (31, fork 11 [(25, fork 12 [(29, fork 14 [(3, fork 2 [(51, fork 3 [(55, fork 5 [(27, leaf)])]), (55, fork 4 [(51, fork 5 [(11, leaf)])])])])]), (29, fork 13 [(25, fork 14 [(7, fork 2 [(51, fork 3 [(55, fork 5 [(59, leaf)])]), (55, fork 4 [(51, fork 5 [(53, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0947 : recipe0947.Good 0 155759 := by decide +kernel

-- (13,948) K758856537258459399
def recipe0948 : Recipe 9 where
  seeds := ![seed009, seed040, seed063, seed064, seed089, seed090, seed155, seed157, seed195]
  tree := fork 0 [(40, fork 1 [(5, fork 2 [(49, fork 3 [(9, fork 4 [(35, fork 5 [(27, fork 6 [(48, fork 7 [(8, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0948 : recipe0948.Good 1 2694405 := by decide +kernel

-- (13,949) K864691128606655933
def recipe0949 : Recipe 12 where
  seeds := ![seed003, seed010, seed012, seed022, seed024, seed068, seed070, seed154, seed156, seed157, seed228, seed237]
  tree := fork 6 [(35, fork 3 [(22, fork 0 [(19, fork 2 [(48, fork 4 [(30, fork 5 [(18, fork 8 [(6, fork 10 [(16, fork 11 [(55, leaf)])])])])])])]), (55, fork 5 [(45, fork 10 [(1, fork 0 [(19, fork 8 [(44, fork 2 [(15, fork 7 [(48, fork 9 [(30, leaf)])]), (48, fork 4 [(15, fork 9 [(22, leaf)])])])]), (44, fork 1 [(19, fork 2 [(15, fork 7 [(48, fork 9 [(14, leaf)])]), (48, fork 4 [(15, fork 9 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0949 : recipe0949.Good 0 543091 := by decide +kernel

-- (13,950) K864691152245237027
def recipe0950 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed044, seed063, seed064, seed113]
  tree := fork 0 [(47, fork 1 [(26, fork 2 [(56, fork 3 [(59, fork 4 [(37, fork 5 [(35, fork 6 [(14, fork 7 [(50, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0950 : recipe0950.Good 1 890146 := by decide +kernel

-- (13,951) K864692234409250467
def recipe0951 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed064, seed156, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(32, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0951 : recipe0951.Good 1 869713 := by decide +kernel

-- (13,952) K864694434510406741
def recipe0952 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed023, seed035, seed040, seed064, seed153, seed157, seed166, seed177]
  tree := fork 0 [(35, fork 2 [(23, fork 8 [(30, fork 1 [(27, fork 3 [(11, fork 5 [(52, fork 6 [(54, fork 7 [(59, fork 10 [(39, leaf)])])])])]), (39, fork 3 [(15, fork 4 [(27, fork 5 [(60, fork 6 [(50, fork 7 [(63, leaf)])])])])])])])]), (39, fork 2 [(19, fork 3 [(15, fork 4 [(27, fork 5 [(37, fork 6 [(50, fork 7 [(63, fork 8 [(26, fork 9 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0952 : recipe0952.Good 1 2950929 := by decide +kernel

-- (13,953) K864726312944927571
def recipe0953 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed157, seed164, seed169, seed228]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(11, fork 3 [(53, fork 4 [(34, fork 5 [(10, fork 6 [(51, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0953 : recipe0953.Good 1 893963 := by decide +kernel

-- (13,954) K864836899796418581
def recipe0954 : Recipe 9 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed153, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(49, fork 4 [(50, fork 5 [(63, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0954 : recipe0954.Good 1 2954505 := by decide +kernel

-- (13,955) K864972899818340451
def recipe0955 : Recipe 10 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed040, seed131, seed135, seed156, seed157]
  tree := fork 0 [(33, fork 3 [(50, fork 4 [(43, fork 5 [(61, fork 6 [(56, fork 7 [(59, fork 1 [(25, fork 8 [(34, fork 9 [(16, leaf)])]), (34, fork 2 [(25, fork 9 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0955 : recipe0955.Good 1 844001 := by decide +kernel

-- (13,956) K865535563069980755
def recipe0956 : Recipe 10 where
  seeds := ![seed009, seed022, seed023, seed035, seed037, seed040, seed064, seed066, seed157, seed166]
  tree := fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 0 [(17, fork 4 [(35, fork 5 [(60, fork 6 [(34, fork 7 [(19, fork 8 [(24, leaf)])])])])]), (19, fork 4 [(33, fork 5 [(37, fork 6 [(50, fork 8 [(26, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0956 : recipe0956.Good 1 869777 := by decide +kernel

-- (13,957) K866243656053511185
def recipe0957 : Recipe 11 where
  seeds := ![seed009, seed010, seed035, seed040, seed044, seed063, seed064, seed089, seed090, seed157, seed166]
  tree := fork 5 [(49, fork 6 [(50, fork 0 [(19, fork 2 [(27, fork 3 [(37, fork 4 [(31, fork 7 [(3, fork 9 [(26, fork 10 [(47, leaf)])])])])])]), (47, fork 2 [(59, fork 9 [(8, fork 1 [(19, fork 3 [(37, fork 4 [(31, fork 7 [(3, leaf)])])]), (31, fork 3 [(5, fork 7 [(35, fork 8 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0957 : recipe0957.Good 1 857381 := by decide +kernel

-- (13,958) K866947326382838807
def recipe0958 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed022, seed024, seed027, seed052, seed054, seed068, seed146, seed156, seed157]
  tree := fork 0 [(33, fork 8 [(58, fork 3 [(11, fork 6 [(54, fork 7 [(14, fork 1 [(46, fork 2 [(24, fork 5 [(15, fork 9 [(0, leaf)])])])]), (15, fork 9 [(63, fork 1 [(25, fork 10 [(46, fork 11 [(24, leaf)])]), (46, fork 2 [(25, fork 11 [(14, leaf)])])])])])]), (54, fork 4 [(11, fork 7 [(6, fork 1 [(46, fork 2 [(16, fork 5 [(7, fork 9 [(0, leaf)])])])]), (7, fork 9 [(63, fork 1 [(17, fork 10 [(46, fork 11 [(16, leaf)])]), (46, fork 2 [(17, fork 11 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0958 : recipe0958.Good 0 2638073 := by decide +kernel

def packetsFrom0940To0958 : List Packet :=
  [⟨720731263593414977, 1, 644133, _, recipe0940, checked0940⟩,
   ⟨720857421848776385, 1, 1395849, _, recipe0941, checked0941⟩,
   ⟨720859687527907995, 1, 1901645, _, recipe0942, checked0942⟩,
   ⟨721000394817274075, 1, 1934469, _, recipe0943, checked0943⟩,
   ⟨721003650402520149, 1, 2692741, _, recipe0944, checked0944⟩,
   ⟨721003650402585669, 1, 2692245, _, recipe0945, checked0945⟩,
   ⟨721561145747439835, 1, 1938437, _, recipe0946, checked0946⟩,
   ⟨725923964936915039, 0, 155759, _, recipe0947, checked0947⟩,
   ⟨758856537258459399, 1, 2694405, _, recipe0948, checked0948⟩,
   ⟨864691128606655933, 0, 543091, _, recipe0949, checked0949⟩,
   ⟨864691152245237027, 1, 890146, _, recipe0950, checked0950⟩,
   ⟨864692234409250467, 1, 869713, _, recipe0951, checked0951⟩,
   ⟨864694434510406741, 1, 2950929, _, recipe0952, checked0952⟩,
   ⟨864726312944927571, 1, 893963, _, recipe0953, checked0953⟩,
   ⟨864836899796418581, 1, 2954505, _, recipe0954, checked0954⟩,
   ⟨864972899818340451, 1, 844001, _, recipe0955, checked0955⟩,
   ⟨865535563069980755, 1, 869777, _, recipe0956, checked0956⟩,
   ⟨866243656053511185, 1, 857381, _, recipe0957, checked0957⟩,
   ⟨866947326382838807, 0, 2638073, _, recipe0958, checked0958⟩]

end QubitSettings.Seven.Census.Thirteen
