import QubitMeasurements.Seven.ThirteenNext0520
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,540) K1125931313804099
def recipe0540 : Recipe 9 where
  seeds := ![seed003, seed010, seed016, seed031, seed035, seed040, seed064, seed090, seed095]
  tree := fork 0 [(42, fork 1 [(16, fork 2 [(8, fork 3 [(62, fork 4 [(59, fork 5 [(5, fork 6 [(50, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0540 : recipe0540.Good 1 1933420 := by decide +kernel

-- (13,541) K1125960053175351
def recipe0541 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed157, seed166, seed169, seed228]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(26, fork 6 [(35, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0541 : recipe0541.Good 2 853275 := by decide +kernel

-- (13,542) K1127291484644199
def recipe0542 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed068, seed071, seed147, seed156, seed157]
  tree := fork 4 [(7, fork 5 [(29, fork 6 [(33, fork 7 [(63, fork 8 [(32, fork 9 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0542 : recipe0542.Good 0 2639561 := by decide +kernel

-- (13,543) K1128125774966807
def recipe0543 : Recipe 9 where
  seeds := ![seed010, seed015, seed022, seed031, seed040, seed046, seed052, seed063, seed090]
  tree := fork 0 [(24, fork 1 [(51, fork 2 [(9, fork 3 [(62, fork 4 [(13, fork 5 [(48, fork 6 [(7, fork 7 [(57, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0543 : recipe0543.Good 2 1628204 := by decide +kernel

-- (13,544) K1128126311575575
def recipe0544 : Recipe 9 where
  seeds := ![seed009, seed010, seed015, seed016, seed022, seed040, seed044, seed063, seed113]
  tree := fork 0 [(47, fork 1 [(26, fork 2 [(51, fork 3 [(56, fork 4 [(54, fork 5 [(37, fork 6 [(35, fork 7 [(6, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0544 : recipe0544.Good 2 644386 := by decide +kernel

-- (13,545) K1129215625081105
def recipe0545 : Recipe 9 where
  seeds := ![seed010, seed022, seed035, seed040, seed062, seed063, seed064, seed090, seed157]
  tree := fork 0 [(31, fork 1 [(55, fork 2 [(59, fork 3 [(5, fork 4 [(33, fork 5 [(46, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0545 : recipe0545.Good 1 872613 := by decide +kernel

-- (13,546) K1134713180858941
def recipe0546 : Recipe 13 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed042, seed045, seed150, seed152, seed156, seed157, seed228, seed256]
  tree := fork 8 [(30, fork 0 [(31, fork 9 [(6, fork 3 [(39, fork 7 [(56, fork 11 [(1, fork 2 [(22, fork 5 [(51, fork 6 [(52, leaf)])]), (51, fork 4 [(22, fork 6 [(59, leaf)])])])])]), (52, fork 2 [(22, fork 5 [(59, fork 7 [(43, fork 11 [(20, fork 12 [(39, leaf)])])])])])])])]), (39, fork 7 [(56, fork 11 [(1, fork 0 [(31, fork 9 [(38, fork 10 [(30, fork 2 [(51, fork 4 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])]), (38, fork 1 [(31, fork 10 [(6, fork 2 [(51, fork 4 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])])])])]), (56, fork 3 [(39, fork 11 [(1, fork 0 [(31, fork 9 [(46, fork 10 [(30, fork 2 [(41, fork 5 [(51, fork 6 [(43, leaf)])]), (51, fork 4 [(41, fork 6 [(59, leaf)])])])])]), (46, fork 1 [(31, fork 10 [(6, fork 2 [(41, fork 5 [(51, fork 6 [(43, leaf)])]), (51, fork 4 [(41, fork 6 [(59, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0546 : recipe0546.Good 0 189027 := by decide +kernel

-- (13,547) K1134713181125127
def recipe0547 : Recipe 11 where
  seeds := ![seed003, seed010, seed018, seed022, seed064, seed068, seed070, seed156, seed157, seed198, seed199]
  tree := fork 2 [(51, fork 3 [(52, fork 4 [(57, fork 5 [(5, fork 9 [(35, fork 10 [(37, fork 0 [(31, fork 7 [(36, fork 8 [(28, leaf)])]), (36, fork 1 [(31, fork 8 [(4, leaf)])])])])]), (37, fork 6 [(5, fork 9 [(3, fork 0 [(27, fork 7 [(36, fork 8 [(30, leaf)])]), (36, fork 1 [(27, fork 8 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0547 : recipe0547.Good 0 614757 := by decide +kernel

-- (13,548) K1134739219292695
def recipe0548 : Recipe 9 where
  seeds := ![seed009, seed010, seed015, seed016, seed022, seed040, seed063, seed090, seed113]
  tree := fork 0 [(47, fork 1 [(30, fork 2 [(51, fork 3 [(56, fork 4 [(54, fork 5 [(4, fork 6 [(6, fork 7 [(3, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0548 : recipe0548.Good 2 644134 := by decide +kernel

-- (13,549) K1139094047762971
def recipe0549 : Recipe 10 where
  seeds := ![seed003, seed010, seed018, seed022, seed064, seed068, seed070, seed150, seed156, seed157]
  tree := fork 2 [(51, fork 3 [(52, fork 4 [(57, fork 5 [(37, fork 6 [(35, fork 7 [(56, fork 0 [(27, fork 8 [(36, fork 9 [(30, leaf)])]), (36, fork 1 [(27, fork 9 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0549 : recipe0549.Good 0 647521 := by decide +kernel

-- (13,550) K1143560946950683
def recipe0550 : Recipe 10 where
  seeds := ![seed009, seed010, seed022, seed040, seed046, seed063, seed076, seed090, seed113, seed124]
  tree := fork 1 [(30, fork 3 [(12, fork 5 [(6, fork 7 [(3, fork 0 [(41, fork 4 [(54, fork 6 [(8, fork 8 [(9, fork 9 [(47, leaf)])])])]), (47, fork 2 [(41, fork 4 [(48, fork 6 [(58, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0550 : recipe0550.Good 2 695334 := by decide +kernel

-- (13,551) K1196358879293459
def recipe0551 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed064, seed066, seed157, seed164]
  tree := fork 0 [(42, fork 1 [(31, fork 2 [(56, fork 3 [(11, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(10, fork 8 [(51, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0551 : recipe0551.Good 1 894113 := by decide +kernel

-- (13,552) K1197368165147943
def recipe0552 : Recipe 9 where
  seeds := ![seed022, seed045, seed154, seed156, seed157, seed227, seed228, seed246, seed289]
  tree := fork 0 [(23, fork 1 [(58, fork 2 [(50, fork 3 [(46, fork 4 [(30, fork 5 [(45, fork 6 [(29, fork 7 [(19, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0552 : recipe0552.Good 0 2246855 := by decide +kernel

-- (13,553) K1213860839568407
def recipe0553 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed064, seed155, seed157, seed164, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(11, fork 3 [(53, fork 4 [(34, fork 5 [(48, fork 6 [(10, fork 7 [(51, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0553 : recipe0553.Good 1 863747 := by decide +kernel

-- (13,554) K1232552535139623
def recipe0554 : Recipe 10 where
  seeds := ![seed009, seed022, seed045, seed154, seed155, seed156, seed157, seed228, seed246, seed272]
  tree := fork 1 [(55, fork 2 [(58, fork 7 [(29, fork 8 [(3, fork 9 [(63, fork 0 [(45, fork 3 [(50, fork 5 [(46, fork 6 [(30, leaf)])])]), (46, fork 3 [(38, fork 4 [(45, fork 6 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0554 : recipe0554.Good 0 2247751 := by decide +kernel

-- (13,555) K1236950581649703
def recipe0555 : Recipe 11 where
  seeds := ![seed009, seed022, seed045, seed068, seed154, seed155, seed156, seed157, seed199, seed228, seed246]
  tree := fork 1 [(55, fork 2 [(59, fork 0 [(46, fork 4 [(38, fork 5 [(47, fork 3 [(29, fork 7 [(12, fork 8 [(61, fork 10 [(25, leaf)])])]), (61, fork 7 [(14, fork 9 [(29, fork 10 [(3, leaf)])])])])])]), (47, fork 4 [(48, fork 6 [(46, fork 3 [(29, fork 7 [(28, fork 8 [(61, fork 10 [(25, leaf)])])]), (61, fork 7 [(30, fork 9 [(29, fork 10 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0555 : recipe0555.Good 0 674887 := by decide +kernel

-- (13,556) K1266654843580605
def recipe0556 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed040, seed064, seed066, seed089, seed090, seed157]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(5, fork 4 [(38, fork 5 [(33, fork 6 [(35, fork 7 [(27, fork 8 [(24, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0556 : recipe0556.Good 1 607637 := by decide +kernel

-- (13,557) K1407374883808373
def recipe0557 : Recipe 12 where
  seeds := ![seed002, seed003, seed009, seed010, seed045, seed154, seed155, seed156, seed157, seed227, seed228, seed246]
  tree := fork 4 [(59, fork 11 [(3, fork 2 [(46, fork 5 [(38, fork 6 [(47, fork 8 [(14, fork 0 [(31, fork 9 [(33, fork 10 [(29, leaf)])]), (33, fork 3 [(31, fork 10 [(13, leaf)])])])])])]), (47, fork 5 [(54, fork 7 [(14, fork 1 [(46, fork 0 [(30, fork 9 [(33, fork 10 [(28, leaf)])]), (33, fork 3 [(30, fork 10 [(13, leaf)])])])]), (46, fork 8 [(14, fork 0 [(31, fork 9 [(33, fork 10 [(29, leaf)])]), (33, fork 3 [(31, fork 10 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0557 : recipe0557.Good 0 134375 := by decide +kernel

-- (13,558) K1407384547520567
def recipe0558 : Recipe 11 where
  seeds := ![seed003, seed010, seed018, seed022, seed064, seed068, seed156, seed157, seed199, seed228, seed246]
  tree := fork 2 [(51, fork 3 [(52, fork 4 [(57, fork 5 [(5, fork 8 [(58, fork 10 [(1, fork 0 [(31, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 1 [(31, fork 7 [(4, leaf)])])])])]), (58, fork 9 [(5, fork 10 [(3, fork 0 [(31, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0558 : recipe0558.Good 0 614503 := by decide +kernel

-- (13,559) K1407388846486033
def recipe0559 : Recipe 9 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed064, seed090, seed156, seed157]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(50, fork 6 [(3, fork 7 [(32, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0559 : recipe0559.Good 1 853589 := by decide +kernel

def packetsFrom0540To0559 : List Packet :=
  [⟨1125931313804099, 1, 1933420, _, recipe0540, checked0540⟩,
   ⟨1125960053175351, 2, 853275, _, recipe0541, checked0541⟩,
   ⟨1127291484644199, 0, 2639561, _, recipe0542, checked0542⟩,
   ⟨1128125774966807, 2, 1628204, _, recipe0543, checked0543⟩,
   ⟨1128126311575575, 2, 644386, _, recipe0544, checked0544⟩,
   ⟨1129215625081105, 1, 872613, _, recipe0545, checked0545⟩,
   ⟨1134713180858941, 0, 189027, _, recipe0546, checked0546⟩,
   ⟨1134713181125127, 0, 614757, _, recipe0547, checked0547⟩,
   ⟨1134739219292695, 2, 644134, _, recipe0548, checked0548⟩,
   ⟨1139094047762971, 0, 647521, _, recipe0549, checked0549⟩,
   ⟨1143560946950683, 2, 695334, _, recipe0550, checked0550⟩,
   ⟨1196358879293459, 1, 894113, _, recipe0551, checked0551⟩,
   ⟨1197368165147943, 0, 2246855, _, recipe0552, checked0552⟩,
   ⟨1213860839568407, 1, 863747, _, recipe0553, checked0553⟩,
   ⟨1232552535139623, 0, 2247751, _, recipe0554, checked0554⟩,
   ⟨1236950581649703, 0, 674887, _, recipe0555, checked0555⟩,
   ⟨1266654843580605, 1, 607637, _, recipe0556, checked0556⟩,
   ⟨1407374883808373, 0, 134375, _, recipe0557, checked0557⟩,
   ⟨1407384547520567, 0, 614503, _, recipe0558, checked0558⟩,
   ⟨1407388846486033, 1, 853589, _, recipe0559, checked0559⟩]

end QubitSettings.Seven.Census.Thirteen
