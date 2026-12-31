import QubitMeasurements.Seven.ThirteenNext0480
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,500) K563025216421959
def recipe0500 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed064, seed066, seed073, seed083, seed114]
  tree := fork 3 [(59, fork 5 [(34, fork 7 [(63, fork 9 [(1, fork 0 [(17, fork 2 [(42, fork 4 [(21, fork 6 [(23, fork 8 [(24, leaf)])])])]), (24, fork 1 [(17, fork 2 [(14, fork 4 [(28, fork 6 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0500 : recipe0500.Good 1 2950802 := by decide +kernel

-- (13,501) K563028521451603
def recipe0501 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed064, seed066, seed073, seed083, seed090]
  tree := fork 3 [(59, fork 5 [(34, fork 7 [(63, fork 9 [(3, fork 0 [(17, fork 2 [(42, fork 4 [(21, fork 6 [(23, fork 8 [(24, leaf)])])])]), (24, fork 1 [(17, fork 2 [(14, fork 4 [(28, fork 6 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0501 : recipe0501.Good 1 2950804 := by decide +kernel

-- (13,502) K563031763714119
def recipe0502 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed010, seed040, seed044, seed063, seed064, seed089, seed090, seed157]
  tree := fork 2 [(40, fork 6 [(49, fork 7 [(54, fork 10 [(8, fork 3 [(27, fork 0 [(39, fork 4 [(37, fork 5 [(31, fork 8 [(11, leaf)])])])]), (31, fork 4 [(5, fork 0 [(35, fork 1 [(39, fork 9 [(11, leaf)])]), (39, fork 8 [(35, fork 9 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0502 : recipe0502.Good 1 595749 := by decide +kernel

-- (13,503) K563156162200935
def recipe0503 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed031, seed035, seed040, seed090, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(55, fork 3 [(15, fork 4 [(30, fork 5 [(59, fork 6 [(5, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0503 : recipe0503.Good 2 1934420 := by decide +kernel

-- (13,504) K563164752135495
def recipe0504 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed023, seed035, seed040, seed064, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(56, fork 3 [(15, fork 4 [(59, fork 5 [(53, fork 6 [(50, fork 7 [(30, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0504 : recipe0504.Good 1 886291 := by decide +kernel

-- (13,505) K563164752135507
def recipe0505 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed023, seed035, seed040, seed063, seed064, seed157, seed166]
  tree := fork 3 [(15, fork 6 [(49, fork 7 [(50, fork 0 [(35, fork 1 [(39, fork 2 [(23, fork 4 [(59, fork 5 [(60, fork 8 [(30, leaf)])])])])]), (39, fork 2 [(19, fork 4 [(27, fork 5 [(37, fork 8 [(26, fork 9 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0505 : recipe0505.Good 1 857873 := by decide +kernel

-- (13,506) K563302342524999
def recipe0506 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed013, seed021, seed022, seed023, seed064, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 7 [(61, fork 10 [(5, fork 3 [(15, fork 8 [(48, fork 9 [(14, fork 1 [(37, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(37, fork 5 [(40, leaf)])])])])]), (48, fork 6 [(15, fork 9 [(30, fork 1 [(19, fork 4 [(37, fork 5 [(23, leaf)])]), (37, fork 2 [(19, fork 5 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0506 : recipe0506.Good 1 85779 := by decide +kernel

-- (13,507) K563456843579655
def recipe0507 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed068, seed147, seed155, seed157, seed199]
  tree := fork 0 [(35, fork 5 [(13, fork 6 [(63, fork 7 [(48, fork 8 [(12, fork 9 [(3, fork 1 [(36, fork 2 [(44, fork 4 [(9, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0507 : recipe0507.Good 0 2641669 := by decide +kernel

-- (13,508) K563499726161383
def recipe0508 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed068, seed071, seed156, seed157, seed227, seed228, seed243]
  tree := fork 5 [(29, fork 4 [(7, fork 6 [(61, fork 7 [(34, fork 8 [(28, fork 9 [(1, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])]), (34, fork 8 [(14, fork 9 [(32, fork 4 [(7, fork 6 [(61, fork 10 [(29, fork 0 [(38, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])]), (38, fork 1 [(46, fork 3 [(11, fork 6 [(27, fork 10 [(25, fork 11 [(7, leaf)])])])])])])])]), (61, fork 4 [(7, fork 7 [(34, fork 8 [(30, fork 9 [(33, fork 10 [(29, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0508 : recipe0508.Good 0 542411 := by decide +kernel

-- (13,509) K563499726226663
def recipe0509 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed154, seed155, seed156, seed157, seed227, seed228]
  tree := fork 4 [(29, fork 5 [(61, fork 10 [(1, fork 6 [(34, fork 7 [(48, fork 9 [(14, fork 0 [(25, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(25, fork 3 [(42, leaf)])])])])]), (48, fork 8 [(34, fork 9 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(55, leaf)])])])])])])])]), (34, fork 5 [(61, fork 7 [(48, fork 9 [(14, fork 10 [(32, fork 11 [(29, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(42, leaf)])])])])])])])]), (42, fork 0 [(46, fork 2 [(55, fork 5 [(61, fork 6 [(34, fork 7 [(43, fork 9 [(14, fork 10 [(40, fork 11 [(29, leaf)])])])])])])])]), (61, fork 10 [(33, fork 11 [(29, fork 6 [(34, fork 7 [(48, fork 9 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])]), (48, fork 8 [(34, fork 9 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0509 : recipe0509.Good 0 544451 := by decide +kernel

-- (13,510) K563530864608389
def recipe0510 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed064, seed157, seed164, seed228]
  tree := fork 0 [(42, fork 1 [(31, fork 2 [(56, fork 3 [(11, fork 4 [(53, fork 5 [(34, fork 6 [(10, fork 7 [(51, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0510 : recipe0510.Good 1 893987 := by decide +kernel

-- (13,511) K563582405263505
def recipe0511 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed062, seed063, seed064, seed066, seed153, seed157, seed169]
  tree := fork 1 [(15, fork 2 [(27, fork 7 [(63, fork 8 [(24, fork 9 [(7, fork 0 [(17, fork 3 [(53, fork 5 [(34, fork 6 [(19, leaf)])])]), (19, fork 3 [(37, fork 4 [(17, fork 5 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0511 : recipe0511.Good 1 2430105 := by decide +kernel

-- (13,512) K563817553659211
def recipe0512 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed152, seed157, seed199, seed228, seed246]
  tree := fork 5 [(33, fork 6 [(56, fork 4 [(29, fork 7 [(4, fork 8 [(34, fork 10 [(1, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])])]), (34, fork 7 [(6, fork 9 [(29, fork 10 [(3, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0512 : recipe0512.Good 0 575111 := by decide +kernel

-- (13,513) K564058068045831
def recipe0513 : Recipe 10 where
  seeds := ![seed031, seed035, seed040, seed063, seed064, seed090, seed156, seed157, seed169, seed210]
  tree := fork 0 [(62, fork 3 [(49, fork 6 [(40, fork 7 [(24, fork 1 [(9, fork 2 [(13, fork 5 [(27, fork 8 [(59, fork 9 [(50, leaf)])])])]), (27, fork 2 [(37, fork 4 [(9, fork 8 [(59, fork 9 [(19, leaf)])])])]), (59, fork 2 [(5, fork 4 [(9, fork 5 [(27, fork 9 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0513 : recipe0513.Good 1 1904717 := by decide +kernel

-- (13,514) K564060480491539
def recipe0514 : Recipe 10 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed070, seed146, seed154, seed156, seed157]
  tree := fork 2 [(11, fork 3 [(7, fork 4 [(45, fork 5 [(35, fork 6 [(63, fork 7 [(48, fork 0 [(27, fork 8 [(44, fork 9 [(24, leaf)])]), (44, fork 1 [(27, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0514 : recipe0514.Good 0 2640233 := by decide +kernel

-- (13,515) K567354444526883
def recipe0515 : Recipe 9 where
  seeds := ![seed010, seed022, seed024, seed035, seed040, seed044, seed063, seed064, seed157]
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(59, fork 4 [(44, fork 5 [(35, fork 6 [(49, fork 7 [(50, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0515 : recipe0515.Good 1 872753 := by decide +kernel

-- (13,516) K571746047708995
def recipe0516 : Recipe 12 where
  seeds := ![seed003, seed010, seed017, seed018, seed021, seed022, seed064, seed065, seed068, seed070, seed156, seed157]
  tree := fork 5 [(41, fork 2 [(51, fork 4 [(52, fork 7 [(57, fork 8 [(45, fork 9 [(43, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(14, leaf)])])])])])])])]), (43, fork 4 [(52, fork 8 [(58, fork 2 [(35, fork 3 [(51, fork 6 [(57, fork 0 [(31, fork 10 [(46, fork 11 [(30, leaf)])]), (46, fork 1 [(31, fork 11 [(14, leaf)])])])])]), (51, fork 6 [(41, fork 7 [(35, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(14, leaf)])])])])])])])]), (52, fork 8 [(37, fork 9 [(43, fork 2 [(39, fork 3 [(51, fork 6 [(57, fork 0 [(27, fork 10 [(36, fork 11 [(30, leaf)])]), (36, fork 1 [(27, fork 11 [(14, leaf)])])])])]), (51, fork 6 [(41, fork 7 [(39, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0516 : recipe0516.Good 0 615265 := by decide +kernel

-- (13,517) K578368887275541
def recipe0517 : Recipe 10 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed064, seed157, seed169, seed228, seed244]
  tree := fork 1 [(40, fork 2 [(11, fork 3 [(60, fork 5 [(50, fork 0 [(26, fork 4 [(10, fork 7 [(30, fork 8 [(8, fork 9 [(39, leaf)])])])]), (39, fork 4 [(49, fork 6 [(26, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0517 : recipe0517.Good 1 857611 := by decide +kernel

-- (13,518) K580550796988469
def recipe0518 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed044, seed064, seed157, seed166, seed169]
  tree := fork 2 [(56, fork 4 [(37, fork 6 [(50, fork 9 [(7, fork 0 [(19, fork 3 [(27, fork 5 [(31, fork 7 [(26, fork 8 [(47, leaf)])])])]), (47, fork 1 [(19, fork 3 [(11, fork 5 [(35, fork 7 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0518 : recipe0518.Good 1 886057 := by decide +kernel

-- (13,519) K598271764952323
def recipe0519 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed045, seed064, seed068, seed156, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 7 [(32, fork 8 [(30, fork 9 [(1, fork 3 [(57, fork 4 [(59, fork 6 [(61, leaf)])]), (59, fork 5 [(57, fork 6 [(58, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0519 : recipe0519.Good 0 722515 := by decide +kernel

def packetsFrom0500To0519 : List Packet :=
  [⟨563025216421959, 1, 2950802, _, recipe0500, checked0500⟩,
   ⟨563028521451603, 1, 2950804, _, recipe0501, checked0501⟩,
   ⟨563031763714119, 1, 595749, _, recipe0502, checked0502⟩,
   ⟨563156162200935, 2, 1934420, _, recipe0503, checked0503⟩,
   ⟨563164752135495, 1, 886291, _, recipe0504, checked0504⟩,
   ⟨563164752135507, 1, 857873, _, recipe0505, checked0505⟩,
   ⟨563302342524999, 1, 85779, _, recipe0506, checked0506⟩,
   ⟨563456843579655, 0, 2641669, _, recipe0507, checked0507⟩,
   ⟨563499726161383, 0, 542411, _, recipe0508, checked0508⟩,
   ⟨563499726226663, 0, 544451, _, recipe0509, checked0509⟩,
   ⟨563530864608389, 1, 893987, _, recipe0510, checked0510⟩,
   ⟨563582405263505, 1, 2430105, _, recipe0511, checked0511⟩,
   ⟨563817553659211, 0, 575111, _, recipe0512, checked0512⟩,
   ⟨564058068045831, 1, 1904717, _, recipe0513, checked0513⟩,
   ⟨564060480491539, 0, 2640233, _, recipe0514, checked0514⟩,
   ⟨567354444526883, 1, 872753, _, recipe0515, checked0515⟩,
   ⟨571746047708995, 0, 615265, _, recipe0516, checked0516⟩,
   ⟨578368887275541, 1, 857611, _, recipe0517, checked0517⟩,
   ⟨580550796988469, 1, 886057, _, recipe0518, checked0518⟩,
   ⟨598271764952323, 0, 722515, _, recipe0519, checked0519⟩]

end QubitSettings.Seven.Census.Thirteen
