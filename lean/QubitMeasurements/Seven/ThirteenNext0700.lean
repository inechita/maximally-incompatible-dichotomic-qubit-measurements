import QubitMeasurements.Seven.ThirteenNext0680
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,700) K19703248370160215
def recipe0700 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed068, seed154, seed155, seed156, seed157]
  tree := fork 0 [(35, fork 5 [(57, fork 6 [(58, fork 7 [(32, fork 8 [(48, fork 10 [(14, fork 1 [(27, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(27, fork 4 [(40, leaf)])])])])]), (48, fork 9 [(32, fork 10 [(30, fork 1 [(19, fork 3 [(27, fork 4 [(23, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0700 : recipe0700.Good 0 610113 := by decide +kernel

-- (13,701) K20268431707542043
def recipe0701 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed063, seed064, seed157, seed228, seed233, seed246]
  tree := fork 0 [(37, fork 1 [(23, fork 2 [(52, fork 3 [(53, fork 4 [(50, fork 5 [(30, fork 6 [(5, fork 7 [(56, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0701 : recipe0701.Good 1 366087 := by decide +kernel

-- (13,702) K20548021192954371
def recipe0702 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed089, seed090, seed153, seed157, seed166, seed195]
  tree := fork 3 [(49, fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 4 [(50, fork 5 [(3, fork 7 [(63, fork 8 [(26, fork 9 [(40, leaf)])])])])])])]), (40, fork 2 [(5, fork 5 [(35, fork 8 [(30, fork 4 [(50, fork 1 [(54, fork 6 [(19, fork 7 [(63, leaf)])])]), (54, fork 6 [(27, fork 7 [(59, fork 10 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0702 : recipe0702.Good 1 2954501 := by decide +kernel

-- (13,703) K20831377364619861
def recipe0703 : Recipe 10 where
  seeds := ![seed007, seed009, seed035, seed040, seed063, seed064, seed090, seed153, seed157, seed195]
  tree := fork 0 [(39, fork 1 [(40, fork 3 [(5, fork 4 [(49, fork 8 [(30, fork 5 [(50, fork 2 [(54, fork 6 [(3, fork 7 [(63, leaf)])])]), (54, fork 6 [(11, fork 7 [(59, fork 9 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0703 : recipe0703.Good 1 2954757 := by decide +kernel

-- (13,704) K21392129368543765
def recipe0704 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed066, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0704 : recipe0704.Good 1 886403 := by decide +kernel

-- (13,705) K22799490295598631
def recipe0705 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed035, seed040, seed063, seed064, seed157, seed166, seed169]
  tree := fork 5 [(49, fork 6 [(50, fork 9 [(7, fork 0 [(35, fork 1 [(39, fork 2 [(40, fork 3 [(11, fork 4 [(60, fork 7 [(8, leaf)])])])])]), (39, fork 2 [(19, fork 3 [(27, fork 4 [(37, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0705 : recipe0705.Good 1 857865 := by decide +kernel

-- (13,706) K27022095980562195
def recipe0706 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed064, seed068, seed156, seed157, seed199, seed210]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(25, fork 4 [(5, fork 5 [(36, fork 6 [(28, fork 7 [(27, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0706 : recipe0706.Good 0 607325 := by decide +kernel

-- (13,707) K36028797569737525
def recipe0707 : Recipe 15 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed076, seed119, seed156, seed157, seed199, seed213, seed228, seed242, seed246, seed248]
  tree := fork 2 [(9, fork 4 [(13, fork 5 [(49, fork 14 [(1, fork 3 [(28, fork 0 [(25, fork 7 [(12, fork 9 [(24, fork 10 [(54, leaf)])])])]), (54, fork 9 [(50, fork 0 [(25, fork 7 [(44, fork 8 [(28, leaf)])]), (44, fork 1 [(25, fork 8 [(12, leaf)])])])])])])]), (50, fork 3 [(54, fork 5 [(11, fork 6 [(13, fork 14 [(3, fork 0 [(27, fork 7 [(44, fork 8 [(24, leaf)])]), (44, fork 1 [(27, fork 8 [(12, leaf)])])])])])])])]), (11, fork 6 [(49, fork 14 [(3, fork 3 [(30, fork 0 [(27, fork 4 [(26, fork 7 [(14, fork 11 [(24, fork 12 [(54, leaf)])])])])]), (54, fork 4 [(50, fork 11 [(9, fork 0 [(27, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(27, fork 8 [(14, leaf)])])])])])])])]), (54, fork 4 [(13, fork 5 [(49, fork 9 [(50, fork 13 [(9, fork 14 [(7, fork 0 [(31, fork 7 [(44, fork 8 [(28, leaf)])]), (44, fork 1 [(31, fork 8 [(12, leaf)])])])])])])]), (50, fork 5 [(11, fork 6 [(49, fork 11 [(9, fork 14 [(3, fork 0 [(27, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(27, fork 8 [(14, leaf)])])])])])]), (14, fork 0 [(44, fork 1 [(30, fork 6 [(49, fork 11 [(12, fork 13 [(11, fork 14 [(6, leaf)])])])])])]), (49, fork 11 [(13, fork 13 [(11, fork 14 [(7, fork 0 [(31, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0707 : recipe0707.Good 0 544879 := by decide +kernel

-- (13,708) K36028806697714951
def recipe0708 : Recipe 13 where
  seeds := ![seed003, seed010, seed021, seed022, seed051, seed052, seed064, seed068, seed156, seed157, seed199, seed210, seed213]
  tree := fork 7 [(5, fork 2 [(39, fork 3 [(43, fork 6 [(13, fork 10 [(58, fork 11 [(7, fork 0 [(31, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(31, fork 9 [(12, leaf)])])])])])])])]), (13, fork 11 [(57, fork 3 [(9, fork 4 [(39, fork 5 [(28, fork 0 [(25, fork 8 [(12, fork 10 [(24, fork 12 [(43, leaf)])])])]), (43, fork 10 [(58, fork 0 [(25, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(25, fork 9 [(12, leaf)])])])])])]), (43, fork 2 [(9, fork 4 [(5, fork 10 [(58, fork 0 [(31, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(31, fork 9 [(12, leaf)])])])])])])])]), (58, fork 6 [(13, fork 11 [(3, fork 3 [(11, fork 4 [(39, fork 5 [(43, fork 0 [(27, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 1 [(27, fork 9 [(12, leaf)])])])])]), (43, fork 2 [(11, fork 4 [(5, fork 0 [(31, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(31, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0708 : recipe0708.Good 0 606829 := by decide +kernel

-- (13,709) K36028806703874535
def recipe0709 : Recipe 12 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed070, seed154, seed156, seed157, seed198, seed199, seed213]
  tree := fork 2 [(9, fork 6 [(48, fork 4 [(13, fork 9 [(35, fork 3 [(7, fork 10 [(45, fork 0 [(25, fork 7 [(44, fork 8 [(28, leaf)])]), (44, fork 1 [(25, fork 8 [(12, leaf)])])])]), (28, fork 0 [(25, fork 7 [(12, fork 10 [(24, fork 11 [(7, leaf)])])])])])]), (45, fork 3 [(7, fork 5 [(13, fork 9 [(3, fork 0 [(27, fork 7 [(44, fork 8 [(24, leaf)])]), (44, fork 1 [(27, fork 8 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0709 : recipe0709.Good 0 543085 := by decide +kernel

-- (13,710) K36028806712263079
def recipe0710 : Recipe 13 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed076, seed149, seed152, seed155, seed157, seed174, seed226, seed228]
  tree := fork 4 [(13, fork 11 [(1, fork 6 [(50, fork 5 [(61, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(44, fork 3 [(54, leaf)])]), (44, fork 2 [(38, fork 3 [(41, leaf)])])])])])]), (56, fork 9 [(12, fork 5 [(40, fork 0 [(44, fork 2 [(9, fork 8 [(41, fork 10 [(61, leaf)])])])]), (61, fork 8 [(50, fork 0 [(38, fork 1 [(44, fork 3 [(9, leaf)])]), (44, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])]), (50, fork 5 [(61, fork 7 [(56, fork 9 [(6, fork 11 [(48, fork 12 [(13, fork 0 [(38, fork 1 [(44, fork 3 [(54, leaf)])]), (44, fork 2 [(38, fork 3 [(41, leaf)])])])])])])])]), (61, fork 11 [(49, fork 12 [(13, fork 6 [(50, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(44, fork 3 [(54, leaf)])]), (44, fork 2 [(38, fork 3 [(41, leaf)])])])])]), (56, fork 8 [(50, fork 9 [(14, fork 0 [(38, fork 1 [(44, fork 3 [(55, leaf)])]), (44, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0710 : recipe0710.Good 0 581123 := by decide +kernel

-- (13,711) K36028808908177415
def recipe0711 : Recipe 9 where
  seeds := ![seed007, seed009, seed010, seed040, seed063, seed064, seed090, seed157, seed210]
  tree := fork 0 [(39, fork 1 [(43, fork 2 [(31, fork 3 [(5, fork 4 [(49, fork 5 [(9, fork 6 [(11, fork 7 [(8, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0711 : recipe0711.Good 1 595501 := by decide +kernel

-- (13,712) K36028815013581213
def recipe0712 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed064, seed068, seed152, seed157, seed223, seed228]
  tree := fork 2 [(31, fork 5 [(6, fork 6 [(61, fork 7 [(14, fork 9 [(57, fork 10 [(4, fork 0 [(36, fork 1 [(47, fork 4 [(52, leaf)])]), (47, fork 3 [(36, fork 4 [(43, leaf)])])])])])])]), (57, fork 6 [(61, fork 7 [(56, fork 8 [(6, fork 10 [(1, fork 0 [(36, fork 1 [(47, fork 4 [(52, leaf)])]), (47, fork 3 [(36, fork 4 [(43, leaf)])])])])])])]), (61, fork 7 [(58, fork 8 [(6, fork 9 [(57, fork 10 [(5, fork 0 [(36, fork 1 [(47, fork 4 [(52, leaf)])]), (47, fork 3 [(36, fork 4 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0712 : recipe0712.Good 0 640547 := by decide +kernel

-- (13,713) K36028818012569669
def recipe0713 : Recipe 11 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed134, seed155, seed157, seed166, seed249]
  tree := fork 3 [(27, fork 4 [(37, fork 1 [(40, fork 2 [(46, fork 5 [(34, fork 6 [(42, fork 7 [(19, fork 8 [(10, fork 10 [(56, leaf)])])])])])]), (56, fork 2 [(62, fork 0 [(19, fork 5 [(50, fork 6 [(48, fork 8 [(26, fork 9 [(40, leaf)])])])]), (40, fork 5 [(34, fork 6 [(35, fork 7 [(19, fork 8 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0713 : recipe0713.Good 1 1936641 := by decide +kernel

-- (13,714) K36028843189883363
def recipe0714 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed156, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(32, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0714 : recipe0714.Good 1 886097 := by decide +kernel

def packetsFrom0700To0714 : List Packet :=
  [⟨19703248370160215, 0, 610113, _, recipe0700, checked0700⟩,
   ⟨20268431707542043, 1, 366087, _, recipe0701, checked0701⟩,
   ⟨20548021192954371, 1, 2954501, _, recipe0702, checked0702⟩,
   ⟨20831377364619861, 1, 2954757, _, recipe0703, checked0703⟩,
   ⟨21392129368543765, 1, 886403, _, recipe0704, checked0704⟩,
   ⟨22799490295598631, 1, 857865, _, recipe0705, checked0705⟩,
   ⟨27022095980562195, 0, 607325, _, recipe0706, checked0706⟩,
   ⟨36028797569737525, 0, 544879, _, recipe0707, checked0707⟩,
   ⟨36028806697714951, 0, 606829, _, recipe0708, checked0708⟩,
   ⟨36028806703874535, 0, 543085, _, recipe0709, checked0709⟩,
   ⟨36028806712263079, 0, 581123, _, recipe0710, checked0710⟩,
   ⟨36028808908177415, 1, 595501, _, recipe0711, checked0711⟩,
   ⟨36028815013581213, 0, 640547, _, recipe0712, checked0712⟩,
   ⟨36028818012569669, 1, 1936641, _, recipe0713, checked0713⟩,
   ⟨36028843189883363, 1, 886097, _, recipe0714, checked0714⟩]

end QubitSettings.Seven.Census.Thirteen
