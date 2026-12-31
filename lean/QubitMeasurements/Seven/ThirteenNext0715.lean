import QubitMeasurements.Seven.ThirteenNext0700
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,715) K36028865877379931
def recipe0715 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed063, seed064, seed065, seed068, seed070, seed076, seed156, seed157]
  tree := fork 4 [(49, fork 2 [(37, fork 3 [(55, fork 5 [(45, fork 6 [(39, fork 8 [(58, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(12, leaf)])])])])])])]), (39, fork 3 [(55, fork 5 [(57, fork 7 [(37, fork 8 [(35, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(12, leaf)])])])])])])]), (55, fork 5 [(41, fork 6 [(39, fork 7 [(37, fork 8 [(43, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(12, leaf)])])])])])])])]), (57, fork 2 [(39, fork 3 [(41, fork 7 [(45, fork 8 [(35, fork 9 [(49, fork 0 [(19, fork 10 [(44, fork 11 [(30, leaf)])]), (44, fork 1 [(19, fork 11 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0715 : recipe0715.Good 0 611169 := by decide +kernel

-- (13,716) K36028865885244253
def recipe0716 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed040, seed043, seed051, seed064, seed066, seed156, seed157, seed181]
  tree := fork 8 [(30, fork 4 [(28, fork 5 [(33, fork 6 [(7, fork 7 [(57, fork 9 [(14, fork 0 [(17, fork 2 [(24, fork 3 [(43, leaf)])]), (24, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])]), (33, fork 4 [(60, fork 6 [(7, fork 7 [(57, fork 9 [(32, fork 10 [(30, fork 0 [(17, fork 2 [(27, fork 3 [(43, leaf)])]), (27, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])]), (43, fork 0 [(17, fork 2 [(11, fork 9 [(42, fork 5 [(33, fork 4 [(60, fork 6 [(7, fork 7 [(57, fork 10 [(30, leaf)])])])]), (60, fork 6 [(21, fork 7 [(29, fork 10 [(28, fork 11 [(33, leaf)])])])])])])])]), (57, fork 4 [(29, fork 5 [(33, fork 6 [(7, fork 9 [(34, fork 10 [(30, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0716 : recipe0716.Good 1 607945 := by decide +kernel

-- (13,717) K36028944138633703
def recipe0717 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed068, seed071, seed155, seed157, seed199]
  tree := fork 4 [(7, fork 5 [(29, fork 6 [(33, fork 7 [(48, fork 8 [(12, fork 9 [(3, fork 0 [(25, fork 1 [(46, fork 3 [(9, leaf)])]), (46, fork 2 [(25, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0717 : recipe0717.Good 0 544397 := by decide +kernel

-- (13,718) K36029089095746023
def recipe0718 : Recipe 11 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed052, seed068, seed070, seed154, seed156, seed157]
  tree := fork 4 [(11, fork 5 [(7, fork 8 [(48, fork 0 [(33, fork 6 [(45, fork 7 [(35, fork 2 [(27, fork 9 [(44, fork 10 [(24, leaf)])]), (44, fork 3 [(27, fork 10 [(14, leaf)])])])])]), (35, fork 1 [(33, fork 6 [(61, fork 2 [(25, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 3 [(25, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0718 : recipe0718.Good 0 543209 := by decide +kernel

-- (13,719) K36029091785277761
def recipe0719 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(5, fork 5 [(38, fork 6 [(33, fork 7 [(3, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0719 : recipe0719.Good 1 640165 := by decide +kernel

-- (13,720) K36029359142797347
def recipe0720 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed023, seed035, seed040, seed134, seed140, seed157, seed166, seed228]
  tree := fork 10 [(1, fork 0 [(34, fork 4 [(57, fork 5 [(61, fork 8 [(2, fork 1 [(19, fork 3 [(40, fork 6 [(23, fork 7 [(39, leaf)])])]), (39, fork 2 [(19, fork 3 [(15, fork 6 [(48, leaf)])])])])])])]), (39, fork 2 [(19, fork 3 [(15, fork 4 [(27, fork 5 [(37, fork 6 [(48, fork 8 [(26, fork 9 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0720 : recipe0720.Good 2 790291 := by decide +kernel

-- (13,721) K36029360737636749
def recipe0721 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed066, seed157, seed164, seed169]
  tree := fork 3 [(53, fork 5 [(34, fork 6 [(33, fork 9 [(7, fork 0 [(17, fork 1 [(42, fork 2 [(27, fork 4 [(51, fork 7 [(24, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 7 [(10, fork 8 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0721 : recipe0721.Good 1 861337 := by decide +kernel

-- (13,722) K36029364510523815
def recipe0722 : Recipe 14 where
  seeds := ![seed007, seed009, seed021, seed022, seed045, seed148, seed149, seed150, seed152, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(59, fork 13 [(29, fork 5 [(34, fork 6 [(50, fork 8 [(56, fork 12 [(6, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(41, leaf)])])])])]), (56, fork 10 [(50, fork 12 [(14, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])]), (40, fork 0 [(46, fork 2 [(55, fork 6 [(56, fork 9 [(34, fork 10 [(41, fork 12 [(14, leaf)])])])])])]), (50, fork 7 [(34, fork 8 [(56, fork 12 [(6, fork 0 [(38, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(38, fork 3 [(41, leaf)])])])])]), (41, fork 0 [(47, fork 2 [(54, fork 8 [(56, fork 11 [(34, fork 12 [(22, leaf)])])])])]), (56, fork 11 [(34, fork 12 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(39, fork 3 [(41, leaf)])])])])])]), (56, fork 9 [(34, fork 10 [(50, fork 12 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (50, fork 11 [(34, fork 12 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0722 : recipe0722.Good 0 183875 := by decide +kernel

-- (13,723) K36029407460261895
def recipe0723 : Recipe 12 where
  seeds := ![seed009, seed022, seed023, seed040, seed063, seed064, seed090, seed157, seed208, seed210, seed212, seed217]
  tree := fork 6 [(19, fork 1 [(23, fork 2 [(47, fork 3 [(5, fork 4 [(17, fork 5 [(50, fork 7 [(16, fork 8 [(27, fork 10 [(7, leaf)])])])])])])])]), (27, fork 7 [(24, fork 1 [(9, fork 0 [(47, fork 3 [(13, fork 4 [(25, fork 9 [(50, fork 10 [(15, fork 11 [(55, leaf)])])])])])]), (55, fork 3 [(5, fork 0 [(17, fork 2 [(47, fork 5 [(25, fork 9 [(19, fork 10 [(49, leaf)])])])]), (19, fork 2 [(47, fork 4 [(17, fork 5 [(50, fork 10 [(7, leaf)])])])]), (47, fork 4 [(17, fork 5 [(9, fork 9 [(19, fork 10 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0723 : recipe0723.Good 1 611357 := by decide +kernel

-- (13,724) K36029415645970643
def recipe0724 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed045, seed047, seed149, seed152, seed155, seed157, seed228]
  tree := fork 11 [(13, fork 0 [(35, fork 5 [(59, fork 7 [(50, fork 8 [(56, fork 10 [(6, fork 1 [(38, fork 2 [(44, fork 4 [(54, leaf)])]), (44, fork 3 [(38, fork 4 [(41, leaf)])])])])]), (56, fork 9 [(50, fork 10 [(14, fork 1 [(38, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(38, fork 4 [(40, leaf)])])])])])])]), (38, fork 2 [(44, fork 5 [(36, fork 6 [(35, fork 4 [(54, fork 7 [(50, fork 8 [(55, fork 10 [(6, leaf)])])]), (55, fork 7 [(56, fork 9 [(54, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0724 : recipe0724.Good 0 184067 := by decide +kernel

-- (13,725) K36029415650165073
def recipe0725 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed147, seed149, seed152, seed155, seed157, seed228]
  tree := fork 4 [(34, fork 5 [(63, fork 10 [(1, fork 6 [(48, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])]), (56, fork 8 [(48, fork 9 [(14, fork 0 [(38, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0725 : recipe0725.Good 0 2674179 := by decide +kernel

-- (13,726) K36029559426646051
def recipe0726 : Recipe 11 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed050, seed064, seed066, seed083, seed157, seed164]
  tree := fork 6 [(34, fork 0 [(17, fork 2 [(42, fork 3 [(59, fork 4 [(21, fork 5 [(51, fork 7 [(23, fork 8 [(39, fork 9 [(0, leaf)])])])])])])]), (39, fork 4 [(53, fork 7 [(33, fork 1 [(17, fork 2 [(42, fork 3 [(59, fork 5 [(51, fork 9 [(0, leaf)])])])]), (42, fork 3 [(11, fork 5 [(15, fork 9 [(10, fork 10 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0726 : recipe0726.Good 1 861841 := by decide +kernel

-- (13,727) K36031142138480075
def recipe0727 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed035, seed040, seed134, seed136, seed157, seed166, seed228]
  tree := fork 5 [(48, fork 6 [(51, fork 9 [(1, fork 0 [(34, fork 1 [(39, fork 2 [(40, fork 3 [(57, fork 4 [(61, fork 7 [(10, leaf)])])])])]), (39, fork 2 [(19, fork 3 [(27, fork 4 [(37, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0727 : recipe0727.Good 2 806659 := by decide +kernel

-- (13,728) K36037593115790621
def recipe0728 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed053, seed064, seed157, seed169, seed228]
  tree := fork 4 [(60, fork 6 [(50, fork 9 [(1, fork 1 [(19, fork 2 [(42, fork 3 [(27, fork 5 [(39, fork 7 [(26, fork 8 [(23, leaf)])])])])]), (23, fork 0 [(19, fork 2 [(42, fork 3 [(59, fork 5 [(7, fork 7 [(30, leaf)])])])])]), (42, fork 0 [(19, fork 3 [(11, fork 5 [(15, fork 7 [(10, fork 8 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0728 : recipe0728.Good 1 853531 := by decide +kernel

-- (13,729) K36038151471366491
def recipe0729 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed150, seed152, seed156, seed157, seed199]
  tree := fork 4 [(29, fork 5 [(33, fork 10 [(3, fork 6 [(32, fork 7 [(56, fork 9 [(4, fork 0 [(17, fork 2 [(38, fork 3 [(43, leaf)])]), (38, fork 1 [(17, fork 3 [(54, leaf)])])])])]), (43, fork 0 [(17, fork 2 [(54, fork 7 [(56, fork 8 [(32, fork 9 [(20, leaf)])])])])]), (56, fork 8 [(32, fork 9 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(54, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0729 : recipe0729.Good 0 575173 := by decide +kernel

def packetsFrom0715To0729 : List Packet :=
  [⟨36028865877379931, 0, 611169, _, recipe0715, checked0715⟩,
   ⟨36028865885244253, 1, 607945, _, recipe0716, checked0716⟩,
   ⟨36028944138633703, 0, 544397, _, recipe0717, checked0717⟩,
   ⟨36029089095746023, 0, 543209, _, recipe0718, checked0718⟩,
   ⟨36029091785277761, 1, 640165, _, recipe0719, checked0719⟩,
   ⟨36029359142797347, 2, 790291, _, recipe0720, checked0720⟩,
   ⟨36029360737636749, 1, 861337, _, recipe0721, checked0721⟩,
   ⟨36029364510523815, 0, 183875, _, recipe0722, checked0722⟩,
   ⟨36029407460261895, 1, 611357, _, recipe0723, checked0723⟩,
   ⟨36029415645970643, 0, 184067, _, recipe0724, checked0724⟩,
   ⟨36029415650165073, 0, 2674179, _, recipe0725, checked0725⟩,
   ⟨36029559426646051, 1, 861841, _, recipe0726, checked0726⟩,
   ⟨36031142138480075, 2, 806659, _, recipe0727, checked0727⟩,
   ⟨36037593115790621, 1, 853531, _, recipe0728, checked0728⟩,
   ⟨36038151471366491, 0, 575173, _, recipe0729, checked0729⟩]

end QubitSettings.Seven.Census.Thirteen
