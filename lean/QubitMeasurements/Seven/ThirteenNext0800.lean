import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,800) K72058715578695879
def recipe0800 : Recipe 9 where
  seeds := ![seed009, seed022, seed064, seed066, seed068, seed156, seed157, seed199, seed266]
  tree := fork 0 [(17, fork 1 [(52, fork 2 [(25, fork 3 [(33, fork 4 [(5, fork 5 [(36, fork 6 [(28, fork 7 [(27, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0800 : recipe0800.Good 0 2704581 := by decide +kernel

-- (13,801) K72058727914603227
def recipe0801 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed136, seed157, seed164, seed166, seed169]
  tree := fork 1 [(56, fork 9 [(7, fork 2 [(11, fork 0 [(42, fork 3 [(53, fork 4 [(34, fork 5 [(35, fork 6 [(10, fork 7 [(27, leaf)])])])])])]), (27, fork 0 [(19, fork 3 [(37, fork 4 [(50, fork 5 [(51, fork 6 [(26, fork 8 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0801 : recipe0801.Good 1 894217 := by decide +kernel

-- (13,802) K72058745092313499
def recipe0802 : Recipe 9 where
  seeds := ![seed009, seed023, seed031, seed035, seed040, seed064, seed066, seed157, seed169]
  tree := fork 0 [(17, fork 1 [(15, fork 2 [(62, fork 3 [(27, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(24, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0802 : recipe0802.Good 1 1901721 := by decide +kernel

-- (13,803) K72058844968190053
def recipe0803 : Recipe 10 where
  seeds := ![seed009, seed023, seed035, seed037, seed040, seed064, seed066, seed153, seed157, seed166]
  tree := fork 1 [(15, fork 2 [(27, fork 7 [(63, fork 0 [(17, fork 3 [(35, fork 4 [(60, fork 5 [(34, fork 6 [(19, fork 8 [(24, leaf)])])])])]), (19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 8 [(26, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0803 : recipe0803.Good 1 2950545 := by decide +kernel

-- (13,804) K72058968595366363
def recipe0804 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed063, seed076, seed090, seed113]
  tree := fork 0 [(47, fork 1 [(30, fork 2 [(56, fork 3 [(54, fork 4 [(4, fork 5 [(6, fork 6 [(58, fork 7 [(3, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0804 : recipe0804.Good 2 758822 := by decide +kernel

-- (13,805) K72059793082491363
def recipe0805 : Recipe 10 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed064, seed068, seed156, seed157, seed199]
  tree := fork 0 [(33, fork 3 [(39, fork 4 [(43, fork 5 [(57, fork 6 [(5, fork 9 [(3, fork 1 [(17, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 2 [(17, fork 8 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0805 : recipe0805.Good 0 606949 := by decide +kernel

-- (13,806) K72059801673139101
def recipe0806 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed031, seed040, seed059, seed090, seed100, seed123]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(55, fork 3 [(30, fork 4 [(5, fork 5 [(51, fork 6 [(26, fork 7 [(34, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0806 : recipe0806.Good 2 1688646 := by decide +kernel

-- (13,807) K72067489643694811
def recipe0807 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed071, seed155, seed157, seed228, seed238]
  tree := fork 6 [(34, fork 2 [(15, fork 7 [(33, fork 8 [(48, fork 9 [(14, fork 10 [(1, fork 0 [(38, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(38, fork 4 [(40, leaf)])])])])])])]), (48, fork 9 [(6, fork 5 [(15, fork 7 [(33, fork 10 [(1, fork 0 [(38, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(38, fork 4 [(23, leaf)])])])])]), (46, fork 3 [(38, fork 4 [(23, fork 7 [(19, fork 10 [(17, fork 11 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0807 : recipe0807.Good 0 544403 := by decide +kernel

-- (13,808) K72092778427584955
def recipe0808 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed065, seed154, seed156, seed157, seed228]
  tree := fork 2 [(37, fork 3 [(43, fork 4 [(45, fork 5 [(35, fork 6 [(48, fork 9 [(5, fork 0 [(19, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(19, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0808 : recipe0808.Good 1 84835 := by decide +kernel

-- (13,809) K72095527206126199
def recipe0809 : Recipe 9 where
  seeds := ![seed018, seed021, seed022, seed051, seed154, seed156, seed157, seed228, seed281]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(43, fork 3 [(7, fork 4 [(48, fork 5 [(46, fork 6 [(30, fork 7 [(17, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0809 : recipe0809.Good 1 2124363 := by decide +kernel

-- (13,810) K72339077621466293
def recipe0810 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed090, seed095, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(30, fork 3 [(59, fork 4 [(5, fork 5 [(50, fork 6 [(26, fork 7 [(7, fork 8 [(32, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0810 : recipe0810.Good 1 1934412 := by decide +kernel

-- (13,811) K72339137935443389
def recipe0811 : Recipe 10 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed064, seed066, seed156, seed157, seed165]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 8 [(24, fork 3 [(25, fork 4 [(29, fork 6 [(50, fork 7 [(34, fork 9 [(59, leaf)])])])]), (59, fork 4 [(60, fork 5 [(25, fork 6 [(33, fork 7 [(32, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0811 : recipe0811.Good 1 869585 := by decide +kernel

-- (13,812) K72413840100442343
def recipe0812 : Recipe 9 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0812 : recipe0812.Good 1 857621 := by decide +kernel

-- (13,813) K72902027574854837
def recipe0813 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed040, seed063, seed090, seed095, seed099, seed157]
  tree := fork 0 [(43, fork 1 [(9, fork 2 [(54, fork 3 [(5, fork 4 [(34, fork 5 [(11, fork 6 [(7, fork 7 [(51, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0813 : recipe0813.Good 2 1659917 := by decide +kernel

-- (13,814) K72902070524514517
def recipe0814 : Recipe 9 where
  seeds := ![seed010, seed021, seed022, seed040, seed062, seed063, seed064, seed090, seed157]
  tree := fork 0 [(31, fork 1 [(39, fork 2 [(43, fork 3 [(5, fork 4 [(33, fork 5 [(46, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0814 : recipe0814.Good 1 610981 := by decide +kernel

-- (13,815) K74311601481585115
def recipe0815 : Recipe 9 where
  seeds := ![seed009, seed022, seed040, seed064, seed066, seed090, seed156, seed157, seed210]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(5, fork 3 [(25, fork 4 [(33, fork 5 [(27, fork 6 [(32, fork 7 [(24, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0815 : recipe0815.Good 1 607437 := by decide +kernel

-- (13,816) K81628851349751251
def recipe0816 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(3, fork 8 [(24, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0816 : recipe0816.Good 1 869525 := by decide +kernel

-- (13,817) K90353467558789839
def recipe0817 : Recipe 9 where
  seeds := ![seed003, seed010, seed022, seed035, seed040, seed063, seed064, seed090, seed113]
  tree := fork 0 [(32, fork 1 [(30, fork 2 [(55, fork 3 [(59, fork 4 [(12, fork 5 [(14, fork 6 [(50, fork 7 [(3, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0817 : recipe0817.Good 1 872550 := by decide +kernel

-- (13,818) K144115203314155591
def recipe0818 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed068, seed146, seed156, seed157, seed199]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(57, fork 5 [(5, fork 6 [(63, fork 9 [(3, fork 0 [(17, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(17, fork 8 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0818 : recipe0818.Good 0 2703973 := by decide +kernel

-- (13,819) K144115203913699411
def recipe0819 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed042, seed045, seed092, seed150, seed156, seed157]
  tree := fork 0 [(33, fork 7 [(3, fork 8 [(56, fork 1 [(29, fork 9 [(38, fork 10 [(28, fork 3 [(13, fork 4 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])]), (38, fork 2 [(29, fork 10 [(6, fork 3 [(13, fork 4 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0819 : recipe0819.Good 0 188645 := by decide +kernel

def packetsFrom0800To0819 : List Packet :=
  [⟨72058715578695879, 0, 2704581, _, recipe0800, checked0800⟩,
   ⟨72058727914603227, 1, 894217, _, recipe0801, checked0801⟩,
   ⟨72058745092313499, 1, 1901721, _, recipe0802, checked0802⟩,
   ⟨72058844968190053, 1, 2950545, _, recipe0803, checked0803⟩,
   ⟨72058968595366363, 2, 758822, _, recipe0804, checked0804⟩,
   ⟨72059793082491363, 0, 606949, _, recipe0805, checked0805⟩,
   ⟨72059801673139101, 2, 1688646, _, recipe0806, checked0806⟩,
   ⟨72067489643694811, 0, 544403, _, recipe0807, checked0807⟩,
   ⟨72092778427584955, 1, 84835, _, recipe0808, checked0808⟩,
   ⟨72095527206126199, 1, 2124363, _, recipe0809, checked0809⟩,
   ⟨72339077621466293, 1, 1934412, _, recipe0810, checked0810⟩,
   ⟨72339137935443389, 1, 869585, _, recipe0811, checked0811⟩,
   ⟨72413840100442343, 1, 857621, _, recipe0812, checked0812⟩,
   ⟨72902027574854837, 2, 1659917, _, recipe0813, checked0813⟩,
   ⟨72902070524514517, 1, 610981, _, recipe0814, checked0814⟩,
   ⟨74311601481585115, 1, 607437, _, recipe0815, checked0815⟩,
   ⟨81628851349751251, 1, 869525, _, recipe0816, checked0816⟩,
   ⟨90353467558789839, 1, 872550, _, recipe0817, checked0817⟩,
   ⟨144115203314155591, 0, 2703973, _, recipe0818, checked0818⟩,
   ⟨144115203913699411, 0, 188645, _, recipe0819, checked0819⟩]

end QubitSettings.Seven.Census.Thirteen
