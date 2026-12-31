import QubitMeasurements.Seven.ThirteenNext0800
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,820) K144115204349758535
def recipe0820 : Recipe 14 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed148, seed149, seed150, seed152, seed154, seed155, seed156, seed157, seed228]
  tree := fork 4 [(61, fork 13 [(1, fork 5 [(32, fork 6 [(48, fork 8 [(56, fork 12 [(6, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])]), (56, fork 10 [(48, fork 12 [(14, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])]), (40, fork 0 [(46, fork 2 [(55, fork 6 [(56, fork 9 [(32, fork 10 [(43, fork 12 [(14, leaf)])])])])])]), (48, fork 7 [(32, fork 8 [(56, fork 12 [(6, fork 0 [(38, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(38, fork 3 [(43, leaf)])])])])]), (43, fork 0 [(47, fork 2 [(54, fork 8 [(56, fork 11 [(32, fork 12 [(22, leaf)])])])])]), (56, fork 11 [(32, fork 12 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])]), (56, fork 9 [(32, fork 10 [(48, fork 12 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])]), (48, fork 11 [(32, fork 12 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0820 : recipe0820.Good 0 577091 := by decide +kernel

-- (13,821) K144115270921751875
def recipe0821 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed064, seed153, seed155, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(11, fork 3 [(60, fork 4 [(34, fork 5 [(63, fork 6 [(48, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0821 : recipe0821.Good 1 2952707 := by decide +kernel

-- (13,822) K144115325632382071
def recipe0822 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed066, seed068, seed071, seed156, seed157, seed227, seed228]
  tree := fork 9 [(14, fork 10 [(32, fork 11 [(28, fork 4 [(34, fork 5 [(57, fork 7 [(58, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(42, leaf)])])])])]), (38, fork 1 [(46, fork 3 [(55, fork 5 [(57, fork 6 [(34, fork 7 [(39, leaf)])])])])]), (57, fork 6 [(34, fork 7 [(30, fork 0 [(38, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])])])])]), (28, fork 8 [(14, fork 10 [(1, fork 4 [(25, fork 1 [(17, fork 3 [(55, fork 5 [(57, fork 6 [(29, fork 7 [(39, leaf)])])])])]), (29, fork 5 [(57, fork 7 [(58, fork 0 [(17, fork 2 [(25, fork 3 [(21, leaf)])]), (25, fork 1 [(17, fork 3 [(55, leaf)])])])])]), (57, fork 6 [(29, fork 7 [(30, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(55, leaf)])])])])])])])]), (30, fork 4 [(57, fork 6 [(58, fork 8 [(14, fork 10 [(33, fork 11 [(28, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0822 : recipe0822.Good 0 607939 := by decide +kernel

-- (13,823) K144115394335081831
def recipe0823 : Recipe 9 where
  seeds := ![seed009, seed022, seed045, seed068, seed156, seed157, seed227, seed228, seed230]
  tree := fork 0 [(47, fork 1 [(55, fork 2 [(27, fork 3 [(61, fork 4 [(38, fork 5 [(30, fork 6 [(33, fork 7 [(25, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0823 : recipe0823.Good 0 672971 := by decide +kernel

-- (13,824) K144115395408823635
def recipe0824 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed037, seed040, seed136, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(33, fork 5 [(37, fork 6 [(51, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0824 : recipe0824.Good 2 869777 := by decide +kernel

-- (13,825) K144115609032983923
def recipe0825 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed022, seed045, seed154, seed155, seed156, seed157, seed228, seed246]
  tree := fork 3 [(55, fork 4 [(59, fork 9 [(13, fork 10 [(3, fork 1 [(46, fork 2 [(31, fork 5 [(38, fork 6 [(47, fork 8 [(14, leaf)])])])]), (47, fork 5 [(50, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 2 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0825 : recipe0825.Good 0 150631 := by decide +kernel

-- (13,826) K144115677752525907
def recipe0826 : Recipe 10 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed056, seed064, seed090, seed098, seed100]
  tree := fork 3 [(59, fork 4 [(5, fork 1 [(8, fork 0 [(42, fork 2 [(14, fork 5 [(32, fork 6 [(34, fork 7 [(10, fork 8 [(24, leaf)])])])])])]), (24, fork 0 [(16, fork 2 [(30, fork 5 [(48, fork 6 [(50, fork 7 [(26, fork 9 [(8, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0826 : recipe0826.Good 1 1936452 := by decide +kernel

-- (13,827) K144115737850741991
def recipe0827 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed016, seed035, seed040, seed064, seed157, seed166, seed169, seed171]
  tree := fork 6 [(50, fork 4 [(11, fork 5 [(53, fork 7 [(10, fork 0 [(35, fork 1 [(27, fork 2 [(42, fork 3 [(56, fork 9 [(7, leaf)])])])]), (42, fork 1 [(19, fork 3 [(40, fork 9 [(23, fork 10 [(35, leaf)])])])])])])]), (27, fork 0 [(39, fork 2 [(19, fork 3 [(56, fork 5 [(37, fork 7 [(26, fork 8 [(11, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0827 : recipe0827.Good 1 886537 := by decide +kernel

-- (13,828) K144115737882272375
def recipe0828 : Recipe 9 where
  seeds := ![seed007, seed009, seed016, seed035, seed040, seed064, seed157, seed169, seed228]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(11, fork 4 [(53, fork 5 [(50, fork 6 [(10, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0828 : recipe0828.Good 1 886283 := by decide +kernel

-- (13,829) K144116287621960279
def recipe0829 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed068, seed071, seed155, seed157, seed228]
  tree := fork 2 [(31, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(14, fork 9 [(1, fork 0 [(38, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(38, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0829 : recipe0829.Good 0 544419 := by decide +kernel

-- (13,830) K144116294063501797
def recipe0830 : Recipe 11 where
  seeds := ![seed009, seed022, seed064, seed068, seed154, seed155, seed156, seed157, seed199, seed265, seed266]
  tree := fork 2 [(25, fork 3 [(5, fork 8 [(27, fork 0 [(17, fork 7 [(28, fork 1 [(52, fork 6 [(36, fork 9 [(48, fork 10 [(55, leaf)])])]), (55, fork 4 [(52, fork 6 [(46, fork 9 [(63, leaf)])])])])]), (46, fork 1 [(55, fork 4 [(36, fork 5 [(17, fork 7 [(12, fork 9 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0830 : recipe0830.Good 0 2706501 := by decide +kernel

-- (13,831) K144117395975307739
def recipe0831 : Recipe 13 where
  seeds := ![seed006, seed007, seed009, seed013, seed023, seed035, seed040, seed064, seed134, seed140, seed155, seed157, seed166]
  tree := fork 0 [(34, fork 5 [(57, fork 6 [(61, fork 1 [(19, fork 3 [(50, fork 4 [(40, fork 8 [(23, fork 9 [(39, fork 11 [(2, leaf)])])])])]), (39, fork 8 [(35, fork 2 [(19, fork 3 [(50, fork 4 [(40, fork 11 [(2, leaf)])])]), (40, fork 3 [(15, fork 10 [(19, fork 11 [(14, leaf)])])])])])])])]), (35, fork 1 [(39, fork 5 [(59, fork 6 [(60, fork 7 [(34, fork 2 [(23, fork 3 [(48, fork 4 [(40, fork 11 [(30, leaf)])])]), (40, fork 3 [(15, fork 10 [(23, fork 11 [(14, leaf)])])])])])])])]), (39, fork 5 [(27, fork 6 [(37, fork 2 [(19, fork 11 [(26, fork 4 [(15, fork 7 [(50, fork 8 [(48, fork 12 [(40, leaf)])])]), (40, fork 3 [(15, fork 7 [(34, fork 8 [(35, leaf)])])])])]), (40, fork 3 [(15, fork 7 [(34, fork 8 [(35, fork 10 [(19, fork 11 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0831 : recipe0831.Good 1 855825 := by decide +kernel

-- (13,832) K144120685637273175
def recipe0832 : Recipe 11 where
  seeds := ![seed003, seed010, seed018, seed022, seed052, seed068, seed070, seed156, seed157, seed228, seed242]
  tree := fork 2 [(51, fork 3 [(11, fork 6 [(35, fork 4 [(7, fork 5 [(37, fork 9 [(1, fork 0 [(27, fork 7 [(36, fork 8 [(30, leaf)])]), (36, fork 1 [(27, fork 8 [(14, leaf)])])])])]), (30, fork 0 [(27, fork 5 [(26, fork 7 [(14, fork 9 [(24, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0832 : recipe0832.Good 0 549227 := by decide +kernel

-- (13,833) K144135056762667079
def recipe0833 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed136, seed157, seed166, seed228]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(51, fork 6 [(26, fork 7 [(34, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0833 : recipe0833.Good 2 869651 := by decide +kernel

-- (13,834) K144255925566533735
def recipe0834 : Recipe 10 where
  seeds := ![seed009, seed016, seed022, seed023, seed035, seed040, seed064, seed066, seed081, seed086]
  tree := fork 0 [(17, fork 1 [(24, fork 4 [(27, fork 6 [(34, fork 7 [(26, fork 3 [(10, fork 5 [(53, fork 8 [(55, fork 9 [(15, leaf)])])]), (15, fork 2 [(10, fork 5 [(5, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0834 : recipe0834.Good 1 902296 := by decide +kernel

-- (13,835) K144258562690974215
def recipe0835 : Recipe 9 where
  seeds := ![seed009, seed035, seed040, seed064, seed066, seed155, seed157, seed169, seed228]
  tree := fork 0 [(46, fork 1 [(27, fork 2 [(60, fork 3 [(34, fork 4 [(33, fork 5 [(48, fork 6 [(10, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0835 : recipe0835.Good 1 855179 := by decide +kernel

-- (13,836) K144258786029273619
def recipe0836 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed157, seed169, seed228]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(27, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(10, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0836 : recipe0836.Good 1 885899 := by decide +kernel

-- (13,837) K144398866384097361
def recipe0837 : Recipe 9 where
  seeds := ![seed010, seed022, seed035, seed040, seed046, seed063, seed064, seed069, seed090]
  tree := fork 0 [(30, fork 1 [(40, fork 2 [(59, fork 3 [(12, fork 4 [(48, fork 5 [(46, fork 6 [(50, fork 7 [(63, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0837 : recipe0837.Good 1 2971684 := by decide +kernel

-- (13,838) K144402165449031761
def recipe0838 : Recipe 9 where
  seeds := ![seed009, seed010, seed022, seed035, seed064, seed066, seed157, seed228, seed234]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(53, fork 3 [(36, fork 4 [(34, fork 5 [(37, fork 6 [(14, fork 7 [(5, fork 8 [(56, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0838 : recipe0838.Good 1 378019 := by decide +kernel

-- (13,839) K144403264423789649
def recipe0839 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed153, seed157, seed169]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(27, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(63, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0839 : recipe0839.Good 1 2983049 := by decide +kernel

def packetsFrom0820To0839 : List Packet :=
  [⟨144115204349758535, 0, 577091, _, recipe0820, checked0820⟩,
   ⟨144115270921751875, 1, 2952707, _, recipe0821, checked0821⟩,
   ⟨144115325632382071, 0, 607939, _, recipe0822, checked0822⟩,
   ⟨144115394335081831, 0, 672971, _, recipe0823, checked0823⟩,
   ⟨144115395408823635, 2, 869777, _, recipe0824, checked0824⟩,
   ⟨144115609032983923, 0, 150631, _, recipe0825, checked0825⟩,
   ⟨144115677752525907, 1, 1936452, _, recipe0826, checked0826⟩,
   ⟨144115737850741991, 1, 886537, _, recipe0827, checked0827⟩,
   ⟨144115737882272375, 1, 886283, _, recipe0828, checked0828⟩,
   ⟨144116287621960279, 0, 544419, _, recipe0829, checked0829⟩,
   ⟨144116294063501797, 0, 2706501, _, recipe0830, checked0830⟩,
   ⟨144117395975307739, 1, 855825, _, recipe0831, checked0831⟩,
   ⟨144120685637273175, 0, 549227, _, recipe0832, checked0832⟩,
   ⟨144135056762667079, 2, 869651, _, recipe0833, checked0833⟩,
   ⟨144255925566533735, 1, 902296, _, recipe0834, checked0834⟩,
   ⟨144258562690974215, 1, 855179, _, recipe0835, checked0835⟩,
   ⟨144258786029273619, 1, 885899, _, recipe0836, checked0836⟩,
   ⟨144398866384097361, 1, 2971684, _, recipe0837, checked0837⟩,
   ⟨144402165449031761, 1, 378019, _, recipe0838, checked0838⟩,
   ⟨144403264423789649, 1, 2983049, _, recipe0839, checked0839⟩]

end QubitSettings.Seven.Census.Thirteen
