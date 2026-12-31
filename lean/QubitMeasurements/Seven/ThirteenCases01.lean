import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

/-!
# Thirteen contacts, local IDs 0 through 21
-/

namespace QubitSettings.Seven.Census.Thirteen

-- (13,0) K6444729575
def recipe0000 : Recipe 13 where
  seeds := ![seed000, seed001, seed002, seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed070, seed156, seed157]
  tree := fork 7 [(7, fork 5 [(11, fork 0 [(39, fork 1 [(41, fork 9 [(45, fork 10 [(43, fork 3 [(19, fork 11 [(44, fork 12 [(16, leaf)])]), (44, fork 4 [(19, fork 12 [(14, leaf)])])])])]), (43, fork 2 [(41, fork 9 [(61, fork 3 [(17, fork 11 [(46, fork 12 [(16, leaf)])]), (46, fork 4 [(17, fork 12 [(14, leaf)])])])])])])]), (39, fork 6 [(11, fork 1 [(33, fork 9 [(45, fork 10 [(35, fork 3 [(19, fork 11 [(44, fork 12 [(16, leaf)])]), (44, fork 4 [(19, fork 12 [(14, leaf)])])])])]), (35, fork 2 [(33, fork 9 [(61, fork 3 [(17, fork 11 [(46, fork 12 [(16, leaf)])]), (46, fork 4 [(17, fork 12 [(14, leaf)])])])])])])])]), (39, fork 6 [(11, fork 8 [(7, fork 1 [(33, fork 9 [(45, fork 10 [(35, fork 3 [(27, fork 11 [(44, fork 12 [(24, leaf)])]), (44, fork 4 [(27, fork 12 [(14, leaf)])])])])]), (35, fork 2 [(33, fork 9 [(61, fork 3 [(25, fork 11 [(46, fork 12 [(24, leaf)])]), (46, fork 4 [(25, fork 12 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0000 : recipe0000.Good 0 541673 := by decide +kernel

-- (13,1) K7793545435
def recipe0001 : Recipe 15 where
  seeds := ![seed007, seed009, seed011, seed013, seed021, seed022, seed023, seed068, seed076, seed155, seed157, seed174, seed178, seed226, seed228]
  tree := fork 7 [(13, fork 2 [(15, fork 10 [(12, fork 13 [(1, fork 8 [(40, fork 0 [(44, fork 4 [(9, fork 9 [(41, fork 11 [(61, leaf)])])])]), (61, fork 9 [(50, fork 0 [(39, fork 1 [(44, fork 5 [(9, leaf)])]), (44, fork 4 [(39, fork 5 [(40, leaf)])])])])])])])]), (50, fork 2 [(15, fork 8 [(61, fork 10 [(30, fork 13 [(48, fork 14 [(13, fork 0 [(39, fork 1 [(44, fork 5 [(54, leaf)])]), (44, fork 4 [(39, fork 5 [(41, leaf)])])])])])])]), (48, fork 14 [(1, fork 6 [(15, fork 8 [(61, fork 10 [(30, fork 0 [(19, fork 4 [(39, fork 5 [(41, leaf)])]), (39, fork 1 [(19, fork 5 [(54, leaf)])])])])]), (41, fork 0 [(19, fork 4 [(54, fork 8 [(23, fork 10 [(22, fork 12 [(15, leaf)])])])])])])])]), (61, fork 2 [(14, fork 3 [(15, fork 9 [(30, fork 13 [(49, fork 14 [(12, fork 0 [(39, fork 1 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(39, fork 5 [(40, leaf)])])])])])])]), (15, fork 9 [(50, fork 10 [(14, fork 13 [(49, fork 14 [(13, fork 0 [(39, fork 1 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(39, fork 5 [(40, leaf)])])])])])])]), (49, fork 14 [(1, fork 3 [(15, fork 9 [(50, fork 10 [(14, fork 0 [(39, fork 1 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(39, fork 5 [(40, leaf)])])])])]), (50, fork 6 [(15, fork 10 [(30, fork 0 [(19, fork 4 [(39, fork 5 [(23, leaf)])]), (39, fork 1 [(19, fork 5 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0001 : recipe0001.Good 0 548371 := by decide +kernel

-- (13,2) K12096410035
def recipe0002 : Recipe 13 where
  seeds := ![seed003, seed006, seed007, seed009, seed010, seed021, seed022, seed064, seed065, seed068, seed070, seed156, seed157]
  tree := fork 7 [(41, fork 5 [(55, fork 8 [(57, fork 1 [(43, fork 2 [(47, fork 9 [(58, fork 0 [(23, fork 11 [(40, fork 12 [(30, leaf)])]), (40, fork 4 [(23, fork 12 [(14, leaf)])])])])]), (47, fork 9 [(45, fork 10 [(43, fork 0 [(19, fork 11 [(44, fork 12 [(30, leaf)])]), (44, fork 4 [(19, fork 12 [(14, leaf)])])])])])])])]), (45, fork 1 [(47, fork 5 [(37, fork 6 [(41, fork 8 [(57, fork 10 [(58, fork 0 [(19, fork 11 [(44, fork 12 [(30, leaf)])]), (44, fork 4 [(19, fork 12 [(14, leaf)])])])])])])])]), (57, fork 6 [(41, fork 5 [(55, fork 1 [(35, fork 2 [(47, fork 9 [(58, fork 0 [(31, fork 11 [(32, fork 12 [(30, leaf)])]), (32, fork 4 [(31, fork 12 [(14, leaf)])])])])]), (47, fork 9 [(45, fork 10 [(35, fork 0 [(19, fork 11 [(44, fork 12 [(30, leaf)])]), (44, fork 4 [(19, fork 12 [(14, leaf)])])])])])])]), (55, fork 3 [(41, fork 1 [(35, fork 2 [(39, fork 9 [(58, fork 0 [(31, fork 11 [(32, fork 12 [(30, leaf)])]), (32, fork 4 [(31, fork 12 [(14, leaf)])])])])]), (39, fork 9 [(37, fork 10 [(35, fork 0 [(27, fork 11 [(36, fork 12 [(30, leaf)])]), (36, fork 4 [(27, fork 12 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0002 : recipe0002.Good 0 608097 := by decide +kernel

-- (13,3) K12348060967
def recipe0003 : Recipe 15 where
  seeds := ![seed002, seed003, seed010, seed022, seed024, seed052, seed054, seed068, seed121, seed156, seed157, seed227, seed228, seed237, seed242]
  tree := fork 7 [(2, fork 1 [(46, fork 8 [(61, fork 3 [(11, fork 5 [(55, fork 6 [(14, fork 0 [(26, fork 11 [(33, fork 12 [(24, leaf)])]), (33, fork 2 [(26, fork 12 [(0, leaf)])])])])]), (55, fork 4 [(11, fork 6 [(6, fork 0 [(18, fork 11 [(33, fork 12 [(16, leaf)])]), (33, fork 2 [(18, fork 12 [(0, leaf)])])])])])])])]), (18, fork 1 [(19, fork 11 [(33, fork 12 [(16, fork 3 [(22, fork 4 [(30, fork 8 [(7, fork 9 [(6, fork 13 [(55, leaf)])])])]), (55, fork 4 [(26, fork 6 [(22, fork 8 [(61, fork 9 [(2, leaf)])])])])])])])]), (26, fork 1 [(27, fork 3 [(11, fork 11 [(33, fork 12 [(24, fork 5 [(18, fork 6 [(30, fork 8 [(61, fork 9 [(2, leaf)])])]), (30, fork 8 [(15, fork 9 [(14, fork 14 [(18, leaf)])])])])])])])]), (61, fork 3 [(11, fork 5 [(55, fork 6 [(15, fork 9 [(2, fork 1 [(46, fork 0 [(26, fork 11 [(33, fork 12 [(24, leaf)])]), (33, fork 2 [(26, fork 12 [(1, leaf)])])])]), (46, fork 10 [(2, fork 0 [(27, fork 11 [(33, fork 12 [(25, leaf)])]), (33, fork 2 [(27, fork 12 [(1, leaf)])])])])])])]), (55, fork 4 [(11, fork 6 [(7, fork 9 [(2, fork 1 [(46, fork 0 [(18, fork 11 [(33, fork 12 [(16, leaf)])]), (33, fork 2 [(18, fork 12 [(1, leaf)])])])]), (46, fork 10 [(2, fork 0 [(19, fork 11 [(33, fork 12 [(17, leaf)])]), (33, fork 2 [(19, fork 12 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0003 : recipe0003.Good 0 540923 := by decide +kernel

-- (13,4) K12353544247
def recipe0004 : Recipe 15 where
  seeds := ![seed003, seed010, seed018, seed022, seed052, seed068, seed096, seed156, seed157, seed199, seed213, seed228, seed242, seed246, seed248]
  tree := fork 3 [(9, fork 5 [(13, fork 6 [(51, fork 14 [(1, fork 4 [(28, fork 0 [(25, fork 7 [(12, fork 9 [(24, fork 10 [(52, leaf)])])])]), (52, fork 9 [(11, fork 0 [(25, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(25, fork 8 [(12, leaf)])])])])])])])]), (11, fork 2 [(9, fork 4 [(52, fork 5 [(61, fork 6 [(51, fork 14 [(1, fork 0 [(25, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(25, fork 8 [(14, leaf)])])])])])])]), (51, fork 14 [(3, fork 4 [(30, fork 0 [(27, fork 5 [(26, fork 7 [(14, fork 11 [(24, fork 12 [(52, leaf)])])])])]), (52, fork 5 [(61, fork 11 [(9, fork 0 [(27, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(27, fork 8 [(14, leaf)])])])])])])])]), (52, fork 2 [(9, fork 5 [(13, fork 6 [(51, fork 9 [(11, fork 14 [(1, fork 0 [(25, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(25, fork 8 [(12, leaf)])])])])])])]), (12, fork 0 [(46, fork 1 [(28, fork 5 [(13, fork 6 [(51, fork 9 [(14, fork 13 [(9, fork 14 [(4, leaf)])])])])])])]), (13, fork 6 [(51, fork 9 [(61, fork 13 [(9, fork 14 [(5, fork 0 [(29, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(29, fork 8 [(12, leaf)])])])])])])]), (51, fork 14 [(7, fork 5 [(13, fork 9 [(61, fork 13 [(9, fork 0 [(31, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 1 [(31, fork 8 [(12, leaf)])])])])]), (61, fork 11 [(13, fork 13 [(11, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0004 : recipe0004.Good 0 548975 := by decide +kernel

-- (13,5) K15034541173
def recipe0005 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed045, seed047, seed154, seed155, seed156, seed157, seed228, seed246]
  tree := fork 3 [(37, fork 4 [(35, fork 9 [(13, fork 10 [(3, fork 1 [(44, fork 2 [(31, fork 5 [(38, fork 6 [(45, fork 8 [(14, leaf)])])])]), (45, fork 5 [(54, fork 0 [(31, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 2 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0005 : recipe0005.Good 0 134503 := by decide +kernel

-- (13,6) K15036883175
def recipe0006 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed064, seed090, seed156, seed157, seed228, seed246]
  tree := fork 2 [(39, fork 3 [(43, fork 5 [(57, fork 0 [(31, fork 7 [(46, fork 8 [(30, fork 4 [(5, fork 6 [(60, fork 10 [(1, leaf)])]), (60, fork 9 [(5, fork 10 [(3, leaf)])])])])]), (46, fork 1 [(31, fork 8 [(14, fork 4 [(5, fork 6 [(60, fork 10 [(1, leaf)])]), (60, fork 9 [(5, fork 10 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0006 : recipe0006.Good 1 606823 := by decide +kernel

-- (13,7) K15045239015
def recipe0007 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed024, seed051, seed052, seed054, seed068, seed156, seed157]
  tree := fork 0 [(33, fork 9 [(61, fork 4 [(11, fork 6 [(39, fork 7 [(43, fork 8 [(15, fork 1 [(25, fork 10 [(46, fork 11 [(24, leaf)])]), (46, fork 2 [(25, fork 11 [(0, leaf)])])])])])]), (43, fork 1 [(17, fork 10 [(46, fork 11 [(16, fork 3 [(11, fork 6 [(39, fork 8 [(15, leaf)])]), (39, fork 5 [(11, fork 8 [(7, leaf)])])])])]), (46, fork 2 [(17, fork 11 [(0, fork 3 [(11, fork 6 [(39, fork 8 [(15, leaf)])]), (39, fork 5 [(11, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0007 : recipe0007.Good 0 541433 := by decide +kernel

-- (13,8) K15166909479
def recipe0008 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed025, seed051, seed064, seed155, seed157, seed223, seed228]
  tree := fork 6 [(61, fork 7 [(48, fork 8 [(14, fork 4 [(7, fork 9 [(56, fork 10 [(5, fork 0 [(37, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(37, fork 3 [(42, leaf)])])])])]), (56, fork 5 [(7, fork 10 [(1, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0008 : recipe0008.Good 1 118283 := by decide +kernel

-- (13,9) K15301917209
def recipe0009 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed156, seed157, seed223, seed228, seed246]
  tree := fork 2 [(37, fork 3 [(43, fork 4 [(61, fork 7 [(56, fork 8 [(5, fork 9 [(3, fork 0 [(31, fork 5 [(46, fork 6 [(30, leaf)])]), (46, fork 1 [(31, fork 6 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0009 : recipe0009.Good 1 115303 := by decide +kernel

-- (13,10) K15847854097
def recipe0010 : Recipe 12 where
  seeds := ![seed003, seed010, seed015, seed018, seed022, seed063, seed064, seed068, seed076, seed156, seed157, seed199]
  tree := fork 11 [(3, fork 4 [(52, fork 7 [(5, fork 0 [(31, fork 9 [(36, fork 10 [(28, fork 2 [(49, fork 3 [(51, fork 6 [(57, leaf)])]), (51, fork 5 [(49, fork 6 [(54, leaf)])])])])]), (36, fork 1 [(31, fork 10 [(4, fork 2 [(49, fork 3 [(51, fork 6 [(57, leaf)])]), (51, fork 5 [(49, fork 6 [(54, leaf)])])])])])])]), (54, fork 2 [(51, fork 5 [(57, fork 7 [(13, fork 8 [(52, fork 0 [(31, fork 9 [(36, fork 10 [(28, leaf)])]), (36, fork 1 [(31, fork 10 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0010 : recipe0010.Good 0 618597 := by decide +kernel

-- (13,11) K15857287433
def recipe0011 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed068, seed155, seed157, seed199]
  tree := fork 0 [(35, fork 3 [(31, fork 6 [(13, fork 7 [(48, fork 8 [(12, fork 9 [(3, fork 1 [(36, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0011 : recipe0011.Good 0 544549 := by decide +kernel

-- (13,12) K16106414311
def recipe0012 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed154, seed155, seed156, seed157, seed199]
  tree := fork 6 [(29, fork 11 [(3, fork 2 [(15, fork 7 [(32, fork 8 [(48, fork 10 [(12, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])]), (48, fork 9 [(32, fork 10 [(28, fork 0 [(17, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(17, fork 4 [(55, leaf)])])])])])]), (48, fork 5 [(15, fork 9 [(32, fork 10 [(28, fork 0 [(17, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(17, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0012 : recipe0012.Good 0 544341 := by decide +kernel

-- (13,13) K16106430695
def recipe0013 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed154, seed155, seed156, seed157, seed228]
  tree := fork 6 [(61, fork 11 [(1, fork 2 [(15, fork 7 [(32, fork 8 [(48, fork 10 [(14, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])]), (48, fork 9 [(32, fork 10 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])]), (48, fork 5 [(15, fork 9 [(32, fork 10 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0013 : recipe0013.Good 0 544339 := by decide +kernel

-- (13,14) K16106433575
def recipe0014 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed149, seed152, seed155, seed157, seed228]
  tree := fork 6 [(61, fork 11 [(1, fork 10 [(6, fork 2 [(15, fork 7 [(48, fork 8 [(14, fork 0 [(38, fork 1 [(46, fork 4 [(54, leaf)])]), (46, fork 3 [(38, fork 4 [(23, leaf)])])])])]), (48, fork 5 [(15, fork 8 [(56, fork 0 [(19, fork 3 [(38, fork 4 [(23, leaf)])]), (38, fork 1 [(19, fork 4 [(54, leaf)])])])])]), (54, fork 0 [(38, fork 1 [(23, fork 5 [(15, fork 7 [(48, fork 8 [(55, leaf)])])])])])]), (14, fork 2 [(15, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(38, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0014 : recipe0014.Good 0 577043 := by decide +kernel

-- (13,15) K16106448643
def recipe0015 : Recipe 13 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed051, seed052, seed068, seed154, seed155, seed156, seed157]
  tree := fork 8 [(61, fork 6 [(7, fork 3 [(30, fork 0 [(31, fork 9 [(48, fork 11 [(14, fork 1 [(39, fork 2 [(47, fork 5 [(11, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])]), (31, fork 9 [(32, fork 10 [(48, fork 12 [(14, fork 1 [(39, fork 2 [(46, fork 5 [(11, leaf)])]), (46, fork 4 [(39, fork 5 [(40, leaf)])])])])]), (48, fork 11 [(32, fork 12 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(11, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])]), (39, fork 5 [(11, fork 7 [(7, fork 2 [(46, fork 3 [(27, fork 9 [(32, fork 10 [(47, fork 12 [(14, leaf)])])])]), (47, fork 9 [(48, fork 0 [(27, fork 11 [(46, fork 12 [(24, leaf)])]), (46, fork 3 [(27, fork 12 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0015 : recipe0015.Good 0 544361 := by decide +kernel

-- (13,16) K16107210973
def recipe0016 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed064, seed154, seed155, seed156, seed157, seed228]
  tree := fork 6 [(61, fork 11 [(5, fork 2 [(15, fork 7 [(32, fork 8 [(48, fork 10 [(14, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(42, leaf)])])])])]), (48, fork 9 [(32, fork 10 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])]), (48, fork 5 [(15, fork 9 [(32, fork 10 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0016 : recipe0016.Good 1 85587 := by decide +kernel

-- (13,17) K16115060829
def recipe0017 : Recipe 11 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed064, seed068, seed156, seed157, seed228]
  tree := fork 6 [(57, fork 7 [(58, fork 10 [(1, fork 0 [(31, fork 8 [(32, fork 9 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])]), (32, fork 3 [(31, fork 9 [(14, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0017 : recipe0017.Good 0 607843 := by decide +kernel

-- (13,18) K16121201671
def recipe0018 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed051, seed052, seed054, seed064, seed068, seed156, seed157]
  tree := fork 8 [(57, fork 9 [(58, fork 3 [(11, fork 5 [(39, fork 6 [(43, fork 7 [(15, fork 0 [(27, fork 10 [(46, fork 11 [(24, leaf)])]), (46, fork 1 [(27, fork 11 [(0, leaf)])])])])])]), (43, fork 0 [(19, fork 10 [(46, fork 11 [(16, fork 2 [(11, fork 5 [(39, fork 7 [(15, leaf)])]), (39, fork 4 [(11, fork 7 [(7, leaf)])])])])]), (46, fork 1 [(19, fork 11 [(0, fork 2 [(11, fork 5 [(39, fork 7 [(15, leaf)])]), (39, fork 4 [(11, fork 7 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0018 : recipe0018.Good 0 606841 := by decide +kernel

-- (13,19) K16240368907
def recipe0019 : Recipe 13 where
  seeds := ![seed002, seed003, seed010, seed012, seed022, seed024, seed068, seed154, seed156, seed157, seed227, seed228, seed237]
  tree := fork 4 [(22, fork 1 [(19, fork 3 [(48, fork 5 [(30, fork 6 [(18, fork 8 [(6, fork 10 [(33, fork 11 [(16, fork 12 [(55, leaf)])])])])])])])]), (55, fork 6 [(61, fork 3 [(15, fork 7 [(48, fork 8 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(28, leaf)])]), (33, fork 2 [(30, fork 11 [(1, leaf)])])])]), (46, fork 9 [(14, fork 0 [(19, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(19, fork 11 [(1, leaf)])])])])])]), (48, fork 5 [(15, fork 8 [(6, fork 1 [(46, fork 0 [(22, fork 10 [(33, fork 11 [(16, leaf)])]), (33, fork 2 [(22, fork 11 [(1, leaf)])])])]), (46, fork 9 [(6, fork 0 [(19, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(19, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0019 : recipe0019.Good 0 542963 := by decide +kernel

-- (13,20) K16307461387
def recipe0020 : Recipe 13 where
  seeds := ![seed003, seed010, seed012, seed021, seed022, seed024, seed051, seed052, seed054, seed068, seed154, seed156, seed157]
  tree := fork 9 [(61, fork 6 [(7, fork 3 [(39, fork 4 [(43, fork 0 [(19, fork 11 [(46, fork 2 [(15, fork 10 [(48, fork 12 [(30, leaf)])]), (48, fork 5 [(15, fork 12 [(16, leaf)])])])]), (46, fork 1 [(19, fork 2 [(15, fork 10 [(48, fork 12 [(14, leaf)])]), (48, fork 5 [(15, fork 12 [(0, leaf)])])])])])])]), (39, fork 4 [(8, fork 0 [(46, fork 1 [(24, fork 2 [(11, fork 7 [(43, fork 8 [(14, fork 10 [(0, leaf)])])])])])]), (11, fork 7 [(43, fork 8 [(15, fork 10 [(48, fork 0 [(27, fork 11 [(46, fork 12 [(24, leaf)])]), (46, fork 1 [(27, fork 12 [(8, leaf)])])])])])]), (43, fork 8 [(7, fork 0 [(19, fork 11 [(46, fork 2 [(11, fork 10 [(48, fork 12 [(24, leaf)])]), (48, fork 5 [(11, fork 12 [(16, leaf)])])])]), (46, fork 1 [(19, fork 2 [(11, fork 10 [(48, fork 12 [(8, leaf)])]), (48, fork 5 [(11, fork 12 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0020 : recipe0020.Good 0 543353 := by decide +kernel

-- (13,21) K19865320725
def recipe0021 : Recipe 13 where
  seeds := ![seed002, seed003, seed007, seed009, seed010, seed021, seed022, seed051, seed052, seed068, seed071, seed156, seed157]
  tree := fork 0 [(31, fork 7 [(7, fork 9 [(29, fork 10 [(33, fork 11 [(32, fork 12 [(28, fork 2 [(17, fork 5 [(25, fork 6 [(43, leaf)])]), (25, fork 3 [(17, fork 6 [(11, leaf)])])])])])])])]), (32, fork 9 [(34, fork 10 [(33, fork 12 [(14, fork 4 [(25, fork 3 [(46, fork 6 [(11, fork 7 [(38, fork 8 [(31, leaf)])])])]), (31, fork 7 [(7, fork 2 [(25, fork 3 [(46, fork 6 [(11, leaf)])]), (46, fork 5 [(25, fork 6 [(43, leaf)])])])])])])])]), (33, fork 9 [(61, fork 3 [(43, fork 2 [(47, fork 5 [(11, fork 7 [(7, fork 1 [(31, fork 11 [(32, fork 12 [(28, leaf)])]), (32, fork 4 [(31, fork 12 [(14, leaf)])])])])])]), (47, fork 6 [(11, fork 7 [(39, fork 8 [(43, fork 1 [(25, fork 11 [(32, fork 12 [(24, leaf)])]), (32, fork 4 [(25, fork 12 [(14, leaf)])])])])]), (43, fork 5 [(11, fork 7 [(7, fork 1 [(31, fork 11 [(32, fork 12 [(28, leaf)])]), (32, fork 4 [(31, fork 12 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0021 : recipe0021.Good 0 542441 := by decide +kernel

def packets01 : List Packet :=
  [⟨6444729575, 0, 541673, _, recipe0000, checked0000⟩,
   ⟨7793545435, 0, 548371, _, recipe0001, checked0001⟩,
   ⟨12096410035, 0, 608097, _, recipe0002, checked0002⟩,
   ⟨12348060967, 0, 540923, _, recipe0003, checked0003⟩,
   ⟨12353544247, 0, 548975, _, recipe0004, checked0004⟩,
   ⟨15034541173, 0, 134503, _, recipe0005, checked0005⟩,
   ⟨15036883175, 1, 606823, _, recipe0006, checked0006⟩,
   ⟨15045239015, 0, 541433, _, recipe0007, checked0007⟩,
   ⟨15166909479, 1, 118283, _, recipe0008, checked0008⟩,
   ⟨15301917209, 1, 115303, _, recipe0009, checked0009⟩,
   ⟨15847854097, 0, 618597, _, recipe0010, checked0010⟩,
   ⟨15857287433, 0, 544549, _, recipe0011, checked0011⟩,
   ⟨16106414311, 0, 544341, _, recipe0012, checked0012⟩,
   ⟨16106430695, 0, 544339, _, recipe0013, checked0013⟩,
   ⟨16106433575, 0, 577043, _, recipe0014, checked0014⟩,
   ⟨16106448643, 0, 544361, _, recipe0015, checked0015⟩,
   ⟨16107210973, 1, 85587, _, recipe0016, checked0016⟩,
   ⟨16115060829, 0, 607843, _, recipe0017, checked0017⟩,
   ⟨16121201671, 0, 606841, _, recipe0018, checked0018⟩,
   ⟨16240368907, 0, 542963, _, recipe0019, checked0019⟩,
   ⟨16307461387, 0, 543353, _, recipe0020, checked0020⟩,
   ⟨19865320725, 0, 542441, _, recipe0021, checked0021⟩]

end QubitSettings.Seven.Census.Thirteen
