import QubitMeasurements.Seven.ThirteenCases01

/-!
# Thirteen contacts, local IDs 22 through 50
-/

namespace QubitSettings.Seven.Census.Thirteen

-- (13,22) K20266883869
def recipe0022 : Recipe 15 where
  seeds := ![seed003, seed010, seed018, seed022, seed024, seed052, seed054, seed068, seed121, seed156, seed157, seed228, seed229, seed237, seed242]
  tree := fork 7 [(2, fork 0 [(46, fork 8 [(61, fork 2 [(18, fork 3 [(52, fork 4 [(26, fork 6 [(6, fork 11 [(16, fork 12 [(51, leaf)])])])])]), (51, fork 11 [(0, fork 1 [(18, fork 3 [(52, fork 4 [(26, fork 6 [(6, leaf)])])]), (26, fork 3 [(11, fork 5 [(18, fork 6 [(14, leaf)])])])])])])])]), (18, fork 0 [(19, fork 11 [(16, fork 12 [(51, fork 3 [(22, fork 4 [(30, fork 8 [(7, fork 9 [(6, fork 13 [(52, leaf)])])])]), (52, fork 4 [(26, fork 6 [(22, fork 8 [(61, fork 9 [(2, leaf)])])])])])])])]), (26, fork 0 [(27, fork 2 [(18, fork 3 [(52, fork 6 [(30, fork 8 [(61, fork 9 [(2, fork 11 [(16, fork 12 [(51, leaf)])])])])])]), (51, fork 3 [(11, fork 11 [(24, fork 5 [(18, fork 6 [(30, fork 8 [(61, fork 9 [(2, leaf)])])]), (30, fork 8 [(15, fork 9 [(14, fork 14 [(18, leaf)])])])])])])])]), (61, fork 3 [(11, fork 2 [(51, fork 5 [(52, fork 6 [(15, fork 11 [(1, fork 0 [(27, fork 9 [(46, fork 10 [(26, leaf)])]), (46, fork 1 [(27, fork 10 [(2, leaf)])])])])])])]), (52, fork 6 [(7, fork 9 [(2, fork 0 [(46, fork 2 [(18, fork 4 [(26, fork 11 [(16, fork 12 [(51, leaf)])])]), (51, fork 1 [(18, fork 4 [(11, fork 11 [(1, leaf)])])])])]), (46, fork 10 [(2, fork 2 [(19, fork 4 [(27, fork 11 [(17, fork 12 [(51, leaf)])])]), (51, fork 1 [(19, fork 4 [(11, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0022 : recipe0022.Good 0 548987 := by decide +kernel

-- (13,23) K20937994839
def recipe0023 : Recipe 15 where
  seeds := ![seed002, seed003, seed010, seed022, seed052, seed068, seed156, seed157, seed199, seed213, seed227, seed228, seed242, seed246, seed248]
  tree := fork 3 [(9, fork 0 [(33, fork 5 [(13, fork 14 [(1, fork 4 [(28, fork 1 [(25, fork 6 [(12, fork 8 [(24, fork 9 [(55, leaf)])])])]), (55, fork 8 [(11, fork 1 [(25, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 2 [(25, fork 7 [(12, leaf)])])])])])])])]), (11, fork 14 [(3, fork 4 [(30, fork 1 [(27, fork 5 [(26, fork 6 [(14, fork 10 [(33, fork 11 [(24, fork 12 [(55, leaf)])])])])])]), (55, fork 5 [(61, fork 6 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(24, leaf)])]), (33, fork 2 [(30, fork 11 [(9, leaf)])])])]), (46, fork 7 [(14, fork 0 [(27, fork 10 [(33, fork 11 [(25, leaf)])]), (33, fork 2 [(27, fork 11 [(9, leaf)])])])])])])])]), (55, fork 14 [(7, fork 5 [(13, fork 0 [(33, fork 8 [(61, fork 13 [(9, fork 1 [(29, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 2 [(29, fork 7 [(12, leaf)])])])])])]), (29, fork 0 [(31, fork 6 [(46, fork 7 [(28, fork 8 [(61, fork 10 [(13, fork 13 [(25, leaf)])])])])])]), (61, fork 13 [(11, fork 6 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(28, leaf)])]), (33, fork 2 [(30, fork 11 [(13, leaf)])])])]), (46, fork 7 [(14, fork 0 [(31, fork 10 [(33, fork 11 [(29, leaf)])]), (33, fork 2 [(31, fork 11 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0023 : recipe0023.Good 0 540911 := by decide +kernel

-- (13,24) K22048541213
def recipe0024 : Recipe 11 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed064, seed066, seed157, seed223, seed228]
  tree := fork 8 [(14, fork 9 [(56, fork 10 [(5, fork 0 [(33, fork 1 [(35, fork 6 [(61, fork 2 [(36, fork 3 [(44, fork 5 [(53, leaf)])]), (44, fork 4 [(36, fork 5 [(23, leaf)])])])])]), (35, fork 6 [(34, fork 7 [(33, fork 2 [(36, fork 3 [(46, fork 5 [(53, leaf)])]), (46, fork 4 [(36, fork 5 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0024 : recipe0024.Good 1 116611 := by decide +kernel

-- (13,25) K24160288017
def recipe0025 : Recipe 12 where
  seeds := ![seed003, seed007, seed009, seed010, seed021, seed022, seed068, seed154, seed155, seed156, seed157, seed228]
  tree := fork 6 [(61, fork 11 [(1, fork 3 [(30, fork 0 [(31, fork 7 [(48, fork 9 [(14, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])]), (31, fork 7 [(32, fork 8 [(48, fork 10 [(14, fork 1 [(39, fork 2 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(39, fork 5 [(40, leaf)])])])])]), (48, fork 9 [(32, fork 10 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(55, leaf)])]), (47, fork 4 [(39, fork 5 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0025 : recipe0025.Good 0 544355 := by decide +kernel

-- (13,26) K24578624269
def recipe0026 : Recipe 15 where
  seeds := ![seed006, seed007, seed009, seed017, seed018, seed021, seed022, seed041, seed042, seed045, seed047, seed091, seed155, seed157, seed186]
  tree := fork 13 [(14, fork 11 [(3, fork 12 [(48, fork 0 [(29, fork 1 [(39, fork 2 [(46, fork 4 [(13, fork 6 [(55, fork 9 [(5, leaf)])]), (55, fork 8 [(13, fork 9 [(53, leaf)])])])]), (46, fork 5 [(39, fork 4 [(13, fork 6 [(40, fork 9 [(5, leaf)])]), (40, fork 8 [(13, fork 9 [(42, leaf)])])])])]), (39, fork 2 [(44, fork 6 [(55, fork 7 [(13, fork 9 [(37, fork 10 [(46, leaf)])])])]), (46, fork 7 [(29, fork 4 [(44, fork 6 [(55, fork 9 [(37, leaf)])]), (55, fork 8 [(44, fork 9 [(53, leaf)])])])])]), (42, fork 1 [(46, fork 3 [(29, fork 4 [(40, fork 5 [(53, fork 8 [(5, leaf)])])])])]), (46, fork 3 [(29, fork 5 [(39, fork 4 [(40, fork 8 [(44, fork 9 [(42, leaf)])]), (44, fork 6 [(40, fork 9 [(5, leaf)])])])]), (39, fork 7 [(29, fork 4 [(40, fork 8 [(44, fork 9 [(53, leaf)])]), (44, fork 6 [(40, fork 9 [(37, leaf)])])])])])])]), (42, fork 1 [(46, fork 3 [(29, fork 4 [(40, fork 5 [(53, fork 8 [(5, fork 12 [(21, fork 14 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0026 : recipe0026.Good 0 159493 := by decide +kernel

-- (13,27) K24700289767
def recipe0027 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed155, seed157, seed199, seed204]
  tree := fork 7 [(5, fork 0 [(17, fork 3 [(48, fork 4 [(36, fork 5 [(23, fork 6 [(44, fork 9 [(4, fork 10 [(19, fork 11 [(35, leaf)])])])])])])]), (35, fork 10 [(3, fork 3 [(15, fork 8 [(48, fork 9 [(12, fork 1 [(36, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])]), (48, fork 6 [(15, fork 9 [(4, fork 1 [(17, fork 4 [(36, fork 5 [(23, leaf)])]), (36, fork 2 [(17, fork 5 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0027 : recipe0027.Good 0 544533 := by decide +kernel

-- (13,28) K24763199591
def recipe0028 : Recipe 11 where
  seeds := ![seed009, seed013, seed022, seed023, seed064, seed068, seed154, seed155, seed156, seed157, seed199]
  tree := fork 2 [(55, fork 4 [(57, fork 5 [(5, fork 10 [(27, fork 0 [(17, fork 9 [(28, fork 1 [(15, fork 6 [(48, fork 8 [(46, leaf)])]), (48, fork 3 [(15, fork 8 [(36, leaf)])])])]), (46, fork 1 [(15, fork 6 [(36, fork 7 [(17, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0028 : recipe0028.Good 0 609365 := by decide +kernel

-- (13,29) K24763200551
def recipe0029 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed022, seed064, seed068, seed156, seed157, seed199, seed228, seed246]
  tree := fork 1 [(47, fork 3 [(55, fork 4 [(57, fork 5 [(5, fork 8 [(58, fork 10 [(1, fork 0 [(31, fork 6 [(36, fork 7 [(28, leaf)])]), (36, fork 2 [(31, fork 7 [(12, leaf)])])])])]), (58, fork 9 [(5, fork 10 [(3, fork 0 [(31, fork 6 [(36, fork 7 [(30, leaf)])]), (36, fork 2 [(31, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0029 : recipe0029.Good 0 607335 := by decide +kernel

-- (13,30) K24775032867
def recipe0030 : Recipe 13 where
  seeds := ![seed006, seed007, seed009, seed010, seed013, seed023, seed024, seed045, seed047, seed134, seed140, seed155, seed157]
  tree := fork 4 [(15, fork 3 [(31, fork 9 [(60, fork 11 [(50, fork 12 [(14, fork 0 [(34, fork 1 [(39, fork 2 [(40, fork 7 [(58, leaf)])])]), (39, fork 2 [(44, fork 7 [(37, fork 8 [(34, leaf)])])])])])])])]), (50, fork 12 [(2, fork 0 [(34, fork 7 [(58, fork 1 [(19, fork 5 [(40, fork 6 [(31, fork 9 [(23, fork 10 [(39, leaf)])])])]), (39, fork 9 [(60, fork 2 [(19, fork 5 [(40, fork 6 [(31, leaf)])]), (40, fork 3 [(19, fork 6 [(15, leaf)])])])])])]), (39, fork 7 [(37, fork 8 [(34, fork 9 [(60, fork 2 [(19, fork 5 [(44, fork 6 [(31, leaf)])]), (44, fork 3 [(19, fork 6 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0030 : recipe0030.Good 0 397105 := by decide +kernel

-- (13,31) K24967790675
def recipe0031 : Recipe 13 where
  seeds := ![seed006, seed007, seed009, seed013, seed021, seed022, seed023, seed040, seed134, seed140, seed155, seed157, seed161]
  tree := fork 3 [(15, fork 8 [(59, fork 11 [(14, fork 0 [(34, fork 7 [(61, fork 10 [(50, fork 1 [(27, fork 2 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(27, fork 5 [(40, leaf)])])])])]), (46, fork 4 [(27, fork 5 [(40, fork 7 [(44, fork 10 [(19, fork 12 [(34, leaf)])])])])])])])]), (50, fork 0 [(34, fork 7 [(61, fork 11 [(2, fork 6 [(15, fork 8 [(59, fork 1 [(19, fork 4 [(27, fork 5 [(40, leaf)])]), (27, fork 2 [(19, fork 5 [(55, leaf)])])])]), (40, fork 1 [(19, fork 4 [(55, fork 8 [(23, fork 9 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0031 : recipe0031.Good 1 806673 := by decide +kernel

-- (13,32) K24998073155
def recipe0032 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed064, seed115, seed156, seed157, seed223, seed228, seed231]
  tree := fork 2 [(37, fork 3 [(20, fork 0 [(19, fork 4 [(30, fork 5 [(18, fork 6 [(5, fork 7 [(4, fork 9 [(16, fork 11 [(43, leaf)])])])])])])]), (43, fork 9 [(56, fork 0 [(19, fork 7 [(46, fork 4 [(15, fork 5 [(61, fork 8 [(30, fork 10 [(5, leaf)])])]), (30, fork 5 [(18, fork 6 [(15, fork 10 [(20, leaf)])])])])]), (46, fork 1 [(19, fork 4 [(14, fork 5 [(6, fork 6 [(15, fork 10 [(4, leaf)])])]), (15, fork 5 [(61, fork 8 [(14, fork 10 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0032 : recipe0032.Good 1 115315 := by decide +kernel

-- (13,33) K27198292007
def recipe0033 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed064, seed068, seed147, seed156, seed157]
  tree := fork 4 [(7, fork 5 [(57, fork 6 [(58, fork 7 [(63, fork 8 [(32, fork 9 [(30, fork 0 [(19, fork 2 [(27, fork 3 [(43, leaf)])]), (27, fork 1 [(19, fork 3 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0033 : recipe0033.Good 0 2704969 := by decide +kernel

-- (13,34) K27380445783
def recipe0034 : Recipe 13 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed156, seed157, seed227, seed228, seed242]
  tree := fork 4 [(11, fork 5 [(39, fork 6 [(30, fork 1 [(27, fork 7 [(26, fork 8 [(14, fork 10 [(33, fork 11 [(24, fork 12 [(43, leaf)])])])])])]), (43, fork 7 [(61, fork 8 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(24, leaf)])]), (33, fork 2 [(30, fork 11 [(1, leaf)])])])]), (46, fork 9 [(14, fork 0 [(27, fork 10 [(33, fork 11 [(25, leaf)])]), (33, fork 2 [(27, fork 11 [(1, leaf)])])])])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 7 [(61, fork 8 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(28, leaf)])]), (33, fork 2 [(30, fork 11 [(1, leaf)])])])]), (46, fork 9 [(14, fork 0 [(31, fork 10 [(33, fork 11 [(17, leaf)])]), (33, fork 2 [(31, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0034 : recipe0034.Good 0 541419 := by decide +kernel

-- (13,35) K27413992263
def recipe0035 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed051, seed052, seed068, seed156, seed157, seed228, seed242]
  tree := fork 2 [(51, fork 4 [(11, fork 5 [(39, fork 6 [(30, fork 0 [(27, fork 7 [(26, fork 8 [(14, fork 10 [(24, fork 11 [(43, leaf)])])])])]), (43, fork 7 [(61, fork 10 [(1, fork 0 [(27, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(27, fork 9 [(14, leaf)])])])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 7 [(61, fork 10 [(1, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0035 : recipe0035.Good 0 549483 := by decide +kernel

-- (13,36) K27413999943
def recipe0036 : Recipe 13 where
  seeds := ![seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed076, seed119, seed156, seed157, seed228, seed242]
  tree := fork 3 [(9, fork 4 [(39, fork 5 [(41, fork 6 [(50, fork 7 [(11, fork 8 [(1, fork 0 [(27, fork 9 [(44, fork 10 [(24, leaf)])]), (44, fork 1 [(27, fork 10 [(12, leaf)])])])])])])])]), (11, fork 4 [(39, fork 8 [(49, fork 5 [(30, fork 0 [(27, fork 6 [(26, fork 9 [(14, fork 11 [(24, fork 12 [(41, leaf)])])])])]), (41, fork 6 [(50, fork 11 [(9, fork 0 [(27, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(27, fork 10 [(14, leaf)])])])])])])])]), (41, fork 6 [(50, fork 4 [(6, fork 0 [(44, fork 1 [(30, fork 2 [(39, fork 7 [(14, fork 8 [(7, fork 11 [(12, leaf)])])])])])]), (7, fork 2 [(39, fork 7 [(49, fork 11 [(1, fork 0 [(31, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(31, fork 10 [(6, leaf)])])])])])]), (39, fork 7 [(11, fork 8 [(7, fork 11 [(9, fork 0 [(27, fork 9 [(44, fork 10 [(30, leaf)])]), (44, fork 1 [(27, fork 10 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0036 : recipe0036.Good 0 545387 := by decide +kernel

-- (13,37) K28098101255
def recipe0037 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed040, seed133, seed154, seed156, seed157, seed227, seed228, seed277, seed278]
  tree := fork 3 [(61, fork 4 [(11, fork 5 [(50, fork 6 [(10, fork 1 [(25, fork 0 [(26, fork 8 [(9, fork 10 [(46, fork 11 [(24, leaf)])])])]), (46, fork 11 [(7, fork 0 [(26, fork 8 [(41, fork 9 [(25, leaf)])]), (41, fork 2 [(26, fork 9 [(9, leaf)])])])])]), (46, fork 7 [(10, fork 11 [(7, fork 0 [(31, fork 8 [(41, fork 9 [(25, leaf)])]), (41, fork 2 [(31, fork 9 [(9, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0037 : recipe0037.Good 1 788715 := by decide +kernel

-- (13,38) K31440515667
def recipe0038 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed040, seed064, seed066, seed083, seed090, seed157]
  tree := fork 6 [(34, fork 9 [(3, fork 10 [(0, fork 4 [(15, fork 5 [(5, fork 7 [(33, fork 0 [(17, fork 2 [(39, fork 3 [(42, leaf)])]), (39, fork 1 [(17, fork 3 [(55, leaf)])])])])]), (42, fork 0 [(17, fork 2 [(55, fork 5 [(21, fork 7 [(23, fork 8 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0038 : recipe0038.Good 1 607893 := by decide +kernel

-- (13,39) K31708966995
def recipe0039 : Recipe 11 where
  seeds := ![seed007, seed009, seed013, seed023, seed045, seed068, seed154, seed155, seed156, seed157, seed228]
  tree := fork 0 [(39, fork 4 [(59, fork 5 [(61, fork 10 [(1, fork 1 [(23, fork 9 [(30, fork 2 [(15, fork 6 [(54, fork 8 [(40, leaf)])]), (54, fork 3 [(15, fork 8 [(32, leaf)])])])]), (40, fork 2 [(15, fork 6 [(32, fork 7 [(23, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0039 : recipe0039.Good 0 659027 := by decide +kernel

-- (13,40) K31708967235
def recipe0040 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed064, seed068, seed156, seed157, seed199]
  tree := fork 4 [(15, fork 5 [(57, fork 6 [(5, fork 7 [(32, fork 8 [(28, fork 9 [(3, fork 0 [(17, fork 2 [(39, fork 3 [(23, leaf)])]), (39, fork 1 [(17, fork 3 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0040 : recipe0040.Good 0 607829 := by decide +kernel

-- (13,41) K31713145155
def recipe0041 : Recipe 9 where
  seeds := ![seed003, seed009, seed010, seed016, seed040, seed063, seed064, seed090, seed105]
  tree := fork 0 [(32, fork 1 [(43, fork 2 [(30, fork 3 [(8, fork 4 [(4, fork 5 [(14, fork 6 [(54, fork 7 [(11, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0041 : recipe0041.Good 1 2724964 := by decide +kernel

-- (13,42) K31744610357
def recipe0042 : Recipe 9 where
  seeds := ![seed007, seed009, seed010, seed035, seed040, seed063, seed064, seed157, seed169]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(31, fork 3 [(11, fork 4 [(60, fork 5 [(49, fork 6 [(50, fork 7 [(8, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0042 : recipe0042.Good 1 857641 := by decide +kernel

-- (13,43) K41071716413
def recipe0043 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed022, seed029, seed052, seed068, seed150, seed156, seed157, seed228, seed242]
  tree := fork 2 [(51, fork 3 [(11, fork 4 [(56, fork 5 [(30, fork 0 [(27, fork 6 [(26, fork 8 [(14, fork 10 [(24, fork 11 [(52, leaf)])])])])]), (52, fork 6 [(61, fork 10 [(1, fork 0 [(27, fork 8 [(38, fork 9 [(30, leaf)])]), (38, fork 1 [(27, fork 9 [(14, leaf)])])])])])])]), (52, fork 4 [(7, fork 6 [(61, fork 7 [(11, fork 10 [(1, fork 0 [(27, fork 8 [(38, fork 9 [(30, leaf)])]), (38, fork 1 [(27, fork 9 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0043 : recipe0043.Good 0 581739 := by decide +kernel

-- (13,44) K47316207051
def recipe0044 : Recipe 9 where
  seeds := ![seed021, seed022, seed031, seed035, seed040, seed061, seed089, seed090, seed123]
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(14, fork 3 [(57, fork 4 [(13, fork 5 [(48, fork 6 [(34, fork 7 [(18, fork 8 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0044 : recipe0044.Good 2 1870598 := by decide +kernel

-- (13,45) K49947873713
def recipe0045 : Recipe 10 where
  seeds := ![seed009, seed045, seed047, seed154, seed155, seed156, seed157, seed228, seed246, seed272]
  tree := fork 1 [(37, fork 2 [(35, fork 7 [(13, fork 8 [(3, fork 9 [(63, fork 0 [(44, fork 3 [(38, fork 4 [(45, fork 6 [(14, leaf)])])]), (45, fork 3 [(54, fork 5 [(44, fork 6 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0045 : recipe0045.Good 0 2231623 := by decide +kernel

-- (13,46) K58251555355
def recipe0046 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed051, seed068, seed155, seed157, seed199, seed214]
  tree := fork 6 [(13, fork 7 [(48, fork 8 [(12, fork 0 [(25, fork 2 [(44, fork 4 [(9, fork 5 [(36, fork 9 [(27, fork 10 [(35, leaf)])])])])]), (35, fork 5 [(7, fork 9 [(3, fork 1 [(25, fork 2 [(44, fork 4 [(9, leaf)])]), (44, fork 3 [(25, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0046 : recipe0046.Good 0 544525 := by decide +kernel

-- (13,47) K58262159387
def recipe0047 : Recipe 14 where
  seeds := ![seed002, seed003, seed010, seed022, seed052, seed068, seed076, seed119, seed156, seed157, seed227, seed228, seed240, seed242]
  tree := fork 5 [(26, fork 1 [(27, fork 3 [(11, fork 4 [(30, fork 7 [(49, fork 8 [(14, fork 10 [(33, fork 11 [(24, fork 13 [(50, leaf)])])])])])])])]), (50, fork 7 [(1, fork 0 [(33, fork 3 [(9, fork 4 [(7, fork 6 [(49, fork 1 [(25, fork 8 [(38, fork 9 [(24, leaf)])]), (38, fork 2 [(25, fork 9 [(12, leaf)])])])])])])]), (7, fork 3 [(54, fork 6 [(49, fork 8 [(6, fork 1 [(38, fork 0 [(30, fork 10 [(33, fork 11 [(24, leaf)])]), (33, fork 2 [(30, fork 11 [(1, leaf)])])])]), (38, fork 9 [(6, fork 0 [(27, fork 10 [(33, fork 11 [(25, leaf)])]), (33, fork 2 [(27, fork 11 [(1, leaf)])])])])])])]), (25, fork 0 [(27, fork 8 [(38, fork 9 [(24, fork 4 [(7, fork 3 [(54, fork 6 [(49, fork 10 [(1, leaf)])])]), (54, fork 6 [(11, fork 10 [(9, fork 12 [(7, leaf)])])])])])])]), (49, fork 3 [(11, fork 4 [(7, fork 8 [(14, fork 1 [(38, fork 0 [(26, fork 10 [(33, fork 11 [(24, leaf)])]), (33, fork 2 [(26, fork 11 [(1, leaf)])])])]), (38, fork 9 [(14, fork 0 [(27, fork 10 [(33, fork 11 [(25, leaf)])]), (33, fork 2 [(27, fork 11 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0047 : recipe0047.Good 0 545003 := by decide +kernel

-- (13,48) K58267312907
def recipe0048 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed040, seed051, seed053, seed064, seed066, seed083, seed157]
  tree := fork 8 [(34, fork 11 [(0, fork 5 [(21, fork 0 [(17, fork 2 [(55, fork 4 [(42, fork 7 [(7, fork 9 [(23, fork 10 [(60, leaf)])])])])])]), (60, fork 9 [(33, fork 0 [(17, fork 2 [(27, fork 3 [(21, fork 4 [(42, fork 7 [(7, leaf)])]), (42, fork 6 [(21, fork 7 [(15, leaf)])])])]), (27, fork 1 [(17, fork 3 [(11, fork 6 [(55, fork 7 [(15, leaf)])]), (55, fork 4 [(11, fork 7 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0048 : recipe0048.Good 1 607897 := by decide +kernel

-- (13,49) K58522796057
def recipe0049 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed022, seed045, seed154, seed156, seed157, seed227, seed228, seed246]
  tree := fork 3 [(55, fork 4 [(59, fork 5 [(50, fork 10 [(3, fork 6 [(14, fork 1 [(46, fork 0 [(30, fork 8 [(45, fork 9 [(28, leaf)])]), (45, fork 2 [(30, fork 9 [(13, leaf)])])])]), (46, fork 7 [(14, fork 0 [(31, fork 8 [(45, fork 9 [(29, leaf)])]), (45, fork 2 [(31, fork 9 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0049 : recipe0049.Good 0 149735 := by decide +kernel

-- (13,50) K60132840471
def recipe0050 : Recipe 13 where
  seeds := ![seed006, seed007, seed009, seed011, seed023, seed035, seed040, seed063, seed134, seed140, seed157, seed163, seed166]
  tree := fork 5 [(9, fork 2 [(40, fork 3 [(15, fork 6 [(13, fork 10 [(8, fork 1 [(27, fork 0 [(39, fork 7 [(57, fork 8 [(59, leaf)])])]), (39, fork 7 [(34, fork 8 [(35, fork 11 [(27, leaf)])])])])])])])]), (27, fork 0 [(39, fork 2 [(19, fork 6 [(37, fork 10 [(26, fork 4 [(9, fork 3 [(15, fork 7 [(57, fork 8 [(59, leaf)])])]), (15, fork 7 [(49, fork 8 [(48, fork 12 [(9, leaf)])])])])])])])]), (57, fork 0 [(34, fork 3 [(49, fork 6 [(61, fork 10 [(2, fork 1 [(19, fork 4 [(40, fork 8 [(23, fork 9 [(27, leaf)])])]), (27, fork 2 [(19, fork 4 [(9, fork 8 [(59, leaf)])])])])])])])]), (59, fork 0 [(35, fork 1 [(27, fork 2 [(23, fork 3 [(48, fork 4 [(9, fork 6 [(60, fork 7 [(57, fork 10 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0050 : recipe0050.Good 2 794385 := by decide +kernel

def packets02 : List Packet :=
  [⟨20266883869, 0, 548987, _, recipe0022, checked0022⟩,
   ⟨20937994839, 0, 540911, _, recipe0023, checked0023⟩,
   ⟨22048541213, 1, 116611, _, recipe0024, checked0024⟩,
   ⟨24160288017, 0, 544355, _, recipe0025, checked0025⟩,
   ⟨24578624269, 0, 159493, _, recipe0026, checked0026⟩,
   ⟨24700289767, 0, 544533, _, recipe0027, checked0027⟩,
   ⟨24763199591, 0, 609365, _, recipe0028, checked0028⟩,
   ⟨24763200551, 0, 607335, _, recipe0029, checked0029⟩,
   ⟨24775032867, 0, 397105, _, recipe0030, checked0030⟩,
   ⟨24967790675, 1, 806673, _, recipe0031, checked0031⟩,
   ⟨24998073155, 1, 115315, _, recipe0032, checked0032⟩,
   ⟨27198292007, 0, 2704969, _, recipe0033, checked0033⟩,
   ⟨27380445783, 0, 541419, _, recipe0034, checked0034⟩,
   ⟨27413992263, 0, 549483, _, recipe0035, checked0035⟩,
   ⟨27413999943, 0, 545387, _, recipe0036, checked0036⟩,
   ⟨28098101255, 1, 788715, _, recipe0037, checked0037⟩,
   ⟨31440515667, 1, 607893, _, recipe0038, checked0038⟩,
   ⟨31708966995, 0, 659027, _, recipe0039, checked0039⟩,
   ⟨31708967235, 0, 607829, _, recipe0040, checked0040⟩,
   ⟨31713145155, 1, 2724964, _, recipe0041, checked0041⟩,
   ⟨31744610357, 1, 857641, _, recipe0042, checked0042⟩,
   ⟨41071716413, 0, 581739, _, recipe0043, checked0043⟩,
   ⟨47316207051, 2, 1870598, _, recipe0044, checked0044⟩,
   ⟨49947873713, 0, 2231623, _, recipe0045, checked0045⟩,
   ⟨58251555355, 0, 544525, _, recipe0046, checked0046⟩,
   ⟨58262159387, 0, 545003, _, recipe0047, checked0047⟩,
   ⟨58267312907, 1, 607897, _, recipe0048, checked0048⟩,
   ⟨58522796057, 0, 149735, _, recipe0049, checked0049⟩,
   ⟨60132840471, 2, 794385, _, recipe0050, checked0050⟩]

end QubitSettings.Seven.Census.Thirteen
