import QubitMeasurements.Seven.ThirteenNext0136
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,152) K421141808467
def recipe0152 : Recipe 11 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed053, seed064, seed066, seed083, seed157, seed169]
  tree := fork 6 [(34, fork 4 [(21, fork 0 [(17, fork 2 [(42, fork 3 [(59, fork 5 [(7, fork 7 [(23, fork 8 [(60, fork 9 [(0, leaf)])])])])])])]), (60, fork 7 [(33, fork 1 [(17, fork 2 [(42, fork 3 [(27, fork 5 [(39, fork 9 [(24, fork 10 [(21, leaf)])])])])]), (21, fork 0 [(17, fork 2 [(42, fork 3 [(59, fork 5 [(7, fork 9 [(0, leaf)])])])])]), (42, fork 0 [(17, fork 3 [(11, fork 5 [(15, fork 9 [(10, fork 10 [(21, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0152 : recipe0152.Good 1 853657 := by decide +kernel

-- (13,153) K481086743397
def recipe0153 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed155, seed157, seed228, seed246]
  tree := fork 0 [(35, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(5, fork 9 [(3, fork 1 [(37, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(37, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0153 : recipe0153.Good 1 85767 := by decide +kernel

-- (13,154) K481137132903
def recipe0154 : Recipe 13 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed042, seed045, seed150, seed152, seed156, seed157, seed228, seed256]
  tree := fork 11 [(20, fork 0 [(47, fork 2 [(22, fork 3 [(52, fork 5 [(59, fork 7 [(43, fork 8 [(30, fork 9 [(6, fork 12 [(29, leaf)])])])])])])])]), (29, fork 8 [(30, fork 7 [(56, fork 9 [(6, fork 0 [(39, fork 1 [(47, fork 2 [(51, fork 4 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])]), (47, fork 3 [(39, fork 2 [(22, fork 5 [(51, fork 6 [(20, leaf)])]), (51, fork 4 [(22, fork 6 [(59, leaf)])])])])])])]), (39, fork 1 [(47, fork 7 [(56, fork 9 [(38, fork 10 [(30, fork 2 [(51, fork 4 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])])])])]), (56, fork 9 [(34, fork 10 [(30, fork 0 [(39, fork 1 [(47, fork 2 [(51, fork 4 [(54, fork 6 [(59, leaf)])]), (54, fork 5 [(51, fork 6 [(52, leaf)])])])]), (47, fork 3 [(39, fork 2 [(41, fork 5 [(51, fork 6 [(43, leaf)])]), (51, fork 4 [(41, fork 6 [(59, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0154 : recipe0154.Good 0 190019 := by decide +kernel

-- (13,155) K481137459303
def recipe0155 : Recipe 15 where
  seeds := ![seed003, seed009, seed010, seed012, seed013, seed023, seed024, seed042, seed045, seed092, seed094, seed154, seed155, seed156, seed157]
  tree := fork 8 [(5, fork 9 [(51, fork 10 [(53, fork 1 [(20, fork 0 [(21, fork 3 [(54, fork 5 [(47, fork 6 [(28, fork 13 [(6, leaf)])])])])]), (21, fork 5 [(46, fork 4 [(47, fork 3 [(29, fork 11 [(38, fork 14 [(28, leaf)])]), (38, fork 6 [(29, fork 14 [(6, leaf)])])])]), (47, fork 13 [(46, fork 3 [(29, fork 11 [(54, fork 14 [(28, leaf)])]), (54, fork 6 [(29, fork 14 [(20, leaf)])])])])]), (46, fork 2 [(21, fork 4 [(47, fork 3 [(29, fork 11 [(38, fork 14 [(12, leaf)])]), (38, fork 6 [(29, fork 14 [(6, leaf)])])])]), (29, fork 4 [(13, fork 11 [(38, fork 12 [(21, fork 14 [(12, leaf)])])])])]), (47, fork 0 [(21, fork 13 [(46, fork 3 [(13, fork 11 [(54, fork 14 [(28, leaf)])]), (54, fork 6 [(13, fork 14 [(20, leaf)])])])]), (46, fork 2 [(21, fork 3 [(13, fork 11 [(54, fork 14 [(12, leaf)])]), (54, fork 6 [(13, fork 14 [(6, leaf)])])])])])])])]), (20, fork 0 [(21, fork 3 [(54, fork 5 [(47, fork 6 [(28, fork 7 [(5, fork 9 [(22, fork 10 [(53, fork 13 [(6, leaf)])])])])])])])]), (21, fork 7 [(5, fork 9 [(23, fork 10 [(53, fork 5 [(46, fork 4 [(47, fork 3 [(29, fork 11 [(38, fork 14 [(28, leaf)])]), (38, fork 6 [(29, fork 14 [(6, leaf)])])])]), (47, fork 13 [(46, fork 3 [(29, fork 11 [(54, fork 14 [(28, leaf)])]), (54, fork 6 [(29, fork 14 [(20, leaf)])])])])])])])]), (53, fork 7 [(5, fork 9 [(3, fork 1 [(20, fork 0 [(21, fork 3 [(54, fork 5 [(47, fork 6 [(28, fork 13 [(6, leaf)])])])])]), (21, fork 5 [(46, fork 4 [(47, fork 3 [(29, fork 11 [(38, fork 14 [(28, leaf)])]), (38, fork 6 [(29, fork 14 [(6, leaf)])])])]), (47, fork 13 [(46, fork 3 [(29, fork 11 [(54, fork 14 [(28, leaf)])]), (54, fork 6 [(29, fork 14 [(20, leaf)])])])])]), (46, fork 2 [(21, fork 4 [(47, fork 3 [(29, fork 11 [(38, fork 14 [(14, leaf)])]), (38, fork 6 [(29, fork 14 [(6, leaf)])])])]), (29, fork 4 [(15, fork 11 [(38, fork 12 [(21, fork 14 [(14, leaf)])])])])]), (47, fork 0 [(21, fork 13 [(46, fork 3 [(15, fork 11 [(54, fork 14 [(28, leaf)])]), (54, fork 6 [(15, fork 14 [(20, leaf)])])])]), (46, fork 2 [(21, fork 3 [(15, fork 11 [(54, fork 14 [(14, leaf)])]), (54, fork 6 [(15, fork 14 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0155 : recipe0155.Good 0 142453 := by decide +kernel

-- (13,156) K489693646359
def recipe0156 : Recipe 12 where
  seeds := ![seed008, seed015, seed017, seed018, seed021, seed022, seed040, seed046, seed136, seed141, seed157, seed162]
  tree := fork 6 [(45, fork 4 [(27, fork 5 [(41, fork 8 [(59, fork 1 [(19, fork 2 [(50, fork 7 [(48, fork 10 [(18, fork 11 [(46, leaf)])])])]), (46, fork 0 [(19, fork 2 [(34, fork 7 [(61, fork 10 [(2, leaf)])])])])])])])]), (61, fork 0 [(48, fork 2 [(34, fork 10 [(2, fork 1 [(42, fork 3 [(41, fork 4 [(11, fork 8 [(43, fork 9 [(46, leaf)])])])]), (46, fork 3 [(45, fork 4 [(27, fork 5 [(42, fork 8 [(59, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0156 : recipe0156.Good 1 817921 := by decide +kernel

-- (13,157) K489743847699
def recipe0157 : Recipe 12 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed053, seed063, seed090, seed157, seed169, seed212, seed218]
  tree := fork 1 [(17, fork 2 [(40, fork 3 [(25, fork 4 [(29, fork 5 [(39, fork 7 [(19, fork 8 [(24, fork 9 [(23, fork 10 [(49, leaf)])])])])])])])]), (19, fork 2 [(40, fork 3 [(27, fork 4 [(60, fork 5 [(39, fork 6 [(17, fork 8 [(24, fork 9 [(23, fork 10 [(3, leaf)])])])])])])])]), (23, fork 2 [(40, fork 3 [(59, fork 5 [(5, fork 0 [(39, fork 6 [(29, fork 7 [(60, fork 8 [(28, fork 10 [(7, leaf)])])])])]), (7, fork 0 [(39, fork 4 [(5, fork 6 [(49, fork 7 [(3, fork 8 [(30, leaf)])])])])]), (39, fork 4 [(5, fork 6 [(17, fork 7 [(19, fork 8 [(24, fork 10 [(7, leaf)])])])])])])])]), (40, fork 3 [(9, fork 5 [(13, fork 6 [(29, fork 7 [(60, fork 0 [(24, fork 9 [(28, fork 10 [(8, fork 11 [(39, leaf)])])]), (39, fork 8 [(24, fork 9 [(23, fork 10 [(15, leaf)])])])])])]), (15, fork 0 [(39, fork 4 [(13, fork 6 [(49, fork 7 [(3, fork 8 [(8, fork 9 [(23, leaf)])])])])])]), (39, fork 4 [(13, fork 6 [(17, fork 7 [(19, fork 8 [(24, fork 9 [(23, fork 10 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0157 : recipe0157.Good 2 792093 := by decide +kernel

-- (13,158) K490750607687
def recipe0158 : Recipe 10 where
  seeds := ![seed009, seed040, seed063, seed064, seed088, seed090, seed155, seed157, seed195, seed205]
  tree := fork 1 [(5, fork 3 [(9, fork 5 [(11, fork 7 [(8, fork 8 [(63, fork 2 [(42, fork 4 [(40, fork 6 [(43, fork 9 [(49, leaf)])])]), (49, fork 0 [(42, fork 4 [(51, fork 6 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0158 : recipe0158.Good 1 2702341 := by decide +kernel

-- (13,159) K490750672967
def recipe0159 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed022, seed024, seed068, seed150, seed156, seed157, seed228, seed229, seed237]
  tree := fork 6 [(56, fork 3 [(22, fork 0 [(19, fork 4 [(30, fork 5 [(18, fork 7 [(6, fork 9 [(16, fork 10 [(51, fork 11 [(52, leaf)])])])])])])]), (52, fork 5 [(61, fork 7 [(6, fork 0 [(38, fork 2 [(22, fork 4 [(30, fork 9 [(16, fork 10 [(51, leaf)])])]), (51, fork 1 [(22, fork 4 [(15, fork 9 [(1, leaf)])])])])]), (38, fork 8 [(6, fork 2 [(19, fork 4 [(31, fork 9 [(17, fork 10 [(51, leaf)])])]), (51, fork 1 [(19, fork 4 [(15, fork 9 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0159 : recipe0159.Good 0 581747 := by decide +kernel

-- (13,160) K498384437287
def recipe0160 : Recipe 12 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed051, seed053, seed064, seed155, seed157, seed228]
  tree := fork 8 [(61, fork 11 [(1, fork 2 [(11, fork 0 [(27, fork 1 [(42, fork 6 [(55, fork 7 [(15, fork 9 [(48, fork 10 [(10, leaf)])])])])])]), (15, fork 6 [(7, fork 9 [(48, fork 10 [(14, fork 0 [(27, fork 1 [(46, fork 4 [(11, leaf)])]), (46, fork 3 [(27, fork 4 [(42, leaf)])])])])])]), (48, fork 10 [(30, fork 0 [(19, fork 3 [(27, fork 4 [(23, fork 5 [(42, fork 7 [(7, leaf)])]), (42, fork 6 [(23, fork 7 [(15, leaf)])])])]), (27, fork 1 [(19, fork 4 [(11, fork 6 [(55, fork 7 [(15, leaf)])]), (55, fork 5 [(11, fork 7 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0160 : recipe0160.Good 1 85531 := by decide +kernel

-- (13,161) K502563995655
def recipe0161 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed045, seed047, seed068, seed155, seed157]
  tree := fork 3 [(31, fork 8 [(61, fork 9 [(48, fork 10 [(14, fork 0 [(35, fork 6 [(59, fork 1 [(39, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(39, fork 5 [(40, leaf)])])])]), (39, fork 2 [(44, fork 5 [(55, fork 6 [(36, fork 7 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0161 : recipe0161.Good 0 675617 := by decide +kernel

-- (13,162) K506856604935
def recipe0162 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed052, seed068, seed156, seed157, seed227, seed228, seed242]
  tree := fork 3 [(51, fork 4 [(11, fork 5 [(7, fork 6 [(61, fork 7 [(14, fork 1 [(46, fork 0 [(30, fork 9 [(33, fork 10 [(24, leaf)])]), (33, fork 2 [(30, fork 10 [(1, leaf)])])])]), (46, fork 8 [(14, fork 0 [(27, fork 9 [(33, fork 10 [(25, leaf)])]), (33, fork 2 [(27, fork 10 [(1, leaf)])])])])])]), (30, fork 1 [(27, fork 6 [(26, fork 7 [(14, fork 9 [(33, fork 10 [(24, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0162 : recipe0162.Good 0 549099 := by decide +kernel

-- (13,163) K556416402353
def recipe0163 : Recipe 13 where
  seeds := ![seed003, seed010, seed018, seed022, seed052, seed064, seed068, seed096, seed156, seed157, seed199, seed210, seed213]
  tree := fork 3 [(9, fork 6 [(13, fork 7 [(51, fork 11 [(57, fork 4 [(28, fork 0 [(25, fork 8 [(12, fork 10 [(24, fork 12 [(52, leaf)])])])]), (52, fork 10 [(11, fork 0 [(25, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(25, fork 9 [(12, leaf)])])])])])])])]), (11, fork 4 [(52, fork 6 [(58, fork 2 [(9, fork 7 [(51, fork 11 [(57, fork 0 [(25, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 1 [(25, fork 9 [(12, leaf)])])])])]), (12, fork 0 [(46, fork 1 [(24, fork 5 [(9, fork 7 [(51, fork 11 [(14, leaf)])])])])]), (51, fork 5 [(9, fork 11 [(3, fork 0 [(27, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 1 [(27, fork 9 [(12, leaf)])])])])])])])]), (52, fork 6 [(5, fork 10 [(11, fork 2 [(9, fork 7 [(51, fork 11 [(57, fork 0 [(25, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(25, fork 9 [(12, leaf)])])])])]), (12, fork 0 [(46, fork 1 [(28, fork 5 [(9, fork 7 [(51, fork 11 [(4, leaf)])])])])]), (51, fork 5 [(9, fork 11 [(7, fork 0 [(31, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 1 [(31, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0163 : recipe0163.Good 0 614509 := by decide +kernel

-- (13,164) K565073462541
def recipe0164 : Recipe 10 where
  seeds := ![seed003, seed010, seed022, seed040, seed044, seed052, seed064, seed154, seed156, seed157]
  tree := fork 2 [(11, fork 3 [(37, fork 4 [(35, fork 5 [(7, fork 6 [(57, fork 7 [(48, fork 0 [(27, fork 8 [(46, fork 9 [(26, leaf)])]), (46, fork 1 [(27, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0164 : recipe0164.Good 1 608617 := by decide +kernel

-- (13,165) K565878754439
def recipe0165 : Recipe 11 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed051, seed052, seed133, seed154, seed156, seed157]
  tree := fork 4 [(61, fork 7 [(59, fork 8 [(50, fork 3 [(9, fork 5 [(39, fork 6 [(41, fork 0 [(25, fork 9 [(46, fork 10 [(26, leaf)])]), (46, fork 1 [(25, fork 10 [(14, leaf)])])])])]), (41, fork 2 [(9, fork 5 [(7, fork 0 [(31, fork 9 [(46, fork 10 [(30, leaf)])]), (46, fork 1 [(31, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0165 : recipe0165.Good 1 805481 := by decide +kernel

-- (13,166) K573931793165
def recipe0166 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed068, seed154, seed155, seed156, seed157, seed199]
  tree := fork 4 [(7, fork 5 [(29, fork 10 [(3, fork 6 [(32, fork 7 [(48, fork 9 [(12, fork 0 [(25, fork 1 [(46, fork 3 [(9, leaf)])]), (46, fork 2 [(25, fork 3 [(40, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(28, fork 0 [(25, fork 1 [(47, fork 3 [(9, leaf)])]), (47, fork 2 [(25, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0166 : recipe0166.Good 0 544333 := by decide +kernel

-- (13,167) K573965339405
def recipe0167 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed040, seed051, seed053, seed064, seed156, seed157]
  tree := fork 5 [(60, fork 8 [(57, fork 9 [(32, fork 10 [(30, fork 0 [(19, fork 2 [(27, fork 3 [(23, fork 4 [(43, fork 7 [(7, leaf)])]), (43, fork 6 [(23, fork 7 [(15, leaf)])])])]), (27, fork 1 [(19, fork 3 [(11, fork 6 [(55, fork 7 [(15, leaf)])]), (55, fork 4 [(11, fork 7 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0167 : recipe0167.Good 1 607833 := by decide +kernel

def packetsFrom0152To0167 : List Packet :=
  [⟨421141808467, 1, 853657, _, recipe0152, checked0152⟩,
   ⟨481086743397, 1, 85767, _, recipe0153, checked0153⟩,
   ⟨481137132903, 0, 190019, _, recipe0154, checked0154⟩,
   ⟨481137459303, 0, 142453, _, recipe0155, checked0155⟩,
   ⟨489693646359, 1, 817921, _, recipe0156, checked0156⟩,
   ⟨489743847699, 2, 792093, _, recipe0157, checked0157⟩,
   ⟨490750607687, 1, 2702341, _, recipe0158, checked0158⟩,
   ⟨490750672967, 0, 581747, _, recipe0159, checked0159⟩,
   ⟨498384437287, 1, 85531, _, recipe0160, checked0160⟩,
   ⟨502563995655, 0, 675617, _, recipe0161, checked0161⟩,
   ⟨506856604935, 0, 549099, _, recipe0162, checked0162⟩,
   ⟨556416402353, 0, 614509, _, recipe0163, checked0163⟩,
   ⟨565073462541, 1, 608617, _, recipe0164, checked0164⟩,
   ⟨565878754439, 1, 805481, _, recipe0165, checked0165⟩,
   ⟨573931793165, 0, 544333, _, recipe0166, checked0166⟩,
   ⟨573965339405, 1, 607833, _, recipe0167, checked0167⟩]

end QubitSettings.Seven.Census.Thirteen
