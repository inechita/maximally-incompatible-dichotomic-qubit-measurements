import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,200) K1151330160703
def recipe0200 : Recipe 10 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed064, seed154, seed156, seed157, seed228]
  tree := fork 2 [(51, fork 3 [(39, fork 4 [(43, fork 5 [(61, fork 6 [(48, fork 9 [(5, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0200 : recipe0200.Good 1 92771 := by decide +kernel

-- (13,201) K1155626303515
def recipe0201 : Recipe 13 where
  seeds := ![seed009, seed023, seed032, seed035, seed040, seed050, seed063, seed064, seed136, seed157, seed164, seed166, seed167]
  tree := fork 7 [(34, fork 2 [(49, fork 4 [(53, fork 8 [(35, fork 0 [(23, fork 1 [(42, fork 3 [(54, fork 5 [(50, fork 9 [(26, leaf)])])])]), (42, fork 3 [(11, fork 5 [(15, fork 9 [(10, fork 10 [(23, leaf)])])])])])])])]), (50, fork 1 [(15, fork 4 [(37, fork 9 [(26, fork 0 [(19, fork 3 [(27, fork 6 [(49, fork 8 [(51, fork 11 [(23, leaf)])])])]), (23, fork 2 [(19, fork 3 [(54, fork 6 [(34, fork 8 [(35, leaf)])])])])])])])]), (54, fork 0 [(23, fork 1 [(11, fork 2 [(27, fork 9 [(26, fork 5 [(37, fork 6 [(53, fork 8 [(52, fork 12 [(50, leaf)])])]), (50, fork 4 [(37, fork 6 [(34, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0201 : recipe0201.Good 1 865553 := by decide +kernel

-- (13,202) K1168315777467
def recipe0202 : Recipe 10 where
  seeds := ![seed010, seed016, seed035, seed040, seed044, seed063, seed064, seed089, seed090, seed157]
  tree := fork 1 [(56, fork 2 [(59, fork 5 [(49, fork 6 [(50, fork 9 [(0, fork 0 [(19, fork 3 [(37, fork 4 [(31, fork 7 [(3, leaf)])])]), (31, fork 3 [(5, fork 7 [(35, fork 8 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0202 : recipe0202.Good 1 889125 := by decide +kernel

-- (13,203) K1172539443783
def recipe0203 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed035, seed040, seed064, seed066, seed083, seed090]
  tree := fork 5 [(59, fork 7 [(34, fork 10 [(3, fork 4 [(15, fork 6 [(28, fork 8 [(33, fork 0 [(17, fork 2 [(39, fork 3 [(42, leaf)])]), (39, fork 1 [(17, fork 3 [(55, leaf)])])])])]), (42, fork 0 [(17, fork 2 [(55, fork 6 [(21, fork 8 [(23, fork 9 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0203 : recipe0203.Good 1 870036 := by decide +kernel

-- (13,204) K1172573979153
def recipe0204 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed035, seed040, seed064, seed156, seed157]
  tree := fork 4 [(15, fork 5 [(59, fork 6 [(60, fork 7 [(50, fork 8 [(32, fork 9 [(30, fork 0 [(19, fork 2 [(39, fork 3 [(23, leaf)])]), (39, fork 1 [(19, fork 3 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0204 : recipe0204.Good 1 869969 := by decide +kernel

-- (13,205) K1173679506613
def recipe0205 : Recipe 10 where
  seeds := ![seed003, seed009, seed010, seed018, seed022, seed068, seed150, seed156, seed157, seed228]
  tree := fork 1 [(47, fork 3 [(51, fork 4 [(52, fork 5 [(61, fork 6 [(56, fork 9 [(1, fork 0 [(31, fork 7 [(38, fork 8 [(30, leaf)])]), (38, fork 2 [(31, fork 8 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0205 : recipe0205.Good 0 582755 := by decide +kernel

-- (13,206) K1237030536039
def recipe0206 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed064, seed068, seed152, seed157, seed173]
  tree := fork 7 [(5, fork 9 [(4, fork 0 [(35, fork 3 [(31, fork 6 [(57, fork 8 [(56, fork 1 [(36, fork 2 [(44, fork 5 [(52, leaf)])]), (44, fork 4 [(36, fork 5 [(43, leaf)])])])])])]), (43, fork 1 [(44, fork 3 [(23, fork 4 [(52, fork 6 [(41, fork 8 [(40, fork 10 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0206 : recipe0206.Good 0 640801 := by decide +kernel

-- (13,207) K1241258395107
def recipe0207 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed066, seed157, seed223, seed228, seed246]
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(14, fork 7 [(56, fork 8 [(5, fork 9 [(3, fork 0 [(36, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(36, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0207 : recipe0207.Good 1 116359 := by decide +kernel

-- (13,208) K1243529481483
def recipe0208 : Recipe 10 where
  seeds := ![seed009, seed016, seed019, seed031, seed035, seed040, seed064, seed066, seed090, seed100]
  tree := fork 1 [(24, fork 4 [(59, fork 5 [(5, fork 0 [(16, fork 2 [(33, fork 3 [(30, fork 6 [(50, fork 8 [(26, fork 9 [(17, leaf)])])])])]), (17, fork 2 [(32, fork 3 [(62, fork 6 [(34, fork 7 [(16, fork 8 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0208 : recipe0208.Good 1 1934532 := by decide +kernel

-- (13,209) K1245555212647
def recipe0209 : Recipe 9 where
  seeds := ![seed007, seed009, seed010, seed040, seed063, seed064, seed090, seed157, seed195]
  tree := fork 0 [(39, fork 1 [(43, fork 2 [(31, fork 3 [(5, fork 4 [(49, fork 5 [(54, fork 6 [(11, fork 7 [(8, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0209 : recipe0209.Good 1 2692645 := by decide +kernel

-- (13,210) K1245616275943
def recipe0210 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed040, seed064, seed066, seed083, seed114, seed157, seed228]
  tree := fork 6 [(34, fork 5 [(21, fork 0 [(17, fork 2 [(55, fork 4 [(42, fork 7 [(23, fork 8 [(60, fork 9 [(1, fork 10 [(0, leaf)])])])])])])]), (60, fork 9 [(1, fork 4 [(15, fork 7 [(33, fork 10 [(0, fork 0 [(17, fork 2 [(39, fork 3 [(21, leaf)])]), (39, fork 1 [(17, fork 3 [(55, leaf)])])])])])]), (15, fork 7 [(33, fork 10 [(14, fork 11 [(1, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])])]), (33, fork 4 [(15, fork 10 [(30, fork 11 [(1, fork 0 [(19, fork 2 [(39, fork 3 [(23, leaf)])]), (39, fork 1 [(19, fork 3 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0210 : recipe0210.Good 1 607891 := by decide +kernel

-- (13,211) K1248049823793
def recipe0211 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed064, seed066, seed147, seed155, seed157]
  tree := fork 4 [(7, fork 5 [(34, fork 6 [(33, fork 7 [(63, fork 8 [(48, fork 9 [(14, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0211 : recipe0211.Good 1 2182793 := by decide +kernel

-- (13,212) K1249910997477
def recipe0212 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed066, seed068, seed071, seed156, seed157, seed199]
  tree := fork 8 [(32, fork 9 [(28, fork 10 [(3, fork 4 [(25, fork 1 [(17, fork 3 [(55, fork 5 [(57, fork 6 [(29, fork 7 [(39, leaf)])])])])]), (29, fork 5 [(57, fork 7 [(5, fork 0 [(17, fork 2 [(25, fork 3 [(21, leaf)])]), (25, fork 1 [(17, fork 3 [(55, leaf)])])])])]), (57, fork 6 [(29, fork 7 [(33, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0212 : recipe0212.Good 0 607941 := by decide +kernel

-- (13,213) K1305681462535
def recipe0213 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed040, seed064, seed089, seed090, seed157]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(55, fork 3 [(15, fork 4 [(5, fork 5 [(50, fork 6 [(35, fork 7 [(27, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0213 : recipe0213.Good 1 640277 := by decide +kernel

-- (13,214) K1305738085431
def recipe0214 : Recipe 10 where
  seeds := ![seed010, seed016, seed031, seed035, seed040, seed063, seed064, seed085, seed090, seed095]
  tree := fork 1 [(8, fork 2 [(62, fork 6 [(50, fork 0 [(26, fork 3 [(11, fork 4 [(37, fork 5 [(10, fork 7 [(31, fork 9 [(3, leaf)])])])])]), (31, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 8 [(26, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0214 : recipe0214.Good 1 1937452 := by decide +kernel

-- (13,215) K1309967910187
def recipe0215 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed035, seed040, seed064, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(55, fork 3 [(15, fork 4 [(27, fork 5 [(37, fork 6 [(50, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0215 : recipe0215.Good 1 902417 := by decide +kernel

-- (13,216) K1374423749083
def recipe0216 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed068, seed070, seed154, seed156, seed157, seed228]
  tree := fork 2 [(39, fork 3 [(41, fork 4 [(45, fork 5 [(35, fork 6 [(48, fork 9 [(1, fork 0 [(19, fork 7 [(44, fork 8 [(30, leaf)])]), (44, fork 1 [(19, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0216 : recipe0216.Good 0 543587 := by decide +kernel

-- (13,217) K1374433707463
def recipe0217 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed064, seed066, seed068, seed071, seed156, seed157, seed181]
  tree := fork 10 [(28, fork 4 [(7, fork 9 [(32, fork 5 [(25, fork 1 [(17, fork 3 [(11, fork 6 [(57, fork 7 [(29, fork 8 [(27, leaf)])])])])]), (29, fork 6 [(57, fork 8 [(58, fork 0 [(17, fork 2 [(25, fork 3 [(21, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])]), (57, fork 7 [(29, fork 8 [(33, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])]), (21, fork 0 [(17, fork 2 [(11, fork 5 [(29, fork 6 [(43, fork 8 [(58, fork 9 [(42, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0217 : recipe0217.Good 0 607945 := by decide +kernel

-- (13,218) K1374442095847
def recipe0218 : Recipe 9 where
  seeds := ![seed007, seed009, seed023, seed040, seed050, seed063, seed064, seed157, seed177]
  tree := fork 0 [(27, fork 1 [(23, fork 2 [(11, fork 3 [(52, fork 4 [(51, fork 5 [(49, fork 6 [(54, fork 7 [(30, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0218 : recipe0218.Good 1 2700817 := by decide +kernel

-- (13,219) K1391605187047
def recipe0219 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed023, seed040, seed064, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(15, fork 6 [(60, fork 7 [(57, fork 8 [(30, fork 9 [(1, fork 1 [(19, fork 3 [(27, fork 4 [(23, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0219 : recipe0219.Good 1 608019 := by decide +kernel

def packetsFrom0200To0219 : List Packet :=
  [⟨1151330160703, 1, 92771, _, recipe0200, checked0200⟩,
   ⟨1155626303515, 1, 865553, _, recipe0201, checked0201⟩,
   ⟨1168315777467, 1, 889125, _, recipe0202, checked0202⟩,
   ⟨1172539443783, 1, 870036, _, recipe0203, checked0203⟩,
   ⟨1172573979153, 1, 869969, _, recipe0204, checked0204⟩,
   ⟨1173679506613, 0, 582755, _, recipe0205, checked0205⟩,
   ⟨1237030536039, 0, 640801, _, recipe0206, checked0206⟩,
   ⟨1241258395107, 1, 116359, _, recipe0207, checked0207⟩,
   ⟨1243529481483, 1, 1934532, _, recipe0208, checked0208⟩,
   ⟨1245555212647, 1, 2692645, _, recipe0209, checked0209⟩,
   ⟨1245616275943, 1, 607891, _, recipe0210, checked0210⟩,
   ⟨1248049823793, 1, 2182793, _, recipe0211, checked0211⟩,
   ⟨1249910997477, 0, 607941, _, recipe0212, checked0212⟩,
   ⟨1305681462535, 1, 640277, _, recipe0213, checked0213⟩,
   ⟨1305738085431, 1, 1937452, _, recipe0214, checked0214⟩,
   ⟨1309967910187, 1, 902417, _, recipe0215, checked0215⟩,
   ⟨1374423749083, 0, 543587, _, recipe0216, checked0216⟩,
   ⟨1374433707463, 0, 607945, _, recipe0217, checked0217⟩,
   ⟨1374442095847, 1, 2700817, _, recipe0218, checked0218⟩,
   ⟨1391605187047, 1, 608019, _, recipe0219, checked0219⟩]

end QubitSettings.Seven.Census.Thirteen
