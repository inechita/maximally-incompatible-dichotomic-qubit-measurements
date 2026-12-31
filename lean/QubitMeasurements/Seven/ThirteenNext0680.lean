import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,680) K18014432870612501
def recipe0680 : Recipe 9 where
  seeds := ![seed010, seed016, seed031, seed035, seed040, seed044, seed064, seed137, seed157]
  tree := fork 0 [(19, fork 1 [(40, fork 2 [(46, fork 3 [(59, fork 4 [(37, fork 5 [(42, fork 6 [(50, fork 7 [(48, fork 8 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0680 : recipe0680.Good 1 1935649 := by decide +kernel

-- (13,681) K18014474862854725
def recipe0681 : Recipe 10 where
  seeds := ![seed003, seed009, seed010, seed022, seed068, seed076, seed150, seed156, seed157, seed199]
  tree := fork 1 [(47, fork 3 [(54, fork 4 [(13, fork 5 [(49, fork 6 [(56, fork 9 [(3, fork 0 [(31, fork 7 [(38, fork 8 [(28, leaf)])]), (38, fork 2 [(31, fork 8 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0681 : recipe0681.Good 0 578661 := by decide +kernel

-- (13,682) K18014475168842497
def recipe0682 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed154, seed155, seed156, seed157, seed223, seed228]
  tree := fork 4 [(61, fork 9 [(56, fork 10 [(5, fork 5 [(32, fork 6 [(48, fork 8 [(14, fork 0 [(37, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(37, fork 3 [(42, leaf)])])])])]), (48, fork 7 [(32, fork 8 [(30, fork 0 [(37, fork 1 [(47, fork 3 [(53, leaf)])]), (47, fork 2 [(37, fork 3 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0682 : recipe0682.Good 1 118339 := by decide +kernel

-- (13,683) K18014690857779531
def recipe0683 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed064, seed155, seed157, seed228, seed246]
  tree := fork 2 [(31, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(5, fork 9 [(3, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0683 : recipe0683.Good 1 85543 := by decide +kernel

-- (13,684) K18014724944824667
def recipe0684 : Recipe 11 where
  seeds := ![seed007, seed009, seed016, seed023, seed035, seed040, seed064, seed066, seed067, seed073, seed083]
  tree := fork 6 [(34, fork 3 [(14, fork 7 [(30, fork 1 [(17, fork 2 [(24, fork 4 [(27, fork 5 [(21, fork 8 [(42, fork 9 [(39, leaf)])])])])]), (21, fork 0 [(17, fork 2 [(28, fork 4 [(52, fork 8 [(42, fork 9 [(53, leaf)])])])])]), (42, fork 0 [(17, fork 2 [(56, fork 4 [(59, fork 5 [(21, fork 9 [(63, leaf)])])])])])])]), (42, fork 0 [(17, fork 2 [(56, fork 4 [(59, fork 5 [(21, fork 7 [(23, fork 9 [(63, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0684 : recipe0684.Good 1 2983568 := by decide +kernel

-- (13,685) K18015502494138883
def recipe0685 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed053, seed064, seed066, seed073, seed083]
  tree := fork 3 [(59, fork 5 [(7, fork 6 [(34, fork 8 [(63, fork 0 [(17, fork 2 [(42, fork 4 [(21, fork 7 [(23, fork 9 [(24, leaf)])])])]), (24, fork 1 [(17, fork 2 [(10, fork 4 [(28, fork 7 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0685 : recipe0685.Good 1 2950808 := by decide +kernel

-- (13,686) K18018796559404599
def recipe0686 : Recipe 11 where
  seeds := ![seed007, seed009, seed032, seed035, seed040, seed063, seed064, seed088, seed090, seed157, seed164]
  tree := fork 0 [(39, fork 4 [(5, fork 9 [(30, fork 1 [(40, fork 2 [(51, fork 3 [(43, fork 5 [(42, fork 6 [(50, fork 8 [(3, leaf)])])])])]), (42, fork 2 [(49, fork 3 [(43, fork 6 [(34, fork 7 [(40, fork 8 [(53, leaf)])])])])]), (43, fork 2 [(59, fork 5 [(42, fork 6 [(54, fork 7 [(40, fork 8 [(11, leaf)])])])])])])]), (53, fork 1 [(42, fork 2 [(49, fork 3 [(11, fork 6 [(34, fork 7 [(3, fork 9 [(10, fork 10 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0686 : recipe0686.Good 1 865797 := by decide +kernel

-- (13,687) K18019913254830439
def recipe0687 : Recipe 13 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed068, seed155, seed157, seed176, seed196, seed199, seed228, seed246]
  tree := fork 2 [(12, fork 5 [(29, fork 6 [(28, fork 9 [(51, fork 10 [(14, fork 12 [(1, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])])])])]), (40, fork 0 [(46, fork 6 [(43, fork 3 [(11, fork 5 [(42, fork 7 [(14, fork 8 [(55, fork 9 [(3, fork 11 [(1, leaf)])])])])]), (55, fork 9 [(51, fork 5 [(29, fork 7 [(12, fork 10 [(42, fork 12 [(1, leaf)])])]), (42, fork 7 [(14, fork 11 [(29, fork 12 [(11, leaf)])])])])])])])]), (51, fork 6 [(48, fork 5 [(29, fork 7 [(12, fork 10 [(61, fork 12 [(1, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])])]), (61, fork 7 [(14, fork 11 [(29, fork 12 [(3, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])])])])]), (55, fork 0 [(39, fork 1 [(40, fork 6 [(52, fork 9 [(51, fork 5 [(29, fork 7 [(12, fork 10 [(53, fork 12 [(1, leaf)])])]), (53, fork 7 [(14, fork 11 [(29, fork 12 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0687 : recipe0687.Good 0 552455 := by decide +kernel

-- (13,688) K18020243964298033
def recipe0688 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed064, seed066, seed155, seed157]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0688 : recipe0688.Good 1 887969 := by decide +kernel

-- (13,689) K18031990697439771
def recipe0689 : Recipe 11 where
  seeds := ![seed007, seed009, seed023, seed032, seed035, seed040, seed050, seed063, seed064, seed157, seed164]
  tree := fork 0 [(39, fork 1 [(23, fork 9 [(30, fork 2 [(11, fork 3 [(59, fork 5 [(52, fork 6 [(15, fork 7 [(42, fork 8 [(54, leaf)])])])])]), (15, fork 3 [(51, fork 4 [(11, fork 5 [(60, fork 7 [(42, fork 8 [(50, leaf)])])])])]), (42, fork 3 [(49, fork 4 [(11, fork 5 [(53, fork 6 [(15, fork 8 [(34, leaf)])])])])])])]), (42, fork 3 [(49, fork 4 [(11, fork 5 [(53, fork 6 [(15, fork 8 [(34, fork 9 [(10, fork 10 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0689 : recipe0689.Good 1 865809 := by decide +kernel

-- (13,690) K18032065862565959
def recipe0690 : Recipe 11 where
  seeds := ![seed009, seed016, seed035, seed037, seed040, seed064, seed066, seed136, seed157, seed164, seed166]
  tree := fork 1 [(56, fork 4 [(37, fork 0 [(19, fork 2 [(27, fork 3 [(33, fork 5 [(50, fork 7 [(51, fork 8 [(26, fork 10 [(53, leaf)])])])])])])]), (53, fork 5 [(34, fork 8 [(10, fork 0 [(42, fork 2 [(11, fork 6 [(33, fork 7 [(35, fork 9 [(46, leaf)])])])]), (46, fork 2 [(27, fork 3 [(42, fork 6 [(37, fork 7 [(51, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0690 : recipe0690.Good 1 894337 := by decide +kernel

-- (13,691) K18155137071952467
def recipe0691 : Recipe 10 where
  seeds := ![seed009, seed035, seed040, seed064, seed066, seed088, seed090, seed155, seed157, seed164]
  tree := fork 0 [(42, fork 3 [(34, fork 4 [(33, fork 7 [(48, fork 1 [(11, fork 2 [(53, fork 5 [(3, fork 8 [(10, fork 9 [(59, leaf)])])])]), (59, fork 2 [(5, fork 5 [(51, fork 6 [(11, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0691 : recipe0691.Good 1 863365 := by decide +kernel

-- (13,692) K18225504742371911
def recipe0692 : Recipe 9 where
  seeds := ![seed010, seed016, seed021, seed022, seed040, seed063, seed064, seed090, seed157]
  tree := fork 0 [(31, fork 1 [(56, fork 2 [(39, fork 3 [(43, fork 4 [(5, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0692 : recipe0692.Good 1 643621 := by decide +kernel

-- (13,693) K18295879932871375
def recipe0693 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed022, seed041, seed042, seed045, seed091, seed092, seed154, seed156, seed157]
  tree := fork 9 [(48, fork 3 [(53, fork 2 [(55, fork 5 [(5, fork 7 [(35, fork 8 [(37, fork 0 [(29, fork 10 [(46, fork 11 [(28, leaf)])]), (46, fork 1 [(29, fork 11 [(14, leaf)])])])])]), (37, fork 4 [(5, fork 7 [(3, fork 0 [(31, fork 10 [(46, fork 11 [(30, leaf)])]), (46, fork 1 [(31, fork 11 [(14, leaf)])])])])])])]), (55, fork 6 [(53, fork 5 [(13, fork 7 [(35, fork 8 [(45, fork 0 [(29, fork 10 [(46, fork 11 [(28, leaf)])]), (46, fork 1 [(29, fork 11 [(14, leaf)])])])])]), (45, fork 4 [(13, fork 7 [(3, fork 0 [(31, fork 10 [(46, fork 11 [(30, leaf)])]), (46, fork 1 [(31, fork 11 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0693 : recipe0693.Good 0 158053 := by decide +kernel

-- (13,694) K18296169875703299
def recipe0694 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed066, seed157, seed169]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(62, fork 3 [(27, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0694 : recipe0694.Good 1 1934473 := by decide +kernel

-- (13,695) K18296973002310543
def recipe0695 : Recipe 10 where
  seeds := ![seed007, seed009, seed010, seed016, seed035, seed040, seed063, seed064, seed077, seed090]
  tree := fork 5 [(5, fork 7 [(50, fork 9 [(3, fork 0 [(39, fork 1 [(47, fork 2 [(31, fork 3 [(56, fork 4 [(59, fork 6 [(49, leaf)])])])])]), (47, fork 2 [(23, fork 3 [(40, fork 4 [(43, fork 6 [(42, fork 8 [(39, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0695 : recipe0695.Good 1 890404 := by decide +kernel

-- (13,696) K18436903032333031
def recipe0696 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed022, seed052, seed068, seed070, seed154, seed155, seed156, seed157]
  tree := fork 3 [(11, fork 4 [(7, fork 5 [(37, fork 6 [(35, fork 1 [(44, fork 2 [(27, fork 7 [(36, fork 8 [(47, fork 10 [(14, leaf)])])])]), (47, fork 7 [(48, fork 0 [(27, fork 9 [(44, fork 10 [(24, leaf)])]), (44, fork 2 [(27, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0696 : recipe0696.Good 0 544105 := by decide +kernel

-- (13,697) K18858823439966835
def recipe0697 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed010, seed021, seed022, seed064, seed068, seed155, seed157]
  tree := fork 0 [(35, fork 3 [(31, fork 6 [(57, fork 7 [(58, fork 8 [(48, fork 9 [(14, fork 1 [(36, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0697 : recipe0697.Good 0 610081 := by decide +kernel

-- (13,698) K19140307279155997
def recipe0698 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed044, seed052, seed064, seed157]
  tree := fork 0 [(47, fork 1 [(27, fork 2 [(56, fork 3 [(11, fork 4 [(37, fork 5 [(35, fork 6 [(7, fork 7 [(50, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0698 : recipe0698.Good 1 640297 := by decide +kernel

-- (13,699) K19140341635748615
def recipe0699 : Recipe 10 where
  seeds := ![seed009, seed022, seed040, seed063, seed064, seed090, seed156, seed157, seed210, seed217]
  tree := fork 0 [(47, fork 5 [(27, fork 6 [(32, fork 7 [(24, fork 1 [(9, fork 2 [(13, fork 3 [(25, fork 8 [(50, fork 9 [(55, leaf)])])])]), (55, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0699 : recipe0699.Good 1 611405 := by decide +kernel

def packetsFrom0680To0699 : List Packet :=
  [⟨18014432870612501, 1, 1935649, _, recipe0680, checked0680⟩,
   ⟨18014474862854725, 0, 578661, _, recipe0681, checked0681⟩,
   ⟨18014475168842497, 1, 118339, _, recipe0682, checked0682⟩,
   ⟨18014690857779531, 1, 85543, _, recipe0683, checked0683⟩,
   ⟨18014724944824667, 1, 2983568, _, recipe0684, checked0684⟩,
   ⟨18015502494138883, 1, 2950808, _, recipe0685, checked0685⟩,
   ⟨18018796559404599, 1, 865797, _, recipe0686, checked0686⟩,
   ⟨18019913254830439, 0, 552455, _, recipe0687, checked0687⟩,
   ⟨18020243964298033, 1, 887969, _, recipe0688, checked0688⟩,
   ⟨18031990697439771, 1, 865809, _, recipe0689, checked0689⟩,
   ⟨18032065862565959, 1, 894337, _, recipe0690, checked0690⟩,
   ⟨18155137071952467, 1, 863365, _, recipe0691, checked0691⟩,
   ⟨18225504742371911, 1, 643621, _, recipe0692, checked0692⟩,
   ⟨18295879932871375, 0, 158053, _, recipe0693, checked0693⟩,
   ⟨18296169875703299, 1, 1934473, _, recipe0694, checked0694⟩,
   ⟨18296973002310543, 1, 890404, _, recipe0695, checked0695⟩,
   ⟨18436903032333031, 0, 544105, _, recipe0696, checked0696⟩,
   ⟨18858823439966835, 0, 610081, _, recipe0697, checked0697⟩,
   ⟨19140307279155997, 1, 640297, _, recipe0698, checked0698⟩,
   ⟨19140341635748615, 1, 611405, _, recipe0699, checked0699⟩]

end QubitSettings.Seven.Census.Thirteen
