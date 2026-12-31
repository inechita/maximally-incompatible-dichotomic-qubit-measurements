import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1160) K4674736766471635991
def recipe1160 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed090, seed153, seed155, seed157, seed163, seed195]
  tree := fork 0 [(40, fork 8 [(8, fork 2 [(5, fork 3 [(49, fork 7 [(48, fork 4 [(9, fork 5 [(27, fork 6 [(59, fork 10 [(13, leaf)])])]), (13, fork 1 [(9, fork 5 [(3, fork 6 [(63, leaf)])])])])])]), (13, fork 1 [(9, fork 3 [(34, fork 5 [(3, fork 6 [(63, fork 7 [(50, fork 9 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1160 : recipe1160.Good 1 2956293 := by decide +kernel

-- (13,1161) K4683955818226322571
def recipe1161 : Recipe 11 where
  seeds := ![seed007, seed009, seed013, seed023, seed035, seed040, seed064, seed066, seed083, seed155, seed157]
  tree := fork 4 [(59, fork 6 [(34, fork 0 [(17, fork 2 [(48, fork 3 [(42, fork 5 [(21, fork 7 [(23, fork 8 [(39, fork 10 [(0, leaf)])])])])])]), (39, fork 5 [(60, fork 7 [(33, fork 1 [(17, fork 2 [(48, fork 3 [(42, fork 10 [(0, leaf)])])]), (42, fork 2 [(15, fork 9 [(17, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1161 : recipe1161.Good 1 855697 := by decide +kernel

-- (13,1162) K4684025362353815783
def recipe1162 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed037, seed040, seed064, seed066, seed157, seed166, seed228]
  tree := fork 1 [(56, fork 2 [(27, fork 9 [(1, fork 0 [(19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 7 [(26, fork 8 [(46, leaf)])])])])]), (46, fork 3 [(35, fork 4 [(53, fork 5 [(34, fork 6 [(19, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1162 : recipe1162.Good 1 886147 := by decide +kernel

-- (13,1163) K4684976169295421699
def recipe1163 : Recipe 10 where
  seeds := ![seed009, seed035, seed062, seed063, seed064, seed066, seed153, seed157, seed169, seed210]
  tree := fork 1 [(27, fork 6 [(63, fork 7 [(24, fork 8 [(5, fork 9 [(3, fork 0 [(44, fork 2 [(37, fork 3 [(46, fork 4 [(13, leaf)])])]), (46, fork 2 [(53, fork 4 [(29, fork 5 [(44, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1163 : recipe1163.Good 1 2430093 := by decide +kernel

-- (13,1164) K4704291341599773443
def recipe1164 : Recipe 10 where
  seeds := ![seed009, seed040, seed062, seed063, seed064, seed066, seed089, seed090, seed157, seed195]
  tree := fork 1 [(5, fork 6 [(35, fork 7 [(27, fork 8 [(24, fork 9 [(63, fork 0 [(40, fork 2 [(33, fork 3 [(46, fork 4 [(54, leaf)])])]), (46, fork 2 [(49, fork 4 [(38, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1164 : recipe1164.Good 1 2692485 := by decide +kernel

-- (13,1165) K4899916414560896007
def recipe1165 : Recipe 12 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed088, seed090, seed135, seed156, seed157, seed164]
  tree := fork 0 [(21, fork 6 [(23, fork 7 [(53, fork 10 [(30, fork 1 [(15, fork 2 [(43, fork 5 [(29, fork 8 [(5, fork 9 [(42, leaf)])])])]), (42, fork 2 [(43, fork 4 [(15, fork 5 [(34, fork 8 [(32, leaf)])])])]), (43, fork 4 [(15, fork 5 [(57, fork 8 [(59, fork 9 [(42, leaf)])])])])])])])]), (23, fork 3 [(21, fork 7 [(3, fork 10 [(30, fork 1 [(15, fork 2 [(43, fork 5 [(50, fork 8 [(51, fork 9 [(42, leaf)])])])]), (42, fork 2 [(43, fork 4 [(15, fork 5 [(34, fork 8 [(32, leaf)])])])]), (43, fork 4 [(15, fork 5 [(57, fork 8 [(59, fork 9 [(42, leaf)])])])])])])])]), (42, fork 4 [(15, fork 5 [(34, fork 8 [(32, fork 2 [(11, fork 3 [(53, fork 6 [(3, fork 10 [(10, fork 11 [(43, leaf)])])])]), (43, fork 3 [(21, fork 6 [(23, fork 7 [(11, fork 10 [(30, leaf)])])])])])])])]), (43, fork 3 [(21, fork 4 [(15, fork 5 [(57, fork 6 [(23, fork 7 [(11, fork 8 [(59, fork 9 [(42, fork 10 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1165 : recipe1165.Good 1 861269 := by decide +kernel

-- (13,1166) K4899916417731678501
def recipe1166 : Recipe 11 where
  seeds := ![seed005, seed009, seed010, seed015, seed016, seed022, seed040, seed046, seed063, seed112, seed113]
  tree := fork 2 [(30, fork 8 [(6, fork 1 [(41, fork 0 [(56, fork 3 [(8, fork 6 [(45, fork 7 [(54, fork 9 [(47, fork 10 [(9, leaf)])])])])])]), (45, fork 0 [(56, fork 3 [(12, fork 5 [(41, fork 7 [(37, fork 9 [(47, fork 10 [(13, leaf)])])])])])]), (47, fork 3 [(51, fork 10 [(1, fork 0 [(48, fork 4 [(56, fork 5 [(54, fork 6 [(37, leaf)])])]), (56, fork 5 [(41, fork 6 [(45, fork 7 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1166 : recipe1166.Good 2 646178 := by decide +kernel

-- (13,1167) K4899916669507339751
def recipe1167 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed013, seed021, seed022, seed023, seed068, seed155, seed157, seed228]
  tree := fork 0 [(35, fork 7 [(61, fork 10 [(1, fork 3 [(15, fork 8 [(48, fork 9 [(14, fork 1 [(36, fork 2 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])]), (48, fork 6 [(15, fork 9 [(30, fork 1 [(19, fork 4 [(36, fork 5 [(23, leaf)])]), (36, fork 2 [(19, fork 5 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1167 : recipe1167.Good 0 544531 := by decide +kernel

-- (13,1168) K4899917501631103009
def recipe1168 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed044, seed063, seed064, seed157, seed166]
  tree := fork 2 [(56, fork 4 [(37, fork 6 [(49, fork 7 [(50, fork 0 [(19, fork 3 [(27, fork 5 [(31, fork 8 [(26, fork 9 [(47, leaf)])])])]), (47, fork 1 [(19, fork 3 [(59, fork 5 [(35, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1168 : recipe1168.Good 1 890145 := by decide +kernel

-- (13,1169) K4899996680403100163
def recipe1169 : Recipe 9 where
  seeds := ![seed009, seed035, seed037, seed040, seed134, seed136, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(33, fork 3 [(37, fork 4 [(48, fork 5 [(51, fork 6 [(26, fork 7 [(34, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1169 : recipe1169.Good 2 806281 := by decide +kernel

-- (13,1170) K4900005476496122371
def recipe1170 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed013, seed023, seed045, seed047, seed128, seed134, seed140, seed155, seed157]
  tree := fork 7 [(63, fork 0 [(34, fork 5 [(58, fork 1 [(19, fork 3 [(50, fork 4 [(40, fork 8 [(23, fork 9 [(38, fork 11 [(2, leaf)])])])])]), (38, fork 8 [(60, fork 2 [(19, fork 3 [(50, fork 4 [(40, fork 11 [(2, leaf)])])]), (40, fork 3 [(13, fork 10 [(19, fork 11 [(14, leaf)])])])])])])]), (38, fork 5 [(37, fork 6 [(34, fork 8 [(60, fork 2 [(19, fork 3 [(50, fork 4 [(44, fork 11 [(2, leaf)])])]), (44, fork 3 [(13, fork 10 [(19, fork 11 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1170 : recipe1170.Good 0 2494225 := by decide +kernel

-- (13,1171) K4900063239527792643
def recipe1171 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed035, seed064, seed156, seed157, seed223, seed228]
  tree := fork 4 [(59, fork 5 [(61, fork 6 [(32, fork 7 [(30, fork 8 [(56, fork 9 [(5, fork 0 [(37, fork 1 [(47, fork 3 [(53, leaf)])]), (47, fork 2 [(37, fork 3 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1171 : recipe1171.Good 1 378435 := by decide +kernel

-- (13,1172) K4900067027672173963
def recipe1172 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed035, seed040, seed064, seed134, seed155, seed157, seed166, seed169]
  tree := fork 10 [(7, fork 2 [(19, fork 0 [(39, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(48, fork 8 [(26, fork 9 [(40, leaf)])])])])])])]), (40, fork 8 [(10, fork 0 [(34, fork 1 [(39, fork 3 [(9, fork 4 [(61, fork 6 [(35, fork 7 [(50, leaf)])])])])]), (35, fork 1 [(39, fork 3 [(11, fork 4 [(60, fork 5 [(34, fork 7 [(48, leaf)])])])])]), (39, fork 3 [(27, fork 4 [(37, fork 5 [(34, fork 6 [(35, fork 7 [(19, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1172 : recipe1172.Good 1 855817 := by decide +kernel

-- (13,1173) K4900069364134642947
def recipe1173 : Recipe 10 where
  seeds := ![seed009, seed035, seed040, seed064, seed134, seed155, seed157, seed166, seed169, seed228]
  tree := fork 1 [(27, fork 2 [(37, fork 8 [(7, fork 9 [(1, fork 0 [(19, fork 3 [(50, fork 4 [(48, fork 6 [(26, fork 7 [(46, leaf)])])])]), (46, fork 3 [(34, fork 4 [(35, fork 5 [(19, fork 6 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1173 : recipe1173.Good 1 855307 := by decide +kernel

-- (13,1174) K4900197877072855205
def recipe1174 : Recipe 9 where
  seeds := ![seed010, seed016, seed020, seed024, seed031, seed040, seed044, seed063, seed157]
  tree := fork 0 [(19, fork 1 [(41, fork 2 [(39, fork 3 [(15, fork 4 [(62, fork 5 [(37, fork 6 [(43, fork 7 [(49, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1174 : recipe1174.Good 2 1643313 := by decide +kernel

-- (13,1175) K4900202267602437223
def recipe1175 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed028, seed051, seed068, seed071, seed150, seed152, seed156, seed157]
  tree := fork 6 [(29, fork 7 [(33, fork 4 [(7, fork 8 [(32, fork 9 [(56, fork 11 [(6, fork 0 [(17, fork 2 [(38, fork 3 [(43, leaf)])]), (38, fork 1 [(17, fork 3 [(54, leaf)])])])])]), (43, fork 0 [(17, fork 2 [(54, fork 9 [(56, fork 10 [(32, fork 11 [(20, leaf)])])])])]), (56, fork 10 [(32, fork 11 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(54, leaf)])])])])])]), (56, fork 5 [(7, fork 10 [(32, fork 11 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1175 : recipe1175.Good 0 575177 := by decide +kernel

-- (13,1176) K4918212270296731139
def recipe1176 : Recipe 10 where
  seeds := ![seed003, seed010, seed016, seed024, seed031, seed035, seed040, seed044, seed064, seed082]
  tree := fork 2 [(56, fork 4 [(62, fork 5 [(59, fork 6 [(37, fork 0 [(19, fork 3 [(26, fork 7 [(16, fork 8 [(18, fork 9 [(32, leaf)])])])]), (32, fork 1 [(19, fork 3 [(15, fork 7 [(35, fork 8 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1176 : recipe1176.Good 1 1933680 := by decide +kernel

-- (13,1177) K4918212274591632899
def recipe1177 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed035, seed040, seed064, seed066, seed157]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(59, fork 5 [(5, fork 6 [(34, fork 7 [(33, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1177 : recipe1177.Good 1 902305 := by decide +kernel

-- (13,1178) K4922716026606454051
def recipe1178 : Recipe 9 where
  seeds := ![seed006, seed007, seed009, seed035, seed063, seed064, seed157, seed228, seed233]
  tree := fork 0 [(35, fork 1 [(37, fork 2 [(23, fork 3 [(52, fork 4 [(53, fork 5 [(50, fork 6 [(30, fork 7 [(5, fork 8 [(56, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1178 : recipe1178.Good 1 366339 := by decide +kernel

-- (13,1179) K4935945466493010407
def recipe1179 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed063, seed064, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(27, fork 3 [(37, fork 4 [(49, fork 5 [(50, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1179 : recipe1179.Good 1 890121 := by decide +kernel

def packetsFrom1160To1179 : List Packet :=
  [⟨4674736766471635991, 1, 2956293, _, recipe1160, checked1160⟩,
   ⟨4683955818226322571, 1, 855697, _, recipe1161, checked1161⟩,
   ⟨4684025362353815783, 1, 886147, _, recipe1162, checked1162⟩,
   ⟨4684976169295421699, 1, 2430093, _, recipe1163, checked1163⟩,
   ⟨4704291341599773443, 1, 2692485, _, recipe1164, checked1164⟩,
   ⟨4899916414560896007, 1, 861269, _, recipe1165, checked1165⟩,
   ⟨4899916417731678501, 2, 646178, _, recipe1166, checked1166⟩,
   ⟨4899916669507339751, 0, 544531, _, recipe1167, checked1167⟩,
   ⟨4899917501631103009, 1, 890145, _, recipe1168, checked1168⟩,
   ⟨4899996680403100163, 2, 806281, _, recipe1169, checked1169⟩,
   ⟨4900005476496122371, 0, 2494225, _, recipe1170, checked1170⟩,
   ⟨4900063239527792643, 1, 378435, _, recipe1171, checked1171⟩,
   ⟨4900067027672173963, 1, 855817, _, recipe1172, checked1172⟩,
   ⟨4900069364134642947, 1, 855307, _, recipe1173, checked1173⟩,
   ⟨4900197877072855205, 2, 1643313, _, recipe1174, checked1174⟩,
   ⟨4900202267602437223, 0, 575177, _, recipe1175, checked1175⟩,
   ⟨4918212270296731139, 1, 1933680, _, recipe1176, checked1176⟩,
   ⟨4918212274591632899, 1, 902305, _, recipe1177, checked1177⟩,
   ⟨4922716026606454051, 1, 366339, _, recipe1178, checked1178⟩,
   ⟨4935945466493010407, 1, 890121, _, recipe1179, checked1179⟩]

end QubitSettings.Seven.Census.Thirteen
