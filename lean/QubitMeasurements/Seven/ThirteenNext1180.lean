import QubitMeasurements.Seven.ThirteenNext1160
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1180) K4937071091530334663
def recipe1180 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed037, seed040, seed064, seed066, seed157, seed166]
  tree := fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 0 [(17, fork 4 [(35, fork 5 [(53, fork 6 [(34, fork 7 [(19, fork 8 [(0, leaf)])])])])]), (19, fork 4 [(33, fork 5 [(37, fork 6 [(50, fork 8 [(26, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1180 : recipe1180.Good 1 886161 := by decide +kernel

-- (13,1181) K4948611574156820739
def recipe1181 : Recipe 9 where
  seeds := ![seed007, seed009, seed023, seed040, seed053, seed063, seed064, seed157, seed177]
  tree := fork 0 [(27, fork 1 [(23, fork 2 [(11, fork 3 [(52, fork 4 [(7, fork 5 [(49, fork 6 [(54, fork 7 [(30, fork 8 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1181 : recipe1181.Good 1 2692633 := by decide +kernel

-- (13,1182) K4974507332127752219
def recipe1182 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed134, seed155, seed157, seed166, seed228]
  tree := fork 1 [(56, fork 2 [(27, fork 3 [(37, fork 9 [(1, fork 0 [(19, fork 4 [(50, fork 5 [(48, fork 7 [(26, fork 8 [(46, leaf)])])])]), (46, fork 4 [(34, fork 5 [(35, fork 6 [(19, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1182 : recipe1182.Good 1 888067 := by decide +kernel

-- (13,1183) K4989988387143615175
def recipe1183 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed023, seed064, seed068, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(15, fork 6 [(57, fork 7 [(58, fork 8 [(30, fork 9 [(1, fork 1 [(19, fork 3 [(36, fork 4 [(23, leaf)])]), (36, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1183 : recipe1183.Good 0 608019 := by decide +kernel

-- (13,1184) K5188146772223986971
def recipe1184 : Recipe 12 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed040, seed132, seed133, seed154, seed156, seed157, seed159]
  tree := fork 5 [(28, fork 0 [(30, fork 1 [(17, fork 3 [(24, fork 4 [(43, fork 6 [(59, fork 8 [(16, fork 9 [(14, fork 11 [(61, leaf)])])])])])])])]), (61, fork 8 [(50, fork 0 [(30, fork 1 [(17, fork 3 [(24, fork 4 [(41, fork 6 [(33, fork 7 [(28, fork 9 [(14, leaf)])])])])])]), (33, fork 3 [(39, fork 4 [(41, fork 7 [(59, fork 1 [(17, fork 9 [(46, fork 10 [(30, leaf)])]), (46, fork 2 [(17, fork 10 [(14, leaf)])])])])])]), (41, fork 3 [(55, fork 6 [(33, fork 7 [(43, fork 1 [(17, fork 9 [(42, fork 10 [(30, leaf)])]), (42, fork 2 [(17, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1184 : recipe1184.Good 1 805601 := by decide +kernel

-- (13,1185) K5188155567966519327
def recipe1185 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed154, seed156, seed157, seed228, seed246]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(61, fork 5 [(48, fork 8 [(5, fork 9 [(3, fork 0 [(31, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1185 : recipe1185.Good 1 84583 := by decide +kernel

-- (13,1186) K5188159991714939927
def recipe1186 : Recipe 13 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed028, seed030, seed051, seed068, seed071, seed152, seed157]
  tree := fork 9 [(34, fork 10 [(61, fork 0 [(35, fork 6 [(7, fork 11 [(56, fork 12 [(6, fork 2 [(38, fork 3 [(46, fork 5 [(54, leaf)])]), (46, fork 4 [(38, fork 5 [(43, leaf)])])])])]), (56, fork 8 [(7, fork 12 [(14, fork 2 [(25, fork 3 [(46, fork 5 [(11, leaf)])]), (46, fork 4 [(25, fork 5 [(43, leaf)])])])])])]), (43, fork 2 [(46, fork 7 [(35, fork 4 [(11, fork 6 [(40, fork 8 [(54, fork 12 [(14, leaf)])])]), (54, fork 6 [(23, fork 11 [(11, fork 12 [(6, leaf)])])])])])])])]), (61, fork 1 [(34, fork 0 [(33, fork 6 [(7, fork 11 [(56, fork 12 [(6, fork 2 [(36, fork 3 [(44, fork 5 [(54, leaf)])]), (44, fork 4 [(36, fork 5 [(41, leaf)])])])])]), (56, fork 8 [(7, fork 12 [(14, fork 2 [(27, fork 3 [(44, fork 5 [(11, leaf)])]), (44, fork 4 [(27, fork 5 [(41, leaf)])])])])])]), (41, fork 2 [(44, fork 7 [(33, fork 4 [(11, fork 6 [(40, fork 8 [(54, fork 12 [(14, leaf)])])]), (54, fork 6 [(23, fork 11 [(11, fork 12 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1186 : recipe1186.Good 0 575369 := by decide +kernel

-- (13,1187) K5188217139677107223
def recipe1187 : Recipe 10 where
  seeds := ![seed007, seed009, seed035, seed040, seed062, seed063, seed064, seed066, seed090, seed157]
  tree := fork 0 [(39, fork 2 [(59, fork 3 [(5, fork 8 [(3, fork 9 [(8, fork 1 [(40, fork 4 [(33, fork 5 [(42, fork 6 [(50, leaf)])])]), (42, fork 4 [(49, fork 6 [(34, fork 7 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1187 : recipe1187.Good 1 857733 := by decide +kernel

-- (13,1188) K5188217140733281619
def recipe1188 : Recipe 9 where
  seeds := ![seed007, seed009, seed035, seed040, seed064, seed066, seed090, seed155, seed157]
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(59, fork 3 [(5, fork 4 [(34, fork 5 [(33, fork 6 [(3, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1188 : recipe1188.Good 1 855685 := by decide +kernel

-- (13,1189) K5188221606442696727
def recipe1189 : Recipe 11 where
  seeds := ![seed001, seed002, seed003, seed010, seed022, seed024, seed068, seed070, seed150, seed156, seed157]
  tree := fork 4 [(54, fork 5 [(15, fork 8 [(56, fork 0 [(33, fork 6 [(45, fork 7 [(35, fork 2 [(19, fork 9 [(36, fork 10 [(16, leaf)])]), (36, fork 3 [(19, fork 10 [(6, leaf)])])])])]), (35, fork 1 [(33, fork 6 [(61, fork 2 [(17, fork 9 [(38, fork 10 [(16, leaf)])]), (38, fork 3 [(17, fork 10 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1189 : recipe1189.Good 0 573937 := by decide +kernel

-- (13,1190) K5188221623420849687
def recipe1190 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed063, seed064, seed089, seed090, seed157, seed166, seed169, seed210]
  tree := fork 3 [(49, fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 4 [(50, fork 5 [(3, fork 7 [(26, fork 8 [(47, fork 9 [(7, leaf)])])])])])])]), (47, fork 5 [(35, fork 7 [(24, fork 1 [(9, fork 2 [(13, fork 6 [(27, fork 9 [(59, fork 10 [(50, leaf)])])])]), (27, fork 2 [(37, fork 4 [(9, fork 9 [(59, fork 10 [(19, leaf)])])])]), (59, fork 2 [(5, fork 4 [(9, fork 6 [(27, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1190 : recipe1190.Good 1 857357 := by decide +kernel

-- (13,1191) K5188232558407581783
def recipe1191 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed051, seed064, seed068, seed156, seed157, seed183]
  tree := fork 7 [(58, fork 9 [(30, fork 0 [(35, fork 5 [(7, fork 6 [(57, fork 8 [(32, fork 1 [(19, fork 3 [(27, fork 4 [(43, leaf)])]), (27, fork 2 [(19, fork 4 [(11, leaf)])])])])])]), (43, fork 1 [(19, fork 3 [(11, fork 5 [(23, fork 6 [(41, fork 8 [(40, fork 10 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1191 : recipe1191.Good 0 608073 := by decide +kernel

-- (13,1192) K5189281526861529111
def recipe1192 : Recipe 11 where
  seeds := ![seed009, seed016, seed035, seed040, seed063, seed064, seed090, seed095, seed157, seed169, seed210]
  tree := fork 0 [(47, fork 4 [(49, fork 2 [(9, fork 3 [(13, fork 6 [(27, fork 7 [(56, fork 8 [(24, fork 9 [(59, fork 10 [(50, leaf)])])])])])]), (27, fork 3 [(37, fork 9 [(59, fork 5 [(9, fork 7 [(56, fork 8 [(24, fork 10 [(50, leaf)])])]), (50, fork 1 [(9, fork 7 [(3, fork 8 [(26, leaf)])])])])])]), (59, fork 3 [(5, fork 6 [(27, fork 5 [(9, fork 7 [(56, fork 8 [(24, fork 10 [(50, leaf)])])]), (50, fork 1 [(9, fork 7 [(7, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1192 : recipe1192.Good 1 889869 := by decide +kernel

-- (13,1193) K5189285890548301847
def recipe1193 : Recipe 11 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed090, seed095, seed157, seed169, seed210]
  tree := fork 0 [(46, fork 5 [(33, fork 2 [(25, fork 3 [(29, fork 6 [(27, fork 7 [(56, fork 8 [(24, fork 9 [(59, fork 10 [(34, leaf)])])])])])]), (27, fork 3 [(53, fork 9 [(59, fork 4 [(25, fork 7 [(56, fork 8 [(24, fork 10 [(34, leaf)])])]), (34, fork 1 [(25, fork 7 [(3, fork 8 [(10, leaf)])])])])])]), (59, fork 3 [(5, fork 6 [(27, fork 4 [(25, fork 7 [(56, fork 8 [(24, fork 10 [(34, leaf)])])]), (34, fork 1 [(25, fork 7 [(7, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1193 : recipe1193.Good 1 885901 := by decide +kernel

-- (13,1194) K5189343125416181783
def recipe1194 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed063, seed064, seed090, seed153, seed157, seed195]
  tree := fork 0 [(23, fork 1 [(56, fork 3 [(5, fork 4 [(49, fork 8 [(30, fork 5 [(50, fork 2 [(54, fork 6 [(3, fork 7 [(63, leaf)])])]), (54, fork 6 [(27, fork 7 [(59, fork 9 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1194 : recipe1194.Good 1 2987013 := by decide +kernel

-- (13,1195) K5189624514358952023
def recipe1195 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed147, seed155, seed157, seed228]
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(63, fork 7 [(48, fork 8 [(14, fork 9 [(1, fork 0 [(38, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1195 : recipe1195.Good 0 2641539 := by decide +kernel

-- (13,1196) K5189624514363146323
def recipe1196 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed050, seed064, seed066, seed157, seed164]
  tree := fork 1 [(56, fork 4 [(53, fork 6 [(34, fork 7 [(33, fork 0 [(17, fork 2 [(42, fork 3 [(59, fork 5 [(51, fork 8 [(0, leaf)])])])]), (42, fork 3 [(11, fork 5 [(15, fork 8 [(10, fork 9 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1196 : recipe1196.Good 1 894097 := by decide +kernel

-- (13,1197) K5190117105231740951
def recipe1197 : Recipe 12 where
  seeds := ![seed009, seed022, seed068, seed148, seed150, seed154, seed155, seed156, seed157, seed199, seed228, seed246]
  tree := fork 1 [(54, fork 0 [(47, fork 3 [(48, fork 4 [(55, fork 7 [(38, fork 2 [(29, fork 8 [(28, fork 9 [(61, fork 11 [(25, leaf)])])]), (61, fork 8 [(30, fork 10 [(29, fork 11 [(27, leaf)])])])])])])])]), (55, fork 3 [(56, fork 0 [(46, fork 5 [(38, fork 6 [(47, fork 2 [(29, fork 8 [(12, fork 9 [(61, fork 11 [(25, leaf)])])]), (61, fork 8 [(14, fork 10 [(29, fork 11 [(27, leaf)])])])])])]), (47, fork 5 [(54, fork 7 [(46, fork 2 [(29, fork 8 [(28, fork 9 [(61, fork 11 [(25, leaf)])])]), (61, fork 8 [(30, fork 10 [(29, fork 11 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1197 : recipe1197.Good 0 576583 := by decide +kernel

-- (13,1198) K5190398570630217759
def recipe1198 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed040, seed157, seed166, seed169]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(62, fork 4 [(27, fork 5 [(37, fork 6 [(26, fork 7 [(35, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1198 : recipe1198.Good 2 1901849 := by decide +kernel

def packetsFrom1180To1198 : List Packet :=
  [⟨4937071091530334663, 1, 886161, _, recipe1180, checked1180⟩,
   ⟨4948611574156820739, 1, 2692633, _, recipe1181, checked1181⟩,
   ⟨4974507332127752219, 1, 888067, _, recipe1182, checked1182⟩,
   ⟨4989988387143615175, 0, 608019, _, recipe1183, checked1183⟩,
   ⟨5188146772223986971, 1, 805601, _, recipe1184, checked1184⟩,
   ⟨5188155567966519327, 1, 84583, _, recipe1185, checked1185⟩,
   ⟨5188159991714939927, 0, 575369, _, recipe1186, checked1186⟩,
   ⟨5188217139677107223, 1, 857733, _, recipe1187, checked1187⟩,
   ⟨5188217140733281619, 1, 855685, _, recipe1188, checked1188⟩,
   ⟨5188221606442696727, 0, 573937, _, recipe1189, checked1189⟩,
   ⟨5188221623420849687, 1, 857357, _, recipe1190, checked1190⟩,
   ⟨5188232558407581783, 0, 608073, _, recipe1191, checked1191⟩,
   ⟨5189281526861529111, 1, 889869, _, recipe1192, checked1192⟩,
   ⟨5189285890548301847, 1, 885901, _, recipe1193, checked1193⟩,
   ⟨5189343125416181783, 1, 2987013, _, recipe1194, checked1194⟩,
   ⟨5189624514358952023, 0, 2641539, _, recipe1195, checked1195⟩,
   ⟨5189624514363146323, 1, 894097, _, recipe1196, checked1196⟩,
   ⟨5190117105231740951, 0, 576583, _, recipe1197, checked1197⟩,
   ⟨5190398570630217759, 2, 1901849, _, recipe1198, checked1198⟩]

end QubitSettings.Seven.Census.Thirteen
