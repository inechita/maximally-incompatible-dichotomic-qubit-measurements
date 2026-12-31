import QubitMeasurements.Seven.ThirteenNext0897
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,917) K579134786057051397
def recipe0917 : Recipe 10 where
  seeds := ![seed009, seed010, seed040, seed044, seed063, seed064, seed089, seed090, seed155, seed157]
  tree := fork 0 [(40, fork 4 [(49, fork 5 [(9, fork 8 [(48, fork 9 [(8, fork 1 [(27, fork 2 [(37, fork 3 [(31, fork 6 [(11, leaf)])])]), (31, fork 2 [(5, fork 6 [(35, fork 7 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0917 : recipe0917.Good 1 597285 := by decide +kernel

-- (13,918) K579139179808570389
def recipe0918 : Recipe 10 where
  seeds := ![seed009, seed010, seed022, seed031, seed040, seed044, seed046, seed048, seed052, seed063]
  tree := fork 1 [(27, fork 2 [(9, fork 3 [(62, fork 8 [(7, fork 9 [(57, fork 0 [(45, fork 5 [(13, fork 6 [(37, fork 7 [(47, leaf)])])]), (47, fork 4 [(45, fork 5 [(35, fork 6 [(48, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0918 : recipe0918.Good 2 1613096 := by decide +kernel

-- (13,919) K579288721979999255
def recipe0919 : Recipe 13 where
  seeds := ![seed000, seed001, seed002, seed003, seed010, seed021, seed022, seed068, seed070, seed150, seed152, seed156, seed157]
  tree := fork 7 [(45, fork 8 [(61, fork 9 [(41, fork 0 [(33, fork 5 [(54, fork 10 [(56, fork 3 [(19, fork 11 [(44, fork 12 [(22, leaf)])]), (44, fork 4 [(19, fork 12 [(6, leaf)])])])])])]), (44, fork 4 [(19, fork 10 [(56, fork 12 [(6, fork 0 [(33, fork 5 [(36, fork 6 [(41, leaf)])]), (36, fork 1 [(33, fork 6 [(54, leaf)])])])])])]), (56, fork 0 [(33, fork 5 [(39, fork 6 [(41, fork 3 [(19, fork 11 [(44, fork 12 [(16, leaf)])]), (44, fork 4 [(19, fork 12 [(6, leaf)])])])])]), (39, fork 1 [(33, fork 6 [(54, fork 3 [(19, fork 11 [(44, fork 12 [(16, leaf)])]), (44, fork 4 [(19, fork 12 [(6, leaf)])])])])])])])]), (61, fork 2 [(45, fork 9 [(43, fork 0 [(35, fork 5 [(54, fork 10 [(56, fork 3 [(17, fork 11 [(46, fork 12 [(20, leaf)])]), (46, fork 4 [(17, fork 12 [(6, leaf)])])])])])]), (46, fork 4 [(17, fork 10 [(56, fork 12 [(6, fork 0 [(35, fork 5 [(38, fork 6 [(43, leaf)])]), (38, fork 1 [(35, fork 6 [(54, leaf)])])])])])]), (56, fork 0 [(35, fork 5 [(39, fork 6 [(43, fork 3 [(17, fork 11 [(46, fork 12 [(16, leaf)])]), (46, fork 4 [(17, fork 12 [(6, leaf)])])])])]), (39, fork 1 [(35, fork 6 [(54, fork 3 [(17, fork 11 [(46, fork 12 [(16, leaf)])]), (46, fork 4 [(17, fork 12 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0919 : recipe0919.Good 0 574433 := by decide +kernel

def packetsFrom0917To0919 : List Packet :=
  [⟨579134786057051397, 1, 597285, _, recipe0917, checked0917⟩,
   ⟨579139179808570389, 2, 1613096, _, recipe0918, checked0918⟩,
   ⟨579288721979999255, 0, 574433, _, recipe0919, checked0919⟩]

end QubitSettings.Seven.Census.Thirteen
