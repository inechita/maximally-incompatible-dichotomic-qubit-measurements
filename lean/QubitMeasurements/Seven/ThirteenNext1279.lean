import QubitMeasurements.Seven.ThirteenNext1259
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,1279) K6980579929230409735
def recipe1279 : Recipe 16 where
  seeds := ![seed003, seed009, seed010, seed012, seed013, seed023, seed024, seed045, seed047, seed133, seed134, seed139, seed154, seed155, seed156, seed157]
  tree := fork 10 [(18, fork 0 [(19, fork 3 [(50, fork 5 [(45, fork 14 [(2, fork 6 [(26, fork 8 [(58, fork 9 [(37, fork 11 [(30, leaf)])])]), (30, fork 7 [(26, fork 8 [(35, fork 9 [(60, leaf)])])])])])])])]), (30, fork 7 [(26, fork 8 [(35, fork 9 [(60, fork 0 [(19, fork 3 [(31, fork 4 [(18, fork 5 [(45, fork 14 [(2, leaf)])]), (45, fork 12 [(18, fork 14 [(14, leaf)])])])]), (31, fork 1 [(19, fork 4 [(15, fork 12 [(50, fork 14 [(14, leaf)])]), (50, fork 5 [(15, fork 14 [(2, leaf)])])])])])])])]), (35, fork 7 [(58, fork 9 [(60, fork 1 [(18, fork 0 [(19, fork 3 [(50, fork 5 [(45, fork 6 [(30, fork 14 [(2, leaf)])])])])]), (19, fork 5 [(45, fork 14 [(46, fork 3 [(31, fork 12 [(50, fork 15 [(30, leaf)])]), (50, fork 6 [(31, fork 15 [(18, leaf)])])])]), (46, fork 4 [(45, fork 3 [(31, fork 12 [(34, fork 15 [(30, leaf)])]), (34, fork 6 [(31, fork 15 [(2, leaf)])])])])]), (45, fork 0 [(19, fork 14 [(46, fork 3 [(15, fork 12 [(50, fork 15 [(30, leaf)])]), (50, fork 6 [(15, fork 15 [(18, leaf)])])])]), (46, fork 2 [(19, fork 3 [(15, fork 12 [(50, fork 15 [(14, leaf)])]), (50, fork 6 [(15, fork 15 [(2, leaf)])])])])]), (46, fork 2 [(19, fork 4 [(45, fork 3 [(31, fork 12 [(34, fork 15 [(14, leaf)])]), (34, fork 6 [(31, fork 15 [(2, leaf)])])])]), (31, fork 4 [(15, fork 12 [(34, fork 13 [(19, fork 15 [(14, leaf)])])])])])])])]), (60, fork 7 [(37, fork 8 [(35, fork 1 [(18, fork 0 [(19, fork 3 [(50, fork 5 [(45, fork 6 [(30, fork 14 [(2, leaf)])])])])]), (19, fork 5 [(44, fork 4 [(45, fork 3 [(31, fork 12 [(38, fork 15 [(30, leaf)])]), (38, fork 6 [(31, fork 15 [(2, leaf)])])])]), (45, fork 14 [(44, fork 3 [(31, fork 12 [(50, fork 15 [(30, leaf)])]), (50, fork 6 [(31, fork 15 [(18, leaf)])])])])]), (44, fork 2 [(19, fork 4 [(45, fork 3 [(31, fork 12 [(38, fork 15 [(14, leaf)])]), (38, fork 6 [(31, fork 15 [(2, leaf)])])])]), (31, fork 4 [(15, fork 12 [(38, fork 13 [(19, fork 15 [(14, leaf)])])])])]), (45, fork 0 [(19, fork 14 [(44, fork 3 [(15, fork 12 [(50, fork 15 [(30, leaf)])]), (50, fork 6 [(15, fork 15 [(18, leaf)])])])]), (44, fork 2 [(19, fork 3 [(15, fork 12 [(50, fork 15 [(14, leaf)])]), (50, fork 6 [(15, fork 15 [(2, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1279 : recipe1279.Good 0 396657 := by decide +kernel

def packetsFrom1279To1279 : List Packet :=
  [⟨6980579929230409735, 0, 396657, _, recipe1279, checked1279⟩]

end QubitSettings.Seven.Census.Thirteen
