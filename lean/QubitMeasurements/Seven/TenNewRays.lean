import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the A4 comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.NewRays

open Thirteen Rays

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh426 : Thirteen.Fits 28276454895109846841340057620089285783254180440864102553097092742169826049 64324612003206188919706712 ∧ Thirteen.Supports 28276454895109846841340057620089285783254180440864102553097092742169826049 2627286282874645757 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed426 : Seed := ⟨_, _, _, fresh426.1, fresh426.2⟩

-- (12,63) K13958963303 · 14 rays · 7 pivot leaves
def pivots63 : Pivots 14 where
  seeds := ![seed157, seed054, seed024, seed010, seed002, seed156, seed003, seed051, seed021, seed022, seed052, seed064, seed182, seed068]
  tree := fork 13 [(58, fork 9 [(11, fork 1 [(15, fork 7 [(39, fork 4 [(27, fork 0 [(24, fork 5 [(46, fork 10 [(17, fork 11 [(25, fork 12 [(33, leaf)])])])])]), (33, fork 10 [(43, fork 11 [(57, fork 0 [(0, fork 3 [(24, fork 6 [(46, leaf)])]), (24, fork 5 [(0, fork 6 [(27, leaf)])])])])])])])]), (43, fork 4 [(33, fork 11 [(57, fork 0 [(0, fork 3 [(16, fork 6 [(46, fork 1 [(7, fork 2 [(15, fork 8 [(39, leaf)])]), (15, fork 7 [(7, fork 8 [(11, leaf)])])])])]), (16, fork 5 [(0, fork 6 [(17, fork 1 [(7, fork 2 [(15, fork 8 [(39, leaf)])]), (15, fork 7 [(7, fork 8 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified63 : pivots63.Good 0 606969 := by decide +kernel

def rec63 : Thirteen.Family 14 0 606969 := certified63.family

-- (12,75) K15040791783 · 15 rays · 15 pivot leaves
def part75_0 : Thirteen.Plan 15 9 :=
  fork 10 [(15, fork 9 [(48, fork 4 [(30, fork 0 [(24, fork 5 [(33, fork 7 [(14, fork 8 [(19, fork 12 [(26, fork 13 [(35, leaf)])])])])])]), (33, fork 0 [(1, fork 12 [(37, fork 13 [(35, fork 1 [(14, fork 3 [(30, fork 8 [(44, leaf)])]), (30, fork 7 [(14, fork 8 [(19, leaf)])])])])])]), (35, fork 12 [(58, fork 5 [(1, fork 6 [(33, fork 1 [(14, fork 3 [(24, fork 8 [(46, leaf)])]), (24, fork 7 [(14, fork 8 [(17, leaf)])])])]), (33, fork 0 [(1, fork 1 [(14, fork 3 [(30, fork 8 [(46, leaf)])]), (30, fork 7 [(14, fork 8 [(19, leaf)])])])])])])])]), (48, fork 2 [(15, fork 4 [(22, fork 0 [(16, fork 5 [(33, fork 7 [(6, fork 8 [(19, fork 12 [(18, fork 13 [(35, leaf)])])])])])]), (33, fork 0 [(1, fork 12 [(37, fork 13 [(35, fork 1 [(6, fork 3 [(22, fork 8 [(44, leaf)])]), (22, fork 7 [(6, fork 8 [(19, leaf)])])])])])]), (35, fork 12 [(58, fork 5 [(1, fork 6 [(33, fork 1 [(6, fork 3 [(16, fork 8 [(46, leaf)])]), (16, fork 7 [(6, fork 8 [(17, leaf)])])])]), (33, fork 0 [(1, fork 1 [(6, fork 3 [(22, fork 8 [(46, leaf)])]), (22, fork 7 [(6, fork 8 [(19, leaf)])])])])])])])])]

def pivots75 : Pivots 15 where
  seeds := ![seed228, seed157, seed024, seed010, seed001, seed227, seed002, seed156, seed003, seed154, seed012, seed022, seed068, seed070, seed237]
  tree := fork 11 [(22, fork 0 [(16, fork 2 [(30, fork 5 [(33, fork 7 [(6, fork 8 [(19, fork 10 [(48, fork 12 [(18, fork 13 [(35, fork 14 [(55, leaf)])])])])])])])])]), (55, part75_0)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified75 : pivots75.Good 0 543219 := by decide +kernel

def rec75 : Thirteen.Family 15 0 543219 := certified75.family

-- (12,262) K77510741591 · 14 rays · 9 pivot leaves
def pivots262 : Pivots 14 where
  seeds := ![seed228, seed157, seed024, seed010, seed227, seed002, seed156, seed003, seed154, seed012, seed021, seed022, seed068, seed237]
  tree := fork 10 [(39, fork 11 [(22, fork 0 [(16, fork 2 [(30, fork 4 [(33, fork 6 [(6, fork 7 [(19, fork 9 [(48, fork 12 [(18, fork 13 [(43, leaf)])])])])])])])]), (43, fork 12 [(58, fork 4 [(1, fork 5 [(33, fork 7 [(17, fork 6 [(46, fork 1 [(16, fork 2 [(28, fork 9 [(48, leaf)])]), (28, fork 8 [(16, fork 9 [(15, leaf)])])])]), (46, fork 3 [(17, fork 1 [(6, fork 2 [(14, fork 9 [(48, leaf)])]), (14, fork 8 [(6, fork 9 [(15, leaf)])])])])])]), (33, fork 0 [(1, fork 7 [(19, fork 6 [(46, fork 1 [(22, fork 2 [(30, fork 9 [(48, leaf)])]), (30, fork 8 [(22, fork 9 [(15, leaf)])])])]), (46, fork 3 [(19, fork 1 [(6, fork 2 [(14, fork 9 [(48, leaf)])]), (14, fork 8 [(6, fork 9 [(15, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified262 : pivots262.Good 0 543475 := by decide +kernel

def rec262 : Thirteen.Family 14 0 543475 := certified262.family

-- (12,381) K214832254235 · 17 rays · 23 pivot leaves
def pivots381 : Pivots 17 where
  seeds := ![seed157, seed293, seed006, seed053, seed007, seed023, seed009, seed013, seed155, seed051, seed021, seed022, seed068, seed199, seed426, seed214, seed204]
  tree := fork 1 [(3, fork 2 [(35, fork 12 [(58, fork 0 [(0, fork 7 [(48, fork 3 [(7, fork 5 [(12, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])]), (12, fork 9 [(7, fork 4 [(19, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(19, fork 11 [(8, leaf)])])])])])]), (8, fork 3 [(12, fork 4 [(27, fork 6 [(40, fork 7 [(9, fork 8 [(0, fork 9 [(55, leaf)])])])])])]), (12, fork 7 [(15, fork 8 [(0, fork 9 [(7, fork 4 [(44, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(44, fork 11 [(8, leaf)])])])])])])])])]), (7, fork 12 [(5, fork 2 [(17, fork 0 [(4, fork 5 [(44, fork 7 [(48, fork 10 [(36, fork 11 [(23, fork 13 [(19, fork 16 [(35, leaf)])])])])])])]), (35, fork 13 [(3, fork 0 [(4, fork 5 [(12, fork 7 [(48, fork 4 [(17, fork 10 [(36, fork 11 [(23, leaf)])]), (36, fork 6 [(17, fork 11 [(55, leaf)])])])])]), (12, fork 7 [(15, fork 8 [(4, fork 4 [(44, fork 10 [(36, fork 11 [(40, leaf)])]), (36, fork 6 [(44, fork 11 [(55, leaf)])])])])])])])])]), (15, fork 0 [(12, fork 8 [(48, fork 12 [(13, fork 2 [(25, fork 6 [(44, fork 9 [(36, fork 11 [(9, fork 13 [(27, fork 15 [(35, leaf)])])])])]), (35, fork 9 [(7, fork 13 [(3, fork 4 [(44, fork 10 [(25, fork 11 [(40, leaf)])]), (25, fork 6 [(44, fork 11 [(9, leaf)])])])])])])])])]), (35, fork 12 [(29, fork 7 [(9, fork 4 [(25, fork 6 [(40, fork 9 [(55, fork 3 [(15, fork 0 [(12, fork 8 [(48, fork 13 [(3, leaf)])])]), (12, fork 8 [(28, fork 13 [(8, fork 14 [(15, leaf)])])])])])])]), (15, fork 0 [(12, fork 8 [(48, fork 9 [(7, fork 13 [(3, fork 4 [(44, fork 10 [(25, fork 11 [(40, leaf)])]), (25, fork 6 [(44, fork 11 [(9, leaf)])])])])])])]), (48, fork 0 [(28, fork 13 [(3, fork 3 [(7, fork 5 [(15, fork 4 [(17, fork 10 [(25, fork 11 [(23, leaf)])]), (25, fork 6 [(17, fork 11 [(55, leaf)])])])]), (15, fork 9 [(7, fork 4 [(17, fork 10 [(25, fork 11 [(40, leaf)])]), (25, fork 6 [(17, fork 11 [(9, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified381 : pivots381.Good 0 544541 := by decide +kernel

def rec381 : Thirteen.Family 17 0 544541 := certified381.family

-- (12,435) K302040547335 · 13 rays · 7 pivot leaves
def pivots435 : Pivots 13 where
  seeds := ![seed246, seed228, seed157, seed010, seed227, seed002, seed156, seed003, seed154, seed022, seed045, seed068, seed199]
  tree := fork 8 [(48, fork 9 [(55, fork 10 [(59, fork 0 [(1, fork 5 [(33, fork 11 [(13, fork 12 [(3, fork 2 [(12, fork 3 [(28, fork 7 [(46, leaf)])]), (28, fork 6 [(12, fork 7 [(17, leaf)])])])])])]), (3, fork 11 [(61, fork 4 [(1, fork 5 [(33, fork 2 [(14, fork 3 [(28, fork 7 [(46, leaf)])]), (28, fork 6 [(14, fork 7 [(17, leaf)])])])]), (33, fork 1 [(1, fork 2 [(14, fork 3 [(30, fork 7 [(46, leaf)])]), (30, fork 6 [(14, fork 7 [(31, leaf)])])])])])]), (17, fork 2 [(28, fork 4 [(1, fork 5 [(31, fork 6 [(46, fork 11 [(29, fork 12 [(3, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified435 : pivots435.Good 0 674023 := by decide +kernel

def rec435 : Thirteen.Family 13 0 674023 := certified435.family

-- (12,905) K13194176235095 · 13 rays · 6 pivot leaves
def pivots905 : Pivots 13 where
  seeds := ![seed228, seed157, seed156, seed007, seed023, seed009, seed154, seed013, seed155, seed021, seed022, seed045, seed068]
  tree := fork 0 [(1, fork 11 [(59, fork 12 [(61, fork 1 [(14, fork 6 [(32, fork 7 [(15, fork 8 [(30, fork 3 [(44, fork 9 [(39, fork 10 [(40, leaf)])]), (39, fork 5 [(44, fork 10 [(55, leaf)])])])])])]), (30, fork 2 [(32, fork 4 [(14, fork 7 [(48, fork 3 [(19, fork 9 [(39, fork 10 [(23, leaf)])]), (39, fork 5 [(19, fork 10 [(55, leaf)])])])])]), (14, fork 6 [(32, fork 7 [(15, fork 3 [(19, fork 9 [(39, fork 10 [(23, leaf)])]), (39, fork 5 [(19, fork 10 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified905 : pivots905.Good 0 675411 := by decide +kernel

def rec905 : Thirteen.Family 13 0 675411 := certified905.family

-- (12,1536) K571754637511751 · 15 rays · 15 pivot leaves
def pivots1536 : Pivots 15 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed154, seed018, seed021, seed022, seed148, seed152, seed150, seed256, seed042, seed045]
  tree := fork 9 [(48, fork 10 [(30, fork 3 [(6, fork 4 [(31, fork 0 [(1, fork 7 [(39, fork 11 [(56, fork 6 [(22, fork 13 [(45, fork 14 [(20, leaf)])]), (45, fork 8 [(22, fork 14 [(59, leaf)])])])])]), (20, fork 6 [(22, fork 7 [(52, fork 11 [(43, fork 12 [(1, fork 13 [(59, leaf)])])])])])])])]), (39, fork 0 [(1, fork 11 [(56, fork 1 [(6, fork 2 [(30, fork 4 [(38, fork 6 [(54, fork 13 [(45, fork 14 [(52, leaf)])]), (45, fork 8 [(54, fork 14 [(59, leaf)])])])])]), (30, fork 3 [(6, fork 4 [(31, fork 6 [(54, fork 13 [(45, fork 14 [(52, leaf)])]), (45, fork 8 [(54, fork 14 [(59, leaf)])])])])])])])]), (56, fork 0 [(1, fork 7 [(39, fork 1 [(6, fork 2 [(30, fork 4 [(46, fork 6 [(41, fork 13 [(45, fork 14 [(43, leaf)])]), (45, fork 8 [(41, fork 14 [(59, leaf)])])])])]), (30, fork 3 [(6, fork 4 [(31, fork 6 [(41, fork 13 [(45, fork 14 [(43, leaf)])]), (45, fork 8 [(41, fork 14 [(59, leaf)])])])])])])])])]), (56, fork 0 [(1, fork 5 [(48, fork 7 [(39, fork 1 [(14, fork 2 [(30, fork 4 [(46, fork 6 [(41, fork 13 [(45, fork 14 [(43, leaf)])]), (45, fork 8 [(41, fork 14 [(59, leaf)])])])])]), (30, fork 3 [(14, fork 4 [(31, fork 6 [(41, fork 13 [(45, fork 14 [(43, leaf)])]), (45, fork 8 [(41, fork 14 [(59, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1536 : pivots1536.Good 0 191075 := by decide +kernel

def rec1536 : Thirteen.Family 15 0 191075 := certified1536.family

-- (12,1947) K9572348234565459 · 11 rays · 2 pivot leaves
def pivots1947 : Pivots 11 where
  seeds := ![seed228, seed157, seed156, seed007, seed023, seed009, seed035, seed045, seed063, seed064, seed068]
  tree := fork 0 [(1, fork 1 [(30, fork 2 [(32, fork 3 [(39, fork 4 [(15, fork 5 [(23, fork 8 [(49, fork 6 [(52, fork 9 [(54, fork 10 [(58, leaf)])]), (54, fork 7 [(52, fork 10 [(50, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1947 : pivots1947.Good 0 726611 := by decide +kernel

def rec1947 : Thirteen.Family 11 0 726611 := certified1947.family

-- (12,2057) K22522413364283959 · 12 rays · 4 pivot leaves
def pivots2057 : Pivots 12 where
  seeds := ![seed228, seed157, seed156, seed007, seed023, seed009, seed021, seed022, seed035, seed045, seed064, seed068]
  tree := fork 0 [(1, fork 1 [(30, fork 2 [(32, fork 4 [(15, fork 3 [(19, fork 6 [(39, fork 7 [(23, fork 8 [(59, fork 10 [(57, fork 11 [(58, leaf)])]), (57, fork 9 [(59, fork 11 [(50, leaf)])])])])]), (39, fork 5 [(19, fork 7 [(55, fork 8 [(59, fork 10 [(57, fork 11 [(58, leaf)])]), (57, fork 9 [(59, fork 11 [(50, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2057 : pivots2057.Good 0 738899 := by decide +kernel

def rec2057 : Thirteen.Family 12 0 738899 := certified2057.family

-- (12,2080) K36028805621482983 · 15 rays · 18 pivot leaves
def pivots2080 : Pivots 15 where
  seeds := ![seed228, seed157, seed227, seed156, seed007, seed023, seed009, seed154, seed013, seed155, seed021, seed022, seed068, seed071, seed238]
  tree := fork 2 [(1, fork 12 [(29, fork 13 [(33, fork 1 [(14, fork 7 [(32, fork 8 [(15, fork 9 [(28, fork 4 [(46, fork 10 [(25, fork 11 [(40, leaf)])]), (25, fork 6 [(46, fork 11 [(55, leaf)])])])])])]), (28, fork 3 [(32, fork 5 [(14, fork 8 [(48, fork 4 [(17, fork 10 [(25, fork 11 [(23, leaf)])]), (25, fork 6 [(17, fork 11 [(55, leaf)])])])])]), (14, fork 7 [(32, fork 8 [(15, fork 4 [(17, fork 10 [(25, fork 11 [(23, leaf)])]), (25, fork 6 [(17, fork 11 [(55, leaf)])])])])])])])])]), (32, fork 12 [(34, fork 0 [(1, fork 13 [(33, fork 1 [(6, fork 5 [(14, fork 8 [(48, fork 4 [(17, fork 10 [(38, fork 11 [(23, leaf)])]), (38, fork 6 [(17, fork 11 [(55, leaf)])])])])]), (14, fork 8 [(15, fork 9 [(6, fork 4 [(46, fork 10 [(38, fork 11 [(40, leaf)])]), (38, fork 6 [(46, fork 11 [(55, leaf)])])])])])])]), (17, fork 1 [(6, fork 5 [(46, fork 8 [(48, fork 10 [(38, fork 11 [(23, fork 13 [(19, fork 14 [(1, leaf)])])])])])])])])]), (33, fork 0 [(1, fork 12 [(58, fork 1 [(14, fork 7 [(32, fork 8 [(15, fork 9 [(30, fork 4 [(46, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(46, fork 11 [(55, leaf)])])])])])]), (30, fork 3 [(32, fork 5 [(14, fork 8 [(48, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])])]), (14, fork 7 [(32, fork 8 [(15, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])])])])])])]), (40, fork 0 [(1, fork 1 [(14, fork 4 [(46, fork 7 [(32, fork 8 [(15, fork 9 [(23, fork 10 [(55, fork 12 [(42, fork 13 [(33, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2080 : pivots2080.Good 0 544467 := by decide +kernel

def rec2080 : Thirteen.Family 15 0 544467 := certified2080.family

-- (12,2125) K36029089078838247 · 13 rays · 6 pivot leaves
def pivots2125 : Pivots 13 where
  seeds := ![seed228, seed157, seed156, seed006, seed007, seed023, seed009, seed154, seed013, seed155, seed021, seed022, seed068]
  tree := fork 0 [(1, fork 3 [(35, fork 12 [(58, fork 1 [(14, fork 7 [(32, fork 8 [(15, fork 9 [(30, fork 4 [(44, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(44, fork 11 [(55, leaf)])])])])])]), (30, fork 2 [(32, fork 5 [(14, fork 8 [(48, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])])]), (14, fork 7 [(32, fork 8 [(15, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2125 : pivots2125.Good 0 544595 := by decide +kernel

def rec2125 : Thirteen.Family 13 0 544595 := certified2125.family

-- (12,2381) K72070788178511293 · 14 rays · 8 pivot leaves
def pivots2381 : Pivots 14 where
  seeds := ![seed228, seed157, seed006, seed053, seed007, seed023, seed009, seed013, seed155, seed051, seed021, seed022, seed068, seed239]
  tree := fork 2 [(35, fork 0 [(1, fork 12 [(58, fork 1 [(30, fork 7 [(48, fork 3 [(7, fork 5 [(14, fork 4 [(19, fork 10 [(27, fork 11 [(23, leaf)])]), (27, fork 6 [(19, fork 11 [(55, leaf)])])])]), (14, fork 9 [(7, fork 4 [(19, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(19, fork 11 [(8, leaf)])])])])])]), (8, fork 3 [(14, fork 4 [(27, fork 6 [(40, fork 7 [(11, fork 8 [(30, fork 9 [(55, leaf)])])])])])]), (14, fork 7 [(15, fork 8 [(30, fork 9 [(7, fork 4 [(44, fork 10 [(27, fork 11 [(40, leaf)])]), (27, fork 6 [(44, fork 11 [(8, leaf)])])])])])])])]), (8, fork 3 [(14, fork 4 [(27, fork 6 [(40, fork 7 [(11, fork 8 [(30, fork 9 [(55, fork 12 [(10, fork 13 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2381 : pivots2381.Good 0 544539 := by decide +kernel

def rec2381 : Thirteen.Family 14 0 544539 := certified2381.family

-- (12,3077) K2305843722731913991 · 13 rays · 8 pivot leaves
def pivots3077 : Pivots 13 where
  seeds := ![seed246, seed228, seed157, seed156, seed007, seed009, seed021, seed022, seed035, seed045, seed064, seed068, seed199]
  tree := fork 3 [(32, fork 0 [(1, fork 2 [(28, fork 12 [(3, fork 4 [(47, fork 6 [(39, fork 7 [(23, fork 8 [(59, fork 10 [(57, fork 11 [(5, leaf)])]), (57, fork 9 [(59, fork 11 [(13, leaf)])])])])]), (39, fork 5 [(47, fork 7 [(55, fork 8 [(59, fork 10 [(57, fork 11 [(5, leaf)])]), (57, fork 9 [(59, fork 11 [(13, leaf)])])])])])])])]), (3, fork 1 [(1, fork 2 [(30, fork 4 [(47, fork 6 [(39, fork 7 [(23, fork 8 [(59, fork 10 [(57, fork 11 [(58, leaf)])]), (57, fork 9 [(59, fork 11 [(50, leaf)])])])])]), (39, fork 5 [(47, fork 7 [(55, fork 8 [(59, fork 10 [(57, fork 11 [(58, leaf)])]), (57, fork 9 [(59, fork 11 [(50, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3077 : pivots3077.Good 0 738887 := by decide +kernel

def rec3077 : Thirteen.Family 13 0 738887 := certified3077.family

-- (12,3318) K3458799771207114813 · 13 rays · 6 pivot leaves
def pivots3318 : Pivots 13 where
  seeds := ![seed228, seed157, seed156, seed007, seed023, seed009, seed154, seed013, seed155, seed021, seed022, seed064, seed068]
  tree := fork 0 [(1, fork 11 [(57, fork 12 [(58, fork 1 [(14, fork 6 [(32, fork 7 [(15, fork 8 [(30, fork 3 [(44, fork 9 [(27, fork 10 [(40, leaf)])]), (27, fork 5 [(44, fork 10 [(55, leaf)])])])])])]), (30, fork 2 [(32, fork 4 [(14, fork 7 [(48, fork 3 [(19, fork 9 [(27, fork 10 [(23, leaf)])]), (27, fork 5 [(19, fork 10 [(55, leaf)])])])])]), (14, fork 6 [(32, fork 7 [(15, fork 3 [(19, fork 9 [(27, fork 10 [(23, leaf)])]), (27, fork 5 [(19, fork 10 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3318 : pivots3318.Good 0 609875 := by decide +kernel

def rec3318 : Thirteen.Family 13 0 609875 := certified3318.family

-- (12,3524) K4650037370551275779 · 12 rays · 4 pivot leaves
def pivots3524 : Pivots 12 where
  seeds := ![seed228, seed157, seed156, seed006, seed007, seed009, seed154, seed155, seed021, seed022, seed064, seed068]
  tree := fork 0 [(1, fork 3 [(35, fork 10 [(57, fork 11 [(58, fork 1 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(44, fork 8 [(27, fork 9 [(40, leaf)])]), (27, fork 5 [(44, fork 9 [(11, leaf)])])])])]), (30, fork 2 [(14, fork 6 [(48, fork 4 [(19, fork 8 [(27, fork 9 [(23, leaf)])]), (27, fork 5 [(19, fork 9 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3524 : pivots3524.Good 0 610115 := by decide +kernel

def rec3524 : Thirteen.Family 12 0 610115 := certified3524.family

-- (12,3673) K5764607592894567707 · 13 rays · 6 pivot leaves
def pivots3673 : Pivots 13 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed007, seed009, seed154, seed155, seed021, seed022, seed064, seed068]
  tree := fork 0 [(1, fork 11 [(57, fork 12 [(58, fork 1 [(14, fork 2 [(30, fork 4 [(31, fork 7 [(48, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(11, leaf)])])])])]), (31, fork 7 [(32, fork 8 [(30, fork 5 [(44, fork 9 [(39, fork 10 [(40, leaf)])]), (39, fork 6 [(44, fork 10 [(11, leaf)])])])])])]), (30, fork 3 [(14, fork 4 [(31, fork 7 [(48, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3673 : pivots3673.Good 0 609891 := by decide +kernel

def rec3673 : Thirteen.Family 13 0 609891 := certified3673.family

end QubitSettings.Seven.Census.Deletion.Ten.NewRays
