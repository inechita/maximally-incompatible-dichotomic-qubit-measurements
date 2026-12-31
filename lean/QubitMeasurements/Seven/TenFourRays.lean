import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the four-column comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.FourRays

open Thirteen Rays

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh672 : Thirteen.Fits 7323692374179820558229326913840880353899111059926736412333310692763764850944 63115687336513064320316728 ∧ Thirteen.Supports 7323692374179820558229326913840880353899111059926736412333310692763764850944 13417067655517437556 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed672 : Seed := ⟨_, _, _, fresh672.1, fresh672.2⟩

-- (12,116) K21760091019 · 15 rays · 10 pivot leaves
def pivots116 : Pivots 15 where
  seeds := ![seed157, seed054, seed024, seed010, seed001, seed002, seed156, seed003, seed022, seed052, seed064, seed182, seed044, seed040, seed082]
  tree := fork 1 [(7, fork 8 [(55, fork 2 [(15, fork 10 [(50, fork 4 [(33, fork 12 [(35, fork 13 [(37, fork 0 [(0, fork 3 [(26, fork 7 [(46, leaf)])]), (26, fork 6 [(0, fork 7 [(19, leaf)])])])])]), (35, fork 5 [(33, fork 13 [(60, fork 0 [(0, fork 3 [(16, fork 7 [(46, leaf)])]), (16, fork 6 [(0, fork 7 [(17, leaf)])])])])])])]), (26, fork 4 [(33, fork 6 [(0, fork 7 [(19, fork 10 [(18, fork 12 [(16, fork 13 [(37, fork 14 [(15, leaf)])])])])])])])])]), (15, fork 8 [(11, fork 9 [(7, fork 10 [(50, fork 4 [(33, fork 12 [(35, fork 13 [(37, fork 0 [(0, fork 3 [(26, fork 7 [(46, leaf)])]), (26, fork 6 [(0, fork 7 [(27, leaf)])])])])]), (35, fork 5 [(33, fork 13 [(60, fork 0 [(0, fork 3 [(24, fork 7 [(46, leaf)])]), (24, fork 6 [(0, fork 7 [(17, leaf)])])])])])])]), (17, fork 0 [(24, fork 4 [(35, fork 5 [(27, fork 6 [(46, fork 10 [(25, fork 11 [(7, fork 13 [(60, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified116 : pivots116.Good 1 606713 := by decide +kernel

def rec116 : Thirteen.Family 15 1 606713 := certified116.family

-- (12,189) K31943824209 · 14 rays · 6 pivot leaves
def pivots189 : Pivots 14 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed021, seed022, seed035, seed064, seed040, seed166, seed147, seed153, seed177]
  tree := fork 0 [(26, fork 1 [(39, fork 3 [(15, fork 4 [(19, fork 6 [(55, fork 7 [(27, fork 8 [(50, fork 9 [(37, fork 10 [(30, fork 12 [(63, leaf)])])])])])])])])]), (30, fork 1 [(35, fork 3 [(11, fork 2 [(27, fork 4 [(23, fork 8 [(54, fork 9 [(52, fork 11 [(55, fork 12 [(59, fork 13 [(15, leaf)])])])])])])]), (15, fork 8 [(50, fork 9 [(5, fork 4 [(19, fork 6 [(23, fork 5 [(26, fork 7 [(27, fork 12 [(63, leaf)])]), (27, fork 11 [(26, fork 12 [(59, leaf)])])])]), (23, fork 2 [(19, fork 5 [(55, fork 7 [(11, fork 12 [(63, leaf)])]), (11, fork 11 [(55, fork 12 [(59, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified189 : pivots189.Good 1 2967313 := by decide +kernel

def rec189 : Thirteen.Family 14 1 2967313 := certified189.family

-- (12,368) K197652394247 · 15 rays · 8 pivot leaves
def pivots368 : Pivots 15 where
  seeds := ![seed157, seed004, seed006, seed007, seed023, seed009, seed035, seed037, seed062, seed063, seed064, seed066, seed040, seed166, seed083]
  tree := fork 10 [(34, fork 0 [(0, fork 8 [(49, fork 4 [(15, fork 11 [(50, fork 12 [(5, fork 1 [(39, fork 5 [(17, fork 6 [(27, fork 7 [(35, leaf)])])]), (35, fork 3 [(39, fork 5 [(42, fork 6 [(59, leaf)])])])])])]), (42, fork 1 [(35, fork 3 [(17, fork 6 [(59, fork 11 [(23, fork 12 [(21, fork 14 [(15, leaf)])])])])])])])])]), (50, fork 4 [(15, fork 0 [(0, fork 12 [(5, fork 5 [(19, fork 6 [(27, fork 7 [(23, fork 1 [(39, fork 8 [(26, fork 9 [(34, leaf)])]), (26, fork 2 [(39, fork 9 [(49, leaf)])])])])]), (23, fork 3 [(19, fork 6 [(59, fork 1 [(35, fork 8 [(33, fork 9 [(34, leaf)])]), (33, fork 2 [(35, fork 9 [(49, leaf)])])])])])])]), (26, fork 2 [(39, fork 5 [(19, fork 6 [(27, fork 7 [(33, fork 9 [(49, fork 12 [(37, fork 13 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified368 : pivots368.Good 1 858001 := by decide +kernel

def rec368 : Thirteen.Family 15 1 858001 := certified368.family

-- (12,701) K2225602564631 · 13 rays · 7 pivot leaves
def pivots701 : Pivots 13 where
  seeds := ![seed228, seed157, seed024, seed010, seed156, seed003, seed018, seed229, seed021, seed022, seed064, seed115, seed040]
  tree := fork 8 [(39, fork 9 [(43, fork 12 [(60, fork 6 [(18, fork 0 [(16, fork 2 [(30, fork 4 [(2, fork 5 [(19, fork 7 [(51, fork 11 [(57, leaf)])])])])])]), (19, fork 4 [(32, fork 7 [(51, fork 0 [(16, fork 2 [(30, fork 10 [(18, fork 11 [(17, leaf)])])]), (17, fork 1 [(16, fork 2 [(31, fork 10 [(57, leaf)])])])])])]), (51, fork 5 [(19, fork 4 [(32, fork 0 [(16, fork 2 [(30, fork 10 [(18, fork 11 [(1, leaf)])])]), (1, fork 1 [(16, fork 2 [(15, fork 10 [(57, leaf)])])])])]), (32, fork 3 [(19, fork 0 [(0, fork 2 [(14, fork 10 [(2, fork 11 [(1, leaf)])])]), (1, fork 1 [(0, fork 2 [(15, fork 10 [(57, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified701 : pivots701.Good 1 615027 := by decide +kernel

def rec701 : Thirteen.Family 13 1 615027 := certified701.family

-- (12,814) K4621437371651 · 12 rays · 3 pivot leaves
def pivots814 : Pivots 12 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed166, seed153, seed177]
  tree := fork 6 [(49, fork 0 [(26, fork 1 [(39, fork 3 [(15, fork 4 [(19, fork 5 [(27, fork 7 [(50, fork 8 [(37, fork 9 [(30, fork 10 [(63, leaf)])])])])])])])]), (30, fork 1 [(35, fork 4 [(23, fork 2 [(26, fork 3 [(15, fork 5 [(27, fork 7 [(50, fork 8 [(5, fork 10 [(63, leaf)])])])])]), (27, fork 3 [(11, fork 7 [(54, fork 8 [(52, fork 10 [(59, fork 11 [(26, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified814 : pivots814.Good 1 2955025 := by decide +kernel

def rec814 : Thirteen.Family 12 1 2955025 := certified814.family

-- (12,820) K5497563652917 · 16 rays · 14 pivot leaves
def pivots820 : Pivots 16 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed011, seed013, seed155, seed035, seed134, seed140, seed063, seed064, seed040, seed166, seed163]
  tree := fork 8 [(9, fork 0 [(8, fork 4 [(40, fork 5 [(15, fork 7 [(50, fork 13 [(13, fork 2 [(27, fork 1 [(39, fork 9 [(59, fork 11 [(57, leaf)])])]), (39, fork 9 [(35, fork 11 [(34, fork 15 [(27, leaf)])])])])])])])])]), (27, fork 1 [(39, fork 13 [(37, fork 0 [(8, fork 4 [(40, fork 7 [(26, fork 9 [(59, fork 5 [(49, fork 6 [(15, fork 12 [(57, leaf)])]), (15, fork 11 [(49, fork 12 [(9, leaf)])])])])])]), (26, fork 4 [(19, fork 3 [(8, fork 9 [(59, fork 5 [(49, fork 6 [(15, fork 12 [(57, leaf)])]), (15, fork 11 [(49, fork 12 [(50, leaf)])])])]), (15, fork 9 [(48, fork 11 [(49, fork 12 [(50, fork 14 [(8, leaf)])])])])])])])])]), (57, fork 1 [(34, fork 5 [(49, fork 13 [(61, fork 0 [(2, fork 6 [(50, fork 2 [(19, fork 3 [(40, fork 9 [(23, fork 10 [(27, leaf)])])]), (27, fork 3 [(8, fork 4 [(19, fork 9 [(59, leaf)])])])])]), (8, fork 2 [(27, fork 4 [(40, fork 6 [(9, fork 7 [(2, fork 9 [(59, leaf)])])])])])])])])]), (59, fork 1 [(35, fork 2 [(27, fork 13 [(5, fork 0 [(0, fork 3 [(8, fork 4 [(23, fork 5 [(49, fork 6 [(48, fork 12 [(57, leaf)])]), (48, fork 11 [(49, fork 12 [(50, leaf)])])])])]), (8, fork 4 [(40, fork 7 [(0, fork 5 [(49, fork 6 [(15, fork 12 [(57, leaf)])]), (15, fork 11 [(49, fork 12 [(9, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified820 : pivots820.Good 1 859921 := by decide +kernel

def rec820 : Thirteen.Family 16 1 859921 := certified820.family

-- (12,1059) K71468264440205 · 17 rays · 16 pivot leaves
def part1059_0 : Thirteen.Plan 17 7 :=
  fork 8 [(11, fork 6 [(36, fork 1 [(14, fork 2 [(27, fork 9 [(52, fork 10 [(39, fork 13 [(32, leaf)])])])])]), (39, fork 9 [(52, fork 13 [(56, fork 1 [(14, fork 2 [(24, fork 4 [(36, leaf)])]), (24, fork 3 [(14, fork 4 [(27, leaf)])])])])]), (52, fork 10 [(39, fork 13 [(43, fork 1 [(14, fork 2 [(30, fork 4 [(36, leaf)])]), (30, fork 3 [(14, fork 4 [(27, leaf)])])])])])]), (22, fork 3 [(6, fork 4 [(31, fork 7 [(52, fork 10 [(7, fork 11 [(30, fork 12 [(43, leaf)])])])])])]), (43, fork 7 [(11, fork 6 [(52, fork 10 [(56, fork 1 [(14, fork 2 [(30, fork 4 [(32, leaf)])]), (30, fork 3 [(14, fork 4 [(31, leaf)])])])])]), (52, fork 10 [(7, fork 11 [(11, fork 1 [(6, fork 2 [(22, fork 4 [(32, leaf)])]), (22, fork 3 [(6, fork 4 [(31, leaf)])])])])])]), (52, fork 10 [(7, fork 11 [(39, fork 12 [(43, fork 1 [(6, fork 2 [(22, fork 4 [(36, leaf)])]), (22, fork 3 [(6, fork 4 [(31, leaf)])])])])]), (39, fork 12 [(11, fork 13 [(7, fork 1 [(6, fork 2 [(30, fork 4 [(36, leaf)])]), (30, fork 3 [(6, fork 4 [(27, leaf)])])])])])])]

def pivots1059 : Pivots 17 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed018, seed051, seed021, seed022, seed052, seed028, seed152, seed150, seed029, seed256, seed068, seed242]
  tree := fork 5 [(22, fork 0 [(20, fork 3 [(6, fork 4 [(31, fork 7 [(52, fork 10 [(7, fork 11 [(30, fork 12 [(43, fork 14 [(51, fork 15 [(61, leaf)])])])])])])])])]), (51, fork 0 [(1, fork 15 [(61, part1059_0)]), (24, fork 3 [(14, fork 4 [(27, fork 6 [(39, fork 8 [(11, fork 9 [(30, fork 13 [(56, fork 15 [(26, fork 16 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1059 : pivots1059.Good 0 582251 := by decide +kernel

def rec1059 : Thirteen.Family 17 0 582251 := certified1059.family

-- (12,1099) K109951163183399 · 16 rays · 18 pivot leaves
def pivots1099 : Pivots 16 where
  seeds := ![seed246, seed228, seed157, seed156, seed007, seed009, seed154, seed155, seed018, seed021, seed022, seed068, seed199, seed196, seed261, seed176]
  tree := fork 11 [(5, fork 0 [(1, fork 6 [(32, fork 2 [(28, fork 8 [(12, fork 12 [(14, fork 13 [(48, fork 4 [(46, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 5 [(46, fork 10 [(52, leaf)])])])])])]), (12, fork 7 [(28, fork 12 [(14, fork 13 [(51, fork 4 [(46, fork 9 [(39, fork 10 [(40, leaf)])]), (39, fork 5 [(46, fork 10 [(55, leaf)])])])])])]), (14, fork 7 [(28, fork 8 [(12, fork 13 [(58, fork 4 [(46, fork 9 [(39, fork 10 [(42, leaf)])]), (39, fork 5 [(46, fork 10 [(53, leaf)])])])])])])]), (48, fork 2 [(28, fork 3 [(32, fork 8 [(51, fork 12 [(58, fork 4 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 5 [(47, fork 10 [(52, leaf)])])])])])])]), (52, fork 2 [(28, fork 3 [(32, fork 4 [(39, fork 5 [(43, fork 8 [(55, fork 12 [(53, fork 13 [(48, leaf)])])])])])])])])]), (42, fork 2 [(14, fork 4 [(46, fork 6 [(32, fork 7 [(43, fork 8 [(40, fork 1 [(1, fork 9 [(11, fork 13 [(3, fork 15 [(5, leaf)])])]), (5, fork 0 [(1, fork 9 [(53, fork 13 [(58, leaf)])])])])])])])])]), (53, fork 0 [(11, fork 4 [(39, fork 8 [(55, fork 1 [(5, fork 13 [(58, fork 2 [(14, fork 5 [(42, fork 6 [(32, fork 7 [(28, leaf)])])]), (28, fork 3 [(14, fork 5 [(43, fork 6 [(52, leaf)])])])])]), (28, fork 3 [(14, fork 5 [(43, fork 6 [(52, fork 13 [(30, fork 14 [(5, leaf)])])])])])])])])]), (58, fork 0 [(3, fork 1 [(5, fork 8 [(51, fork 2 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(46, fork 9 [(39, fork 10 [(42, leaf)])]), (39, fork 5 [(46, fork 10 [(53, leaf)])])])])]), (30, fork 3 [(14, fork 6 [(48, fork 4 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 5 [(47, fork 10 [(53, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1099 : pivots1099.Good 0 552519 := by decide +kernel

def rec1099 : Thirteen.Family 16 0 552519 := certified1099.family

-- (12,1230) K175933671869959 · 15 rays · 10 pivot leaves
def pivots1230 : Pivots 15 where
  seeds := ![seed157, seed007, seed023, seed009, seed035, seed062, seed063, seed064, seed066, seed040, seed083, seed153, seed073, seed177, seed672]
  tree := fork 1 [(17, fork 2 [(42, fork 5 [(49, fork 7 [(34, fork 8 [(23, fork 9 [(21, fork 0 [(0, fork 4 [(59, fork 10 [(24, fork 12 [(63, leaf)])])]), (24, fork 4 [(27, fork 11 [(0, fork 12 [(39, leaf)])])])])])])])])]), (24, fork 2 [(8, fork 9 [(28, fork 11 [(0, fork 3 [(17, fork 4 [(27, fork 5 [(49, fork 7 [(34, fork 8 [(23, fork 12 [(39, leaf)])])])])]), (23, fork 5 [(30, fork 4 [(27, fork 6 [(17, fork 7 [(54, fork 12 [(39, leaf)])])]), (54, fork 6 [(34, fork 12 [(50, fork 14 [(27, leaf)])])])])])])])])]), (27, fork 2 [(11, fork 9 [(52, fork 11 [(59, fork 0 [(24, fork 12 [(39, fork 3 [(23, fork 5 [(30, fork 6 [(17, fork 7 [(54, leaf)])])]), (17, fork 5 [(49, fork 7 [(34, fork 8 [(23, leaf)])])])])]), (30, fork 3 [(23, fork 6 [(49, fork 7 [(54, fork 12 [(33, fork 13 [(24, leaf)])])])])])])])])]), (39, fork 0 [(24, fork 2 [(15, fork 4 [(27, fork 9 [(5, fork 11 [(63, fork 3 [(23, fork 5 [(33, fork 6 [(17, fork 7 [(50, leaf)])])]), (17, fork 5 [(49, fork 7 [(34, fork 8 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1230 : pivots1230.Good 1 2954897 := by decide +kernel

def rec1230 : Thirteen.Family 15 1 2954897 := certified1230.family

-- (12,1748) K2533281235636273 · 13 rays · 8 pivot leaves
def pivots1748 : Pivots 13 where
  seeds := ![seed246, seed228, seed157, seed156, seed007, seed009, seed154, seed155, seed021, seed022, seed064, seed068, seed199]
  tree := fork 10 [(57, fork 0 [(1, fork 11 [(5, fork 12 [(3, fork 2 [(12, fork 6 [(32, fork 7 [(28, fork 4 [(44, fork 8 [(39, fork 9 [(40, leaf)])]), (39, fork 5 [(44, fork 9 [(55, leaf)])])])])]), (28, fork 3 [(12, fork 6 [(48, fork 4 [(47, fork 8 [(39, fork 9 [(23, leaf)])]), (39, fork 5 [(47, fork 9 [(55, leaf)])])])])])])])]), (3, fork 1 [(1, fork 11 [(58, fork 2 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(44, fork 8 [(39, fork 9 [(40, leaf)])]), (39, fork 5 [(44, fork 9 [(55, leaf)])])])])]), (30, fork 3 [(14, fork 6 [(48, fork 4 [(47, fork 8 [(39, fork 9 [(23, leaf)])]), (39, fork 5 [(47, fork 9 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1748 : pivots1748.Good 0 609863 := by decide +kernel

def rec1748 : Thirteen.Family 13 0 609863 := certified1748.family

-- (12,1837) K4538861310183455 · 13 rays · 11 pivot leaves
def pivots1837 : Pivots 13 where
  seeds := ![seed228, seed157, seed227, seed156, seed007, seed009, seed154, seed155, seed021, seed022, seed068, seed071, seed147]
  tree := fork 12 [(63, fork 2 [(1, fork 10 [(29, fork 11 [(33, fork 1 [(14, fork 6 [(32, fork 7 [(28, fork 4 [(46, fork 8 [(25, fork 9 [(40, leaf)])]), (25, fork 5 [(46, fork 9 [(11, leaf)])])])])]), (28, fork 3 [(14, fork 6 [(48, fork 4 [(17, fork 8 [(25, fork 9 [(23, leaf)])]), (25, fork 5 [(17, fork 9 [(11, leaf)])])])])])])])]), (32, fork 0 [(1, fork 1 [(14, fork 7 [(48, fork 10 [(34, fork 11 [(33, fork 4 [(46, fork 8 [(38, fork 9 [(40, leaf)])]), (38, fork 5 [(46, fork 9 [(11, leaf)])])])])])])])]), (33, fork 0 [(1, fork 10 [(58, fork 1 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(46, fork 8 [(27, fork 9 [(40, leaf)])]), (27, fork 5 [(46, fork 9 [(11, leaf)])])])])]), (30, fork 3 [(14, fork 6 [(48, fork 4 [(19, fork 8 [(27, fork 9 [(23, leaf)])]), (27, fork 5 [(19, fork 9 [(11, leaf)])])])])])])])]), (40, fork 0 [(1, fork 1 [(14, fork 4 [(46, fork 6 [(32, fork 7 [(23, fork 8 [(11, fork 10 [(42, fork 11 [(33, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1837 : pivots1837.Good 0 2641603 := by decide +kernel

def rec1837 : Thirteen.Family 13 0 2641603 := certified1837.family

-- (12,1888) K9007214363018247 · 12 rays · 4 pivot leaves
def pivots1888 : Pivots 12 where
  seeds := ![seed228, seed157, seed156, seed007, seed009, seed154, seed155, seed021, seed022, seed064, seed068, seed147]
  tree := fork 0 [(1, fork 9 [(57, fork 10 [(58, fork 11 [(63, fork 1 [(14, fork 5 [(32, fork 6 [(30, fork 3 [(44, fork 7 [(27, fork 8 [(40, leaf)])]), (27, fork 4 [(44, fork 8 [(11, leaf)])])])])]), (30, fork 2 [(14, fork 5 [(48, fork 3 [(19, fork 7 [(27, fork 8 [(23, leaf)])]), (27, fork 4 [(19, fork 8 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1888 : pivots1888.Good 0 2707011 := by decide +kernel

def rec1888 : Thirteen.Family 12 0 2707011 := certified1888.family

-- (12,2082) K36028806686839259 · 15 rays · 19 pivot leaves
def pivots2082 : Pivots 15 where
  seeds := ![seed246, seed228, seed157, seed227, seed156, seed007, seed009, seed154, seed155, seed021, seed022, seed068, seed199, seed071, seed262]
  tree := fork 7 [(32, fork 8 [(48, fork 13 [(33, fork 0 [(1, fork 2 [(12, fork 11 [(29, fork 12 [(3, fork 5 [(46, fork 9 [(38, fork 10 [(40, leaf)])]), (38, fork 6 [(46, fork 10 [(55, leaf)])])])])])]), (3, fork 1 [(1, fork 2 [(14, fork 11 [(34, fork 5 [(46, fork 9 [(38, fork 10 [(40, leaf)])]), (38, fork 6 [(46, fork 10 [(55, leaf)])])])])])])])])]), (34, fork 0 [(3, fork 1 [(29, fork 2 [(14, fork 3 [(32, fork 8 [(48, fork 13 [(58, fork 5 [(46, fork 9 [(38, fork 10 [(42, leaf)])]), (38, fork 6 [(46, fork 10 [(55, leaf)])])])])])])])])]), (38, fork 6 [(46, fork 10 [(55, fork 13 [(39, fork 0 [(3, fork 1 [(25, fork 2 [(14, fork 3 [(32, fork 8 [(48, fork 11 [(34, leaf)])])])])]), (25, fork 11 [(29, fork 3 [(32, fork 2 [(12, fork 8 [(48, fork 12 [(3, leaf)])])]), (12, fork 8 [(28, fork 12 [(14, fork 14 [(32, leaf)])])])])])])])])]), (48, fork 2 [(14, fork 0 [(3, fork 1 [(28, fork 3 [(32, fork 11 [(34, fork 13 [(30, fork 5 [(46, fork 9 [(38, fork 10 [(23, leaf)])]), (38, fork 6 [(46, fork 10 [(55, leaf)])])])])])])])]), (28, fork 11 [(29, fork 3 [(1, fork 4 [(32, fork 12 [(3, fork 13 [(33, fork 5 [(17, fork 9 [(25, fork 10 [(23, leaf)])]), (25, fork 6 [(17, fork 10 [(55, leaf)])])])])])]), (32, fork 0 [(1, fork 12 [(14, fork 13 [(33, fork 5 [(46, fork 9 [(38, fork 10 [(23, leaf)])]), (38, fork 6 [(46, fork 10 [(55, leaf)])])])])])]), (33, fork 0 [(1, fork 4 [(32, fork 12 [(30, fork 5 [(47, fork 9 [(39, fork 10 [(23, leaf)])]), (39, fork 6 [(47, fork 10 [(55, leaf)])])])])])])])]), (30, fork 0 [(3, fork 1 [(28, fork 3 [(33, fork 4 [(14, fork 11 [(58, fork 5 [(47, fork 9 [(39, fork 10 [(23, leaf)])]), (39, fork 6 [(47, fork 10 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2082 : pivots2082.Good 0 544455 := by decide +kernel

def rec2082 : Thirteen.Family 15 0 544455 := certified2082.family

-- (12,3731) K6917529029285253959 · 14 rays · 6 pivot leaves
def pivots3731 : Pivots 14 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed018, seed051, seed021, seed022, seed052, seed068, seed242, seed146, seed281]
  tree := fork 6 [(7, fork 8 [(43, fork 10 [(58, fork 0 [(1, fork 5 [(51, fork 7 [(39, fork 12 [(63, fork 1 [(14, fork 2 [(30, fork 4 [(46, leaf)])]), (30, fork 3 [(14, fork 4 [(17, leaf)])])])])])]), (17, fork 1 [(30, fork 3 [(46, fork 5 [(19, fork 7 [(27, fork 12 [(31, fork 13 [(1, leaf)])])])])])])])])]), (39, fork 5 [(51, fork 8 [(11, fork 12 [(63, fork 0 [(1, fork 9 [(7, fork 10 [(58, fork 1 [(14, fork 2 [(24, fork 4 [(46, leaf)])]), (24, fork 3 [(14, fork 4 [(27, leaf)])])])])]), (24, fork 3 [(14, fork 4 [(27, fork 9 [(30, fork 10 [(26, fork 11 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3731 : pivots3731.Good 0 2646635 := by decide +kernel

def rec3731 : Thirteen.Family 14 0 2646635 := certified3731.family

end QubitSettings.Seven.Census.Deletion.Ten.FourRays
