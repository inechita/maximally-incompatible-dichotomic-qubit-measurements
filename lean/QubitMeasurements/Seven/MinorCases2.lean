import QubitMeasurements.Seven.MinorCases1

/-!
# Signed cross minors, part 2
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

-- Key 4786178422254883
def test10 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 1, 2, 4]
  rest := [390, 1683, 2805, 20757]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check10 : test10.check (labels 7) (decode High.codes10) = true := by
  decide +kernel

-- Key 38562071810257323
def test11 : Test 8 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := true
  witness := ![0, 3, 4, 6]
  rest := [2926, 4046, 4114, 4522, 4522, 4598, 5054, 5474, 6118, 6358,
    7106, 7106, 7942, 8602, 9614]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check11 : test11.check (labels 8) (decode High.codes11) = true := by
  decide +kernel

-- Key 216456499332972763
def test12 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 1, 2, 3]
  rest := [390, 510, 546, 714, 765, 858, 910, 1122, 1190, 1287,
    1683, 1785, 2002, 2618, 3003, 3927, 9435, 15873, 20757]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check12 : test12.check (labels 7) (decode High.codes12) = true := by
  decide +kernel

-- Key 2306050834629202193
def test15 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![2, 4, 5, 6]
  negative := true
  witness := ![0, 2, 3, 5]
  rest := [1365, 1430, 2002, 2145, 2210, 3003, 3315, 4641, 7735]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check15 : test15.check (labels 7) (decode High.codes15) = true := by
  decide +kernel

-- Key 2314850225229006083
def test16 : Test 7 where
  rows := ![2, 3, 4, 5]
  cols := ![0, 1, 2, 6]
  negative := false
  witness := ![0, 0, 2, 3]
  rest := [210, 210, 315, 364, 462, 546, 546, 693, 770, 819,
    1155, 2002, 2170, 2541, 3003, 3255, 5642, 7161, 8463]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check16 : test16.check (labels 7) (decode High.codes16) = true := by
  decide +kernel

-- Key 2315283562078735879
def test17 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := true
  witness := ![1, 2, 5, 6]
  rest := [18785, 25415]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check17 : test17.check (labels 7) (decode High.codes17) = true := by
  decide +kernel

-- Key 2342471186107990279
def test18 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![1, 1, 2, 6]
  rest := [2805, 7293, 9435]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check18 : test18.check (labels 7) (decode High.codes18) = true := by
  decide +kernel

-- Key 2882338946057908759
def test19 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := false
  witness := ![1, 3, 6, 6]
  rest := [8211]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check19 : test19.check (labels 7) (decode High.codes19) = true := by
  decide +kernel

-- Key 4648841571209576707
def test20 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![1, 4, 5, 6]
  negative := false
  witness := ![0, 1, 2, 5]
  rest := [510, 546, 714, 1430, 2002, 2210, 3094, 3315, 4335, 7395,
    14365, 18785, 32045]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check20 : test20.check (labels 7) (decode High.codes20) = true := by
  decide +kernel

end QubitSettings.Seven.Census.Minor
