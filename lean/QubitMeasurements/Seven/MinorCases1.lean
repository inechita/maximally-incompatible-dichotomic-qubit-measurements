import QubitMeasurements.Seven.MinorChamber

/-!
# Signed cross minors, part 1
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

-- Key 228287587879
def test01 : Test 8 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := true
  witness := ![0, 5, 5, 7]
  rest := [8398, 9386, 11362, 16055, 20995, 23465, 28405]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check01 : test01.check (labels 8) (decode High.codes01) = true := by
  decide +kernel

-- Key 249461346579
def test02 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 1, 3, 5]
  rest := [714, 858, 1122, 1326, 1326, 1365, 1734, 1734, 1989, 2002,
    2145, 2601, 2618, 2805, 3094, 3315, 3315, 4046, 4335, 4641,
    4641, 4862, 5005, 6069, 6069, 6358, 6545, 7293, 7514, 7735,
    9537, 9826, 10115, 11271, 11271, 11271, 12155, 14739, 14739, 14739,
    15895, 17017, 18785, 22253, 24531, 24565, 26299, 32079, 34391, 41327,
    54043, 63869, 83521]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check02 : test02.check (labels 7) (decode High.codes02) = true := by
  decide +kernel

-- Key 1395925320139
def test03 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 2, 3, 5]
  rest := [1190, 1365, 1785, 2002, 2210, 2618, 2890, 3003, 3094, 3315,
    3927, 4046, 4335, 4641, 4862, 6069, 6358, 7293, 7514, 7735,
    9537, 9826, 10115, 11271, 14739, 17017, 18785, 22253, 24565, 26299,
    34391, 41327, 54043, 63869, 83521]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check03 : test03.check (labels 7) (decode High.codes03) = true := by
  decide +kernel

-- Key 2259745309255
def test04 : Test 7 where
  rows := ![0, 1, 2, 5]
  cols := ![0, 3, 4, 6]
  negative := true
  witness := ![0, 1, 3, 4]
  rest := [546, 714, 819, 1071, 1078, 1122, 1274, 1326, 1666, 1683,
    1734, 1911, 1989, 2002, 2366, 2499, 2601, 2618, 2618, 2618,
    3094, 3094, 3094, 3094, 3542, 3549, 3927, 3927, 4046, 4046,
    4046, 4186, 4641, 4641, 4641, 4641, 4641, 4862, 5474, 5746,
    6069, 6069, 6069, 6069, 6279, 6358, 6358, 7293, 7514, 7514,
    7514, 8211, 8602, 8619, 9163, 9537, 9537, 9537, 9826, 9826,
    10166, 10829, 11271, 11271, 11271, 11271, 12903, 13294, 14161, 14739,
    14739, 14739, 15249, 17017, 19941, 20111, 22253, 22253, 22253, 26299,
    26299, 26299, 26299, 30107, 34391, 34391, 34391, 35581, 41327, 46529,
    48841, 54043, 54043, 63869, 63869, 63869, 73117, 83521, 83521, 86411,
    112999]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check04 : test04.check (labels 7) (decode High.codes04) = true := by
  decide +kernel

-- Key 140950743622179
def test05 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := false
  witness := ![1, 1, 5, 6]
  rest := [2601, 3315, 4335, 7293, 8619, 9537, 11271, 11271, 11271, 14365,
    14739, 14739, 15249, 18785, 18785, 19941, 24565, 25415, 31603, 33235,
    41327, 41327, 48841, 54043, 55913, 63869, 63869, 73117, 83521, 86411,
    112999]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check05 : test05.check (labels 7) (decode High.codes05) = true := by
  decide +kernel

-- Key 142948327329287
def test06 : Test 7 where
  rows := ![0, 2, 3, 4]
  cols := ![0, 1, 5, 6]
  negative := false
  witness := ![0, 0, 2, 4]
  rest := [550, 572, 1430, 1870, 1870, 2530, 4862, 4862, 6578]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check06 : test06.check (labels 7) (decode High.codes06) = true := by
  decide +kernel

-- Key 146237205627989
def test07 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := false
  witness := ![1, 2, 4, 6]
  rest := [7293]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check07 : test07.check (labels 7) (decode High.codes07) = true := by
  decide +kernel

-- Key 248846114750547
def test08 : Test 8 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 2, 4, 5]
  rest := [1870, 2002, 2090, 2145, 2470, 2618, 2805, 2926, 3003, 3135,
    3458, 3927, 4389, 4862, 5434, 6175, 6422, 8645, 12155, 13585,
    16055, 18278, 45695]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check08 : test08.check (labels 8) (decode High.codes08) = true := by
  decide +kernel

end QubitSettings.Seven.Census.Minor
