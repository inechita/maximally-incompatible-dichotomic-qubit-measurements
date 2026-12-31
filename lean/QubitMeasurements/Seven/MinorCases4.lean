import QubitMeasurements.Seven.MinorCases3

/-!
# Signed cross minors, part 4
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

-- Key 9999680082752307783
def test23 : Test 8 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := false
  witness := ![1, 3, 5, 5]
  rest := [4641, 4641, 5187, 5187, 5577, 6069, 6279, 6783, 6783, 7293,
    7581, 8151, 8211, 8619, 9177, 9633, 9867, 11271, 12597, 12597,
    12597, 14079, 14079, 15249, 16473, 17043, 18411, 18411, 20577, 22287,
    22477, 24909, 29393, 29393, 32851, 32851, 35321, 38437, 39767, 42959,
    42959, 46189, 48013, 51623, 52003, 54587, 58121, 61009, 62491, 71383,
    79781, 79781, 79781, 89167, 89167, 96577, 104329, 107939, 116603, 116603,
    130321, 141151, 157757]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check23 : test23.check (labels 8) (decode High.codes23) = true := by
  decide +kernel

-- Key 11538445592212669699
def test24 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 2, 3, 5]
  rest := [1155, 1190, 1365, 1430, 1785, 1870, 2145, 2210, 2805, 2890,
    3094, 3315, 3927, 4046, 4335, 4641, 4862, 5005, 6069, 6358,
    6545, 7293, 7514, 7735, 9537, 9826, 10115, 11271, 12155, 14739,
    15895, 17017, 18785, 22253, 24565, 26299, 34391, 41327, 54043, 63869,
    83521]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check24 : test24.check (labels 7) (decode High.codes24) = true := by
  decide +kernel

-- Key 14627697101216171089
def test25 : Test 7 where
  rows := ![0, 1, 2, 3]
  cols := ![0, 4, 5, 6]
  negative := true
  witness := ![1, 2, 3, 6]
  rest := [3315, 3927, 18785, 25415]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check25 : test25.check (labels 7) (decode High.codes25) = true := by
  decide +kernel

end QubitSettings.Seven.Census.Minor
