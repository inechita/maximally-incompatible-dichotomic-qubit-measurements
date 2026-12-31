import QubitMeasurements.Seven.MinorCases2

/-!
# Signed cross minors, part 3
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

-- Key 4899916419460047363
def test21 : Test 7 where
  rows := ![0, 1, 2, 4]
  cols := ![3, 4, 5, 6]
  negative := false
  witness := ![0, 1, 2, 6]
  rest := [550, 650, 714, 770, 770, 850, 910, 910, 1078, 1190,
    1190, 1274, 1326, 1430, 1430, 1666, 1690, 1690, 1925, 2002,
    2002, 2210, 2210, 2210, 2275, 2366, 2366, 2695, 2890, 3094,
    3094, 3094, 3185, 3315, 3575, 3718, 4046, 4225, 4394, 4510,
    4641, 5005, 5005, 5005, 5330, 5525, 5746, 5746, 5915, 5915,
    5915, 6314, 6970, 7007, 7462, 7514, 7735, 7735, 8281, 8619,
    9295, 9295, 9758, 10829, 10985, 10985, 11726, 13013, 13013, 13858,
    14365, 14365, 14365, 15379, 15379, 15785, 18122, 18655, 18785, 20111,
    20111, 20111, 24167, 26299, 28561, 29315, 34645, 37349, 37349, 41041,
    45305, 48503, 48841, 63427, 76219, 90077, 117793]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem check21 : test21.check (labels 7) (decode High.codes21) = true := by
  decide +kernel

end QubitSettings.Seven.Census.Minor
