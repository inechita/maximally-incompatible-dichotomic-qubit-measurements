import QubitMeasurements.Seven.CycleBridge

/-!
# Seven supplied cycles at fourteen contacts

Each step consists of an edge certificate and its destination, including
the final edge returning to the explicitly declared starting vertex.
-/

namespace QubitSettings.Seven.Census.Fourteen.Cycles

open QubitSettings.Seven.Census.Cycle

-- Fourteen contacts, ID 22, K223573190453
def walk022 : Walk 9 where
  start := ⟨0, 6, .add⟩
  steps := [
    (⟨false, ![.ray 3, .ray 4, .ray 4],
      [1463, 1771, 2849], 0x3004002001005006⟩, ⟨10, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 3, .ray 4],
      [266, 322, 385, 1309, 1771, 2261, 2737], 0x1002004007003009000005006008⟩, ⟨16, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 0, .ray 3],
      [42, 70, 238, 238, 357, 574, 595, 2023, 3157, 4879], 0x100000a009002008006007005004003⟩, ⟨20, 0, .plain⟩),
    (⟨true, ![.ray 2, .ray 3, .ray 5],
      [470, 1034, 1551, 2093, 2162, 2585], 0x6003002005004001000⟩, ⟨5, 0, .plain⟩),
    (⟨true, ![.ray 3, .ray 3, .ray 4],
      [1001, 1034, 3619], 0x3001000002⟩, ⟨31, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 3, .ray 4],
      [], 0x1000⟩, ⟨0, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 3, .ray 7],
      [105, 322, 483, 665, 3059], 0x3007001004006005000002⟩, ⟨27, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 3, .ray 7],
      [322, 399, 483, 931, 1127, 2527, 3059, 5719, 6923], 0x600000400700b00a00100900d00c005008003002⟩, ⟨0, 6, .add⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid022 :
    walk022.check (Ordinary.primes 9) checked022.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 36, K498333909811
def walk036 : Walk 9 where
  start := ⟨14, 0, .plain⟩
  steps := [
    (⟨false, ![.ray 2, .ray 4, .ray 6],
      [1105, 2057, 2431, 6919, 11951], 0x1000005003004002⟩, ⟨6, 0, .plain⟩),
    (⟨true, ![.ray 1, .ray 4, .ray 6],
      [663, 2431, 2873, 4403, 8177], 0x1000005004003002⟩, ⟨8, 0, .plain⟩),
    (⟨false, ![.ray 6, .ray 6, .diag 0 1 (-1)],
      [915, 2013, 3965, 8723, 38369], 0x5003004002001⟩, ⟨14, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid036 :
    walk036.check (Ordinary.primes 9) checked036.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 128, K1134696001780251
def walk128 : Walk 10 where
  start := ⟨31, 0, .plain⟩
  steps := [
    (⟨false, ![.ray 2, .ray 3, .ray 4],
      [847, 935, 1001, 1015, 2057, 2233, 2233, 2431, 2465, 2639, 3619, 5423, 5423, 5887, 6409, 8789, 9541, 14297, 23171], 0x1801b00b00900500301501400f00e01d00701901a00601300100a01c01200800000d01700401600c002011010⟩, ⟨1, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 2, .ray 4],
      [242, 282, 286, 290, 638, 638, 754, 1034, 1045, 1682, 2162, 2299, 2679, 2717, 2726, 2755, 6061, 6061, 7163, 9823, 15979, 20539, 25897], 0x1502b02502400d02902302201802802102c01402a00c02702001301200b00a00700600501a00400301e01d02600201901c01f01101b00101000901701600800000f00e⟩, ⟨27, 0, .plain⟩),
    (⟨false, ![.ray 2, .ray 2, .ray 5],
      [715, 715, 725, 845, 1573, 1595, 1595, 1859, 1885, 1885, 3055, 3509, 4147, 4147, 4205, 6721, 6815, 9251, 14993], 0xf01300900e00d01101200700800b00c01000300500600a001002004000⟩, ⟨31, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid128 :
    walk128.check (Ordinary.primes 10) checked128.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 132, K1143492094802459
def walk132 : Walk 9 where
  start := ⟨34, 0, .plain⟩
  steps := [
    (⟨false, ![.ray 3, .ray 4, .ray 6],
      [2431, 2737, 5083], 0x1501200b00a00900800700600400100d00c01401100500200f00e013003010000⟩, ⟨0, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 0, .ray 6],
      [76, 92, 102, 102, 114, 114, 138, 138, 153, 171, 207, 418, 506, 627, 759, 874, 1058, 1311, 1462, 1587, 1634, 1978, 2193, 2451, 2967], 0x1300b00301000f00e02602201e00d00c00100001801701602502101501d01101201a01400200a01900900700500802400602000401c02301f01b⟩, ⟨27, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 2, .ray 6],
      [190, 230, 255, 285, 345, 374, 418, 506, 561, 627, 646, 722, 759, 782, 874, 874, 969, 1058, 1083, 1173, 1311, 1311, 1587, 2318, 2806, 3477, 4209], 0xf00e00d02001f01e02902802700c00b00a00900001700100801002300702202100602600501602502401a01501401901801d01c01b004003002013012011⟩, ⟨4, 0, .plain⟩),
    (⟨false, ![.ray 2, .ray 3, .ray 6],
      [665, 805, 1105, 1235, 1309, 1463, 1495, 1771, 2261, 2431, 2527, 2717, 2737, 3059, 3059, 3289, 3703, 4199, 4693, 5083, 5681, 5681, 6877, 8113, 9821, 15067, 18239], 0xf00e00d00c00b00a00002902802302201d01c00901000800101102501f02701902101b00702400501700301e01501801300602600400202001a016014012⟩, ⟨34, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid132 :
    walk132.check (Ordinary.primes 9) checked132.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 140, K4785224995319303
def walk140 : Walk 8 where
  start := ⟨32, 0, .plain⟩
  steps := [
    (⟨true, ![.ray 2, .ray 3, .ray 5],
      [595, 665, 1001, 1309, 1463, 2261, 2431, 3179, 3553, 11407], 0x200400b00a009005008007006003001000⟩, ⟨14, 0, .plain⟩),
    (⟨false, ![.ray 2, .ray 5, .ray 7],
      [2717, 4693, 9139], 0x3002001⟩, ⟨0, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 5, .diag 0 1 (-1)],
      [1443, 4085, 8987], 0x3002001000⟩, ⟨7, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 2, .ray 4],
      [165, 190, 242, 363, 418, 814, 1221], 0x1000003007005002006004⟩, ⟨2, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 0, .ray 7],
      [114, 266, 399, 722, 1558], 0x3002001000005004⟩, ⟨18, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 3, .ray 5],
      [266, 273, 399, 442, 646], 0x6003004001005002⟩, ⟨32, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid140 :
    walk140.check (Ordinary.primes 8) checked140.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 150, K23080948091539015
def walk150 : Walk 9 where
  start := ⟨31, 0, .plain⟩
  steps := [
    (⟨true, ![.ray 3, .ray 4, .ray 8],
      [], 0x2001000⟩, ⟨0, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 4, .ray 6],
      [418, 506, 561, 627, 782, 874, 1058, 1702, 4301, 6647, 7429, 8993, 14467], 0x1100b00d00a00500200100f01301200700000e00c010009003006004008⟩, ⟨14, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 5, .ray 6],
      [494, 598, 663, 741, 897], 0x3005000006007001004002008⟩, ⟨15, 0, .plain⟩),
    (⟨true, ![.ray 2, .ray 3, .ray 8],
      [1127, 7567], 0x3002001⟩, ⟨31, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid150 :
    walk150.check (Ordinary.primes 9) checked150.family.directions = true := by
  decide +kernel

-- Fourteen contacts, ID 177, K360297887270176957
def walk177 : Walk 9 where
  start := ⟨30, 0, .plain⟩
  steps := [
    (⟨true, ![.ray 0, .ray 5, .ray 7],
      [598, 646, 741, 782, 897, 969, 1173, 1235, 1495, 1615, 1955, 2717, 3289, 3553, 4199, 4301, 5083, 5491, 6647, 13889, 16813], 0x1501200f00c01901800b00a00900700800600500400300200100001701601401101301000e00d⟩, ⟨0, 0, .plain⟩),
    (⟨false, ![.ray 2, .ray 6, .ray 7],
      [1955, 3553, 4301, 4693, 5491, 5681, 5681, 6137, 6647, 6877, 7429, 7429, 8993, 9139, 11063, 11951, 14467], 0x900c00600a00300100200001501101301400d00f01001200b00e008005007004⟩, ⟨14, 0, .plain⟩),
    (⟨true, ![.ray 2, .ray 6, .ray 7],
      [1955, 2261, 2737], 0x3001002000005004⟩, ⟨1, 0, .plain⟩),
    (⟨false, ![.ray 1, .ray 1, .ray 6],
      [255, 1173, 1598, 1955, 2397], 0x1005000004003002⟩, ⟨26, 0, .plain⟩),
    (⟨true, ![.ray 0, .ray 1, .ray 5],
      [102, 102, 153, 170, 182, 238, 255, 273, 357, 429, 561, 598, 598, 663, 782, 782, 867, 897, 1173, 2193, 3289, 4301, 5083, 6647, 16813], 0xd01901801501400c00b00a01700501101600401001301200900800700300200100600000f00e⟩, ⟨16, 0, .plain⟩),
    (⟨false, ![.ray 0, .ray 3, .ray 5],
      [238, 273, 357, 494, 598, 598, 646, 782, 782, 897, 1173, 2717, 3289, 3553, 4199, 4301, 5083, 5491, 6647, 13889, 16813], 0xa00700400101300c01901201601800f01101500e00b00800501701000201400d009006003000⟩, ⟨30, 0, .plain⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem valid177 :
    walk177.check (Ordinary.primes 9) checked177.family.directions = true := by
  decide +kernel

def batch : List (ℕ × Proof) :=
  [(22, ⟨⟨223573190453, 1, 606437, _, recipe022, checked022⟩, walk022,
      Ordinary.primes9, valid022⟩),
   (36, ⟨⟨498333909811, 2, 627756, _, recipe036, checked036⟩, walk036,
      Ordinary.primes9, valid036⟩),
   (128, ⟨⟨1134696001780251, 1, 606317, _, recipe128, checked128⟩, walk128,
      Ordinary.primes10, valid128⟩),
   (132, ⟨⟨1143492094802459, 2, 791581, _, recipe132, checked132⟩, walk132,
      Ordinary.primes9, valid132⟩),
   (140, ⟨⟨4785224995319303, 1, 890369, _, recipe140, checked140⟩, walk140,
      Ordinary.primes8, valid140⟩),
   (150, ⟨⟨23080948091539015, 1, 606819, _, recipe150, checked150⟩, walk150,
      Ordinary.primes9, valid150⟩),
   (177, ⟨⟨360297887270176957, 2, 1316377, _, recipe177, checked177⟩, walk177,
      Ordinary.primes9, valid177⟩)]

end QubitSettings.Seven.Census.Fourteen.Cycles
