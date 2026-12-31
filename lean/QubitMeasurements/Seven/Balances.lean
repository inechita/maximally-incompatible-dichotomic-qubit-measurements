import QubitMeasurements.Seven.Quadratic

/-!
# Integer dependencies for the G2 records in Appendix I

Multiplicities are stored minus one. A proof field verifies the total
mass and the 49 signed products, including the diagonal, before reuse.
-/

namespace QubitSettings.Seven.Census

set_option maxHeartbeats 6000000 in
def balance00 : Trade where
  left := [(1, 0), (2, 0), (29, 0), (30, 0), (32, 0), (60, 0), (63, 2)]
  right := [(0, 1), (31, 1), (35, 0), (61, 1), (62, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance01 : Trade where
  left := [(1, 0), (14, 0), (50, 0), (56, 0), (59, 0), (63, 0)]
  right := [(0, 0), (15, 0), (51, 0), (57, 0), (58, 0), (62, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance02 : Trade where
  left := [(1, 0), (30, 0), (32, 0), (50, 0), (55, 0), (59, 0)]
  right := [(0, 0), (31, 0), (33, 0), (51, 0), (54, 0), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance03 : Trade where
  left := [(1, 0), (30, 0), (34, 0), (48, 0), (51, 0), (63, 0)]
  right := [(0, 0), (31, 0), (35, 0), (49, 0), (50, 0), (62, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance04 : Trade where
  left := [(1, 0), (30, 0), (34, 0), (48, 0), (55, 0), (59, 0)]
  right := [(0, 0), (31, 0), (35, 0), (49, 0), (54, 0), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance05 : Trade where
  left := [(1, 0), (30, 0), (36, 0), (48, 0), (55, 0), (61, 0)]
  right := [(0, 0), (31, 0), (37, 0), (49, 0), (54, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance06 : Trade where
  left := [(1, 1), (2, 0), (30, 0), (32, 0), (48, 0), (55, 0), (59, 0)]
  right := [(0, 1), (3, 0), (31, 0), (33, 0), (49, 0), (54, 0), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance07 : Trade where
  left := [(1, 1), (6, 2), (25, 0), (27, 1), (28, 1), (33, 1), (34, 0), (36, 0), (48, 13), (51, 13), (58, 3), (61, 8), (62, 5)]
  right := [(0, 4), (31, 4), (39, 3), (49, 13), (50, 13), (59, 6), (60, 11)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance08 : Trade where
  left := [(1, 1), (7, 0), (11, 0), (13, 0), (30, 2), (32, 2), (50, 0), (52, 0), (56, 0), (63, 2)]
  right := [(0, 2), (15, 1), (31, 2), (33, 2), (54, 1), (58, 1), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance09 : Trade where
  left := [(1, 2), (2, 0), (6, 0), (27, 0), (30, 0), (35, 0), (38, 0), (48, 2), (55, 2), (63, 0)]
  right := [(0, 2), (3, 1), (31, 1), (39, 1), (49, 2), (54, 2), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance10 : Trade where
  left := [(1, 5), (9, 2), (12, 0), (14, 3), (19, 1), (20, 3), (22, 1), (26, 2), (34, 3), (36, 3), (42, 0), (51, 1), (56, 43), (59, 25), (61, 29), (62, 23)]
  right := [(0, 13), (31, 10), (47, 8), (55, 9), (57, 38), (58, 37), (60, 38)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance11 : Trade where
  left := [(2, 0), (5, 0), (8, 0), (32, 1), (35, 1), (48, 0), (61, 0), (62, 1)]
  right := [(0, 1), (15, 0), (33, 1), (34, 1), (55, 0), (58, 0), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance12 : Trade where
  left := [(3, 0), (5, 0), (8, 0), (48, 0), (62, 0), (63, 0)]
  right := [(0, 0), (1, 0), (15, 0), (55, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance13 : Trade where
  left := [(3, 0), (5, 0), (11, 0), (13, 0), (48, 0), (56, 0), (62, 2)]
  right := [(1, 1), (15, 1), (54, 0), (58, 1), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance14 : Trade where
  left := [(3, 0), (5, 0), (14, 0), (24, 0), (32, 0), (48, 0), (63, 1)]
  right := [(0, 1), (15, 0), (31, 0), (39, 0), (49, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance15 : Trade where
  left := [(3, 0), (5, 0), (14, 0), (48, 0), (56, 0), (63, 0)]
  right := [(0, 0), (7, 0), (15, 0), (49, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance16 : Trade where
  left := [(3, 0), (5, 0), (24, 0), (32, 0), (62, 0), (63, 0)]
  right := [(0, 0), (1, 0), (31, 0), (39, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance17 : Trade where
  left := [(3, 0), (5, 0), (30, 0), (32, 0), (56, 0), (63, 0)]
  right := [(0, 0), (7, 0), (31, 0), (33, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance18 : Trade where
  left := [(3, 0), (5, 0), (48, 0), (51, 0), (57, 0), (62, 0)]
  right := [(1, 0), (7, 0), (49, 0), (50, 0), (59, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance19 : Trade where
  left := [(3, 0), (5, 0), (51, 0), (54, 0), (56, 0), (63, 0)]
  right := [(1, 0), (7, 0), (50, 0), (55, 0), (59, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance20 : Trade where
  left := [(3, 0), (7, 0), (15, 0), (16, 0), (24, 0), (28, 0), (32, 1), (37, 0), (46, 0), (63, 3)]
  right := [(0, 2), (31, 2), (39, 1), (47, 1), (49, 0), (58, 0), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance21 : Trade where
  left := [(5, 0), (7, 0), (24, 0), (26, 0), (32, 0), (34, 0), (48, 2), (51, 2), (61, 1), (62, 2)]
  right := [(0, 1), (31, 1), (39, 1), (49, 2), (50, 2), (58, 1), (60, 2)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance22 : Trade where
  left := [(5, 0), (11, 0), (51, 0), (56, 0), (62, 0), (63, 0)]
  right := [(1, 0), (15, 0), (55, 0), (58, 0), (59, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance23 : Trade where
  left := [(5, 0), (27, 0), (35, 0), (56, 0), (62, 0), (63, 0)]
  right := [(1, 0), (31, 0), (39, 0), (58, 0), (59, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance24 : Trade where
  left := [(7, 0), (9, 0), (16, 0), (32, 0), (35, 0), (46, 0), (50, 0), (63, 1)]
  right := [(0, 0), (1, 0), (31, 0), (34, 0), (47, 1), (51, 0), (54, 0), (56, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance25 : Trade where
  left := [(7, 0), (9, 0), (30, 0), (32, 0), (48, 0), (50, 0), (55, 0), (59, 0), (62, 0)]
  right := [(0, 0), (15, 0), (31, 0), (33, 0), (51, 0), (54, 1), (56, 0), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance26 : Trade where
  left := [(7, 0), (10, 0), (13, 0), (33, 1), (39, 1), (50, 0), (52, 1), (63, 0)]
  right := [(0, 0), (15, 1), (35, 1), (37, 1), (53, 0), (54, 1), (56, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance27 : Trade where
  left := [(7, 0), (11, 0), (51, 0), (56, 0), (61, 0), (62, 0)]
  right := [(3, 0), (15, 0), (55, 0), (57, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance28 : Trade where
  left := [(7, 0), (15, 0), (16, 0), (25, 0), (32, 0), (35, 1), (40, 0), (46, 0), (50, 1), (63, 2)]
  right := [(0, 0), (1, 0), (31, 1), (34, 1), (47, 2), (51, 1), (54, 0), (56, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance29 : Trade where
  left := [(7, 0), (25, 0), (35, 0), (37, 0), (48, 1), (51, 1), (61, 0), (62, 1)]
  right := [(1, 0), (31, 0), (39, 1), (49, 1), (50, 1), (59, 0), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance30 : Trade where
  left := [(7, 0), (25, 0), (35, 1), (40, 0), (46, 0), (48, 0), (50, 1), (63, 1)]
  right := [(1, 0), (31, 0), (34, 1), (47, 1), (51, 1), (54, 0), (56, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance31 : Trade where
  left := [(7, 0), (26, 0), (29, 0), (32, 0), (48, 1), (51, 1), (61, 0), (62, 1)]
  right := [(0, 0), (31, 1), (39, 0), (49, 1), (50, 1), (58, 0), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance32 : Trade where
  left := [(7, 0), (27, 0), (35, 0), (56, 0), (61, 0), (62, 0)]
  right := [(3, 0), (31, 0), (39, 0), (57, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance33 : Trade where
  left := [(11, 0), (23, 0), (39, 0), (48, 0), (61, 0), (62, 0)]
  right := [(3, 0), (31, 0), (47, 0), (53, 0), (54, 0), (56, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance34 : Trade where
  left := [(15, 0), (16, 0), (33, 0), (34, 0), (51, 0), (63, 0)]
  right := [(0, 0), (31, 0), (35, 0), (47, 0), (49, 0), (50, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance35 : Trade where
  left := [(15, 0), (17, 0), (35, 1), (38, 0), (40, 0), (50, 1), (63, 1)]
  right := [(1, 0), (31, 0), (34, 1), (47, 1), (51, 1), (54, 0), (56, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance36 : Trade where
  left := [(15, 0), (19, 0), (33, 0), (34, 0), (48, 0), (63, 0)]
  right := [(3, 0), (31, 0), (32, 0), (47, 0), (49, 0), (50, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance37 : Trade where
  left := [(15, 0), (19, 0), (33, 0), (39, 0), (42, 0), (48, 0), (63, 1)]
  right := [(3, 0), (31, 0), (32, 0), (47, 1), (49, 0), (55, 0), (58, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance38 : Trade where
  left := [(15, 0), (23, 0), (27, 0), (35, 0), (56, 1), (59, 0), (61, 1), (62, 1)]
  right := [(3, 0), (31, 1), (47, 0), (55, 0), (57, 1), (58, 1), (60, 1)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance39 : Trade where
  left := [(33, 0), (46, 0), (50, 0), (56, 0), (59, 0), (63, 0)]
  right := [(32, 0), (47, 0), (51, 0), (57, 0), (58, 0), (62, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance40 : Trade where
  left := [(35, 0), (37, 0), (40, 0), (48, 0), (62, 0), (63, 0)]
  right := [(32, 0), (33, 0), (47, 0), (55, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance41 : Trade where
  left := [(35, 0), (37, 0), (46, 0), (48, 0), (56, 0), (63, 0)]
  right := [(32, 0), (39, 0), (47, 0), (49, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance42 : Trade where
  left := [(35, 0), (37, 0), (51, 0), (54, 0), (56, 0), (63, 0)]
  right := [(33, 0), (39, 0), (50, 0), (55, 0), (59, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance43 : Trade where
  left := [(39, 0), (40, 0), (50, 0), (52, 0), (62, 0), (63, 0)]
  right := [(32, 0), (47, 0), (54, 0), (55, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

set_option maxHeartbeats 6000000 in
def balance44 : Trade where
  left := [(39, 0), (43, 0), (51, 0), (56, 0), (61, 0), (62, 0)]
  right := [(35, 0), (47, 0), (55, 0), (57, 0), (58, 0), (60, 0)]
  balanced := by decide +kernel

end QubitSettings.Seven.Census
