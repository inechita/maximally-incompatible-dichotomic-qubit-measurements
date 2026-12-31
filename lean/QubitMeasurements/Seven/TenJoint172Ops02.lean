import QubitMeasurements.Seven.TenJoint172Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector269 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {9,5,3,8,0,2}) (t := 64) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 64) node256 (by decide +kernel)
  · exact take_child (i := 5) (t := 64) node257 (by decide +kernel)
  · exact take_child (i := 3) (t := 64) node258 (by decide +kernel)
  · exact take_child (i := 8) (t := 64) node259 (by decide +kernel)
  · exact take_child (i := 0) (t := 64) node260 (by decide +kernel)
  · exact take_child (i := 2) (t := 64) node268 (by decide +kernel)

def selector270 : Fin 22 → Fin 72 := ![68,34,66,2,3,4,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

def test270 : PaidTree.Plan ledger 22 :=
  (.endCut face80)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 22 → Fin 72 := ![68,34,1,2,3,4,5,6,7,66,22,11,12,13,14,15,16,17,18,19,20,21]

def test271 : PaidTree.Plan ledger 22 :=
  (.endCut face78)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 22 → Fin 72 := ![68,34,1,66,3,4,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

def test272 : PaidTree.Plan ledger 22 :=
  (.endCut face164)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 22 → Fin 72 := ![68,34,1,2,3,4,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

theorem node273 : Proves ledger selector273 := by
  refine divide (g := {2,9,3}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 66) node270 (by decide +kernel)
  · exact take_child (i := 9) (t := 66) node271 (by decide +kernel)
  · exact take_child (i := 3) (t := 66) node272 (by decide +kernel)

def selector274 : Fin 22 → Fin 72 := ![23,34,1,68,3,4,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

def test274 : PaidTree.Plan ledger 22 :=
  (.endCut face162)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 22 → Fin 72 := ![23,34,1,2,3,68,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

def test275 : PaidTree.Plan ledger 22 :=
  (.endCut face87)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,68,8,22,11,12,13,14,15,16,17,18,19,20,21]

def test276 : PaidTree.Plan ledger 22 :=
  (.endCut face66)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,71,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test277 : PaidTree.Plan ledger 22 :=
  (.endCut face76)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 22 → Fin 72 := ![71,34,1,2,3,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test278 : PaidTree.Plan ledger 22 :=
  (.endCut face78)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 22 → Fin 72 := ![23,34,1,2,71,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test279 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 22 → Fin 72 := ![23,71,1,69,3,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test280 : PaidTree.Plan ledger 22 :=
  (.endCut face168)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 22 → Fin 72 := ![23,71,1,2,3,69,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test281 : PaidTree.Plan ledger 22 :=
  (.endCut face89)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 22 → Fin 72 := ![69,71,1,2,3,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test282 : PaidTree.Plan ledger 22 :=
  (.endCut face78)

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 22 → Fin 72 := ![23,71,1,2,69,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

def test283 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 22 → Fin 72 := ![23,71,1,2,3,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

theorem node284 : Proves ledger selector284 := by
  refine divide (g := {3,5,0,4}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 69) node280 (by decide +kernel)
  · exact take_child (i := 5) (t := 69) node281 (by decide +kernel)
  · exact take_child (i := 0) (t := 69) node282 (by decide +kernel)
  · exact take_child (i := 4) (t := 69) node283 (by decide +kernel)

def selector285 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,7,68,22,11,12,13,14,15,16,17,18,19,20,21]

theorem node285 : Proves ledger selector285 := by
  refine divide (g := {8,0,4,1}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 71) node277 (by decide +kernel)
  · exact take_child (i := 0) (t := 71) node278 (by decide +kernel)
  · exact take_child (i := 4) (t := 71) node279 (by decide +kernel)
  · exact take_child (i := 1) (t := 71) node284 (by decide +kernel)

def selector286 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,7,8,22,11,12,13,14,15,16,17,18,19,20,21]

theorem node286 : Proves ledger selector286 := by
  refine divide (g := {0,3,5,8,9}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 68) node273 (by decide +kernel)
  · exact take_child (i := 3) (t := 68) node274 (by decide +kernel)
  · exact take_child (i := 5) (t := 68) node275 (by decide +kernel)
  · exact take_child (i := 8) (t := 68) node276 (by decide +kernel)
  · exact take_child (i := 9) (t := 68) node285 (by decide +kernel)

def selector287 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test287 : PaidTree.Plan ledger 22 :=
  (.fork r3 11 0 (.fork r17 9 2 (.proved selector242 node242) (.proved selector255 node255)) (.fork r11 1 10 (.proved selector269 node269) (.proved selector286 node286)))

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
