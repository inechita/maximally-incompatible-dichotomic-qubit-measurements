import QubitMeasurements.Seven.TenJoint731Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector265 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,5,6,47,8,49,10,50,13,14,15,16,17]

theorem node265 : Proves ledger selector265 := by
  refine divide (g := {6,3,1,2,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 25) node260 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node261 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node262 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node263 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node264 (by decide +kernel)

def selector266 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,5,6,47,8,9,10,12,13,14,15,16,17]

def test266 : PaidTree.Plan ledger 18 :=
  (.fork r17 1 10 (.endCut face112) (.fork r16 2 12 (.endCut face69) (.proved selector265 node265)))

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 18 → Fin 52 := ![47,24,1,2,3,4,25,6,7,8,49,10,12,13,14,15,16,17]

def test267 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 18 → Fin 52 := ![47,24,1,25,3,4,5,6,7,8,49,10,12,13,14,15,16,17]

def test268 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 18 → Fin 52 := ![47,25,1,2,3,4,5,6,7,8,49,10,12,13,14,15,16,17]

def test269 : PaidTree.Plan ledger 18 :=
  (.endCut face115)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 18 → Fin 52 := ![47,24,1,2,25,4,5,6,7,8,49,10,12,13,14,15,16,17]

def test270 : PaidTree.Plan ledger 18 :=
  (.endCut face8)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 18 → Fin 52 := ![47,24,25,2,3,4,5,6,7,8,49,10,12,13,14,15,16,17]

def test271 : PaidTree.Plan ledger 18 :=
  (.endCut face119)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 18 → Fin 52 := ![47,24,1,2,3,4,5,6,7,8,49,10,12,13,14,15,16,17]

theorem node272 : Proves ledger selector272 := by
  refine divide (g := {6,3,1,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 25) node267 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node268 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node269 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node270 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node271 (by decide +kernel)

def selector273 : Fin 18 → Fin 52 := ![47,24,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

def test273 : PaidTree.Plan ledger 18 :=
  (.fork r17 1 10 (.endCut face115) (.proved selector272 node272))

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 18 → Fin 52 := ![18,24,1,2,47,4,5,6,7,8,9,10,12,13,14,15,16,17]

def test274 : PaidTree.Plan ledger 18 :=
  (.endCut face8)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,5,6,7,8,47,10,12,13,14,15,16,17]

def test275 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 18 → Fin 52 := ![18,24,47,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

def test276 : PaidTree.Plan ledger 18 :=
  (.fork r8 1 12 (.endCut face119) (.endCut face119))

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

theorem node277 : Proves ledger selector277 := by
  refine divide (g := {6,3,8,0,4,10,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node258 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node259 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node266 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node273 (by decide +kernel)
  · exact take_child (i := 4) (t := 47) node274 (by decide +kernel)
  · exact take_child (i := 10) (t := 47) node275 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node276 (by decide +kernel)

def selector278 : Fin 18 → Fin 52 := ![18,0,1,2,3,4,5,6,24,8,46,10,12,13,14,15,16,17]

def test278 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 18 → Fin 52 := ![18,46,1,2,3,4,5,6,25,8,9,10,12,13,14,15,16,17]

def test279 : PaidTree.Plan ledger 18 :=
  (.endCut face6)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 18 → Fin 52 := ![18,46,1,2,3,4,25,6,24,8,9,10,12,13,14,15,16,17]

def test280 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 18 → Fin 52 := ![18,46,1,25,3,4,5,6,24,8,9,10,12,13,14,15,16,17]

def test281 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 18 → Fin 52 := ![18,46,1,2,25,4,5,6,24,8,9,10,12,13,14,15,16,17]

def test282 : PaidTree.Plan ledger 18 :=
  (.fork r18 6 1 (.endCut face5) (.endCut face8))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 18 → Fin 52 := ![18,46,25,2,3,4,5,6,24,8,9,10,12,13,14,15,16,17]

def test283 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 18 → Fin 52 := ![18,46,1,2,3,4,5,6,24,8,9,10,12,13,14,15,16,17]

theorem node284 : Proves ledger selector284 := by
  refine divide (g := {8,6,3,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 25) node279 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node280 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node281 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node282 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node283 (by decide +kernel)

def selector285 : Fin 18 → Fin 52 := ![18,0,1,2,46,4,5,6,24,8,22,10,12,13,14,15,16,17]

def test285 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 18 → Fin 52 := ![18,22,1,2,46,4,5,6,24,8,9,10,12,13,14,15,16,17]

def test286 : PaidTree.Plan ledger 18 :=
  (.fork r18 6 4 (.endCut face98) (.endCut face8))

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 18 → Fin 52 := ![18,0,1,2,46,4,22,6,24,8,9,10,12,13,14,15,16,17]

def test287 : PaidTree.Plan ledger 18 :=
  (.endCut face98)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 18 → Fin 52 := ![18,0,1,2,46,4,5,6,24,8,9,10,12,13,14,15,16,17]

theorem node288 : Proves ledger selector288 := by
  refine divide (g := {10,1,6}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node285 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node286 (by decide +kernel)
  · exact take_child (i := 6) (t := 22) node287 (by decide +kernel)

def selector289 : Fin 18 → Fin 52 := ![18,0,1,2,3,4,5,6,24,8,9,10,12,13,14,15,16,17]

theorem node289 : Proves ledger selector289 := by
  refine divide (g := {10,1,4}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 46) node278 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node284 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node288 (by decide +kernel)

def selector290 : Fin 18 → Fin 52 := ![18,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

theorem node290 : Proves ledger selector290 := by
  refine divide (g := {10,1,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 24) node257 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node277 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node289 (by decide +kernel)

def selector291 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

def test291 : PaidTree.Plan ledger 18 :=
  (.fork r19 11 0 (.proved selector256 node256) (.proved selector290 node290))

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
