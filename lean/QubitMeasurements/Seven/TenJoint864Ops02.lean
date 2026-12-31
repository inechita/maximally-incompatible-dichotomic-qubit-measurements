import QubitMeasurements.Seven.TenJoint864Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector269 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,6,7,8,10,11,12,13,14,15,16]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {6,7,9,11,3,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node254 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node255 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node256 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node261 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node267 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node268 (by decide +kernel)

def selector270 : Fin 17 → Fin 52 := ![20,17,45,51,23,48,49,6,7,8,10,11,12,13,14,15,16]

def test270 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 17 → Fin 52 := ![20,17,45,51,23,48,5,6,7,49,10,11,12,13,14,15,16]

def test271 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 17 → Fin 52 := ![20,17,45,51,23,48,5,49,7,8,10,11,12,13,14,15,16]

def test272 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 17 → Fin 52 := ![20,17,45,51,23,48,5,6,7,8,10,49,12,13,14,15,16]

def test273 : PaidTree.Plan ledger 17 :=
  (.endCut face115)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 17 → Fin 52 := ![20,17,49,51,23,48,5,6,7,8,10,11,12,13,14,15,16]

def test274 : PaidTree.Plan ledger 17 :=
  (.endCut face116)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 17 → Fin 52 := ![20,17,45,51,23,48,5,6,7,8,10,11,12,13,14,15,16]

theorem node275 : Proves ledger selector275 := by
  refine divide (g := {6,9,7,11,2}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 49) node270 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node271 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node272 (by decide +kernel)
  · exact take_child (i := 11) (t := 49) node273 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node274 (by decide +kernel)

def selector276 : Fin 17 → Fin 52 := ![20,17,45,38,23,48,5,6,7,8,10,11,12,13,14,15,16]

def test276 : PaidTree.Plan ledger 17 :=
  (.fork r18 0 3 (.proved selector269 node269) (.proved selector275 node275))

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node277 : Proves ledger selector277 := by
  refine divide (g := {6,9,11,7,1,4,5}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 48) node223 (by decide +kernel)
  · exact take_child (i := 9) (t := 48) node224 (by decide +kernel)
  · exact take_child (i := 11) (t := 48) node229 (by decide +kernel)
  · exact take_child (i := 7) (t := 48) node230 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node241 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node253 (by decide +kernel)
  · exact take_child (i := 5) (t := 48) node276 (by decide +kernel)

def selector278 : Fin 17 → Fin 52 := ![20,17,1,2,23,4,5,6,7,8,10,11,12,13,14,15,16]

def test278 : PaidTree.Plan ledger 17 :=
  (.fork r21 4 2 (.proved selector160 node160) (.fork r20 0 2 (.fork r17 3 1 (.proved selector179 node179) (.fork r16 4 3 (.proved selector190 node190) (.proved selector211 node211))) (.fork r19 1 3 (.proved selector222 node222) (.proved selector277 node277))))

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 17 → Fin 52 := ![22,17,1,2,3,4,5,19,7,8,10,23,12,13,14,15,16]

def test279 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 17 → Fin 52 := ![22,17,1,2,3,4,19,6,7,8,10,23,12,13,14,15,16]

def test280 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 17 → Fin 52 := ![22,17,1,2,3,4,5,6,7,8,10,19,12,13,14,15,16]

def test281 : PaidTree.Plan ledger 17 :=
  (.endCut face7)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 17 → Fin 52 := ![22,17,1,2,3,4,5,6,7,19,10,23,12,13,14,15,16]

def test282 : PaidTree.Plan ledger 17 :=
  (.fork r12 7 0 (.endCut face5) (.endCut face47))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 17 → Fin 52 := ![22,17,1,2,3,4,5,6,7,8,10,23,12,13,14,15,16]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {7,6,11,9}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node279 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node280 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node281 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node282 (by decide +kernel)

def selector284 : Fin 17 → Fin 52 := ![20,17,1,2,22,4,5,6,7,8,10,19,12,13,14,15,16]

def test284 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 17 → Fin 52 := ![20,17,1,2,22,4,19,6,7,8,10,23,12,13,14,15,16]

def test285 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 17 → Fin 52 := ![20,17,1,2,22,4,5,6,7,19,10,23,12,13,14,15,16]

def test286 : PaidTree.Plan ledger 17 :=
  (.fork r9 9 2 (.fork r12 7 4 (.endCut face122) (.endCut face123)) (.endCut face121))

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 17 → Fin 52 := ![20,17,1,2,22,4,5,19,7,8,10,23,12,13,14,15,16]

def test287 : PaidTree.Plan ledger 17 :=
  (.fork r22 7 0 (.fork r10 7 2 (.endCut face50) (.endCut face112)) (.fork r10 0 2 (.endCut face5) (.endCut face112)))

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 17 → Fin 52 := ![20,17,1,2,22,4,5,6,7,8,10,23,12,13,14,15,16]

theorem node288 : Proves ledger selector288 := by
  refine divide (g := {11,6,9,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 19) node284 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node285 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node286 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node287 (by decide +kernel)

def selector289 : Fin 17 → Fin 52 := ![20,17,1,2,3,4,5,6,7,22,10,23,12,13,14,15,16]

def test289 : PaidTree.Plan ledger 17 :=
  (.fork r12 7 9 (.endCut face122) (.endCut face123))

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 17 → Fin 52 := ![20,17,1,2,3,4,5,6,7,8,10,23,12,13,14,15,16]

theorem node290 : Proves ledger selector290 := by
  refine divide (g := {0,4,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node283 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node288 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node289 (by decide +kernel)

def selector291 : Fin 17 → Fin 52 := ![20,17,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node291 : Proves ledger selector291 := by
  refine divide (g := {0,4,11}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node154 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node278 (by decide +kernel)
  · exact take_child (i := 11) (t := 23) node290 (by decide +kernel)

def selector292 : Fin 17 → Fin 52 := ![20,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test292 : PaidTree.Plan ledger 17 :=
  (.fork r0 3 1 (.proved selector133 node133) (.proved selector291 node291))

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 17 → Fin 52 := ![20,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16]

def test293 : PaidTree.Plan ledger 17 :=
  (.endCut face124)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
