import QubitMeasurements.Seven.TenJoint2745Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector392 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,35,7,34,10,11,12,13,14]

theorem node392 : Proves ledger selector392 := by
  refine divide (g := {8,9,0,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 17) node387 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node388 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node389 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node390 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node391 (by decide +kernel)

def selector393 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,6,7,34,10,11,12,13,14]

theorem node393 : Proves ledger selector393 := by
  refine divide (g := {3,2,7}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 35) node382 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node386 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node392 (by decide +kernel)

def selector394 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,6,7,9,10,11,12,13,14]

theorem node394 : Proves ledger selector394 := by
  refine divide (g := {7,3,9}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 34) node329 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node366 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node393 (by decide +kernel)

def selector395 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,5,6,7,9,10,11,12,13,14]

def test395 : PaidTree.Plan ledger 15 :=
  (.fork r16 6 5 (.proved selector318 node318) (.proved selector394 node394))

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,35,15,7,8,10,11,12,13,14]

def test396 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 15 → Fin 81 := ![0,1,2,38,3,35,5,15,7,8,10,11,12,13,14]

def test397 : PaidTree.Plan ledger 15 :=
  (.endCut face31)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 15 → Fin 81 := ![0,1,35,38,3,4,5,15,7,8,10,11,12,13,14]

def test398 : PaidTree.Plan ledger 15 :=
  (.endCut face152)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,5,15,7,8,10,11,12,13,14]

theorem node399 : Proves ledger selector399 := by
  refine divide (g := {6,5,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 35) node396 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node397 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node398 (by decide +kernel)

def selector400 : Fin 15 → Fin 81 := ![0,1,2,15,3,4,35,6,7,8,10,11,12,13,14]

def test400 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 15 → Fin 81 := ![0,1,2,15,3,35,5,6,7,8,10,11,12,13,14]

def test401 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 15 → Fin 81 := ![0,1,35,15,3,4,33,6,7,8,10,11,12,13,14]

def test402 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 15 → Fin 81 := ![0,1,35,15,3,33,5,6,7,8,10,11,12,13,14]

def test403 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 15 → Fin 81 := ![0,1,35,15,3,4,5,6,33,8,10,11,12,13,14]

def test404 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 15 → Fin 81 := ![0,1,35,15,3,4,5,6,7,8,10,11,12,13,14]

theorem node405 : Proves ledger selector405 := by
  refine divide (g := {6,5,8}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 33) node402 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node403 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node404 (by decide +kernel)

def selector406 : Fin 15 → Fin 81 := ![0,1,2,15,3,4,5,6,7,8,10,11,12,13,14]

theorem node406 : Proves ledger selector406 := by
  refine divide (g := {6,5,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 35) node400 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node401 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node405 (by decide +kernel)

def selector407 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,5,6,7,8,10,11,12,13,14]

def test407 : PaidTree.Plan ledger 15 :=
  (.fork r39 7 3 (.proved selector399 node399) (.proved selector406 node406))

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
