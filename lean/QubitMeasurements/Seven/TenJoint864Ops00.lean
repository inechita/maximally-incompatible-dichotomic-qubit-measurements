import QubitMeasurements.Seven.TenJoint864Cut00
import QubitMeasurements.Seven.TenJoint864Cut01
import QubitMeasurements.Seven.TenJoint864Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 17 → Fin 52 := ![0,1,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test0 : PaidTree.Plan ledger 17 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 17 → Fin 52 := ![0,1,17,3,4,5,6,7,18,9,10,11,12,13,14,15,16]

def test1 : PaidTree.Plan ledger 17 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 17 → Fin 52 := ![0,1,17,3,4,5,6,7,8,9,10,18,12,13,14,15,16]

def test2 : PaidTree.Plan ledger 17 :=
  (.endCut face2)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 17 → Fin 52 := ![0,1,17,3,4,5,18,7,8,9,10,11,12,13,14,15,16]

def test3 : PaidTree.Plan ledger 17 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 17 → Fin 52 := ![0,1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {2,8,11,6}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 18) node0 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node1 (by decide +kernel)
  · exact take_child (i := 11) (t := 18) node2 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node3 (by decide +kernel)

def selector5 : Fin 17 → Fin 52 := ![19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test5 : PaidTree.Plan ledger 17 :=
  (.endCut face4)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 17 → Fin 52 := ![17,1,2,3,4,5,19,7,8,9,10,11,12,13,14,15,16]

def test6 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 17 → Fin 52 := ![17,1,2,3,4,19,6,7,8,9,10,11,12,13,14,15,16]

def test7 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 17 → Fin 52 := ![17,1,2,3,4,5,6,7,8,9,10,19,12,13,14,15,16]

def test8 : PaidTree.Plan ledger 17 :=
  (.endCut face7)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 17 → Fin 52 := ![17,1,2,3,4,5,6,7,19,9,10,11,12,13,14,15,16]

def test9 : PaidTree.Plan ledger 17 :=
  (.endCut face47)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 17 → Fin 52 := ![17,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {0,6,5,11,8}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node5 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node6 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node7 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node8 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node9 (by decide +kernel)

def selector11 : Fin 17 → Fin 52 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test11 : PaidTree.Plan ledger 17 :=
  (.fork r0 2 0 (.proved selector4 node4) (.proved selector10 node10))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 17 → Fin 52 := ![17,0,22,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test12 : PaidTree.Plan ledger 17 :=
  (.endCut face9)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 17 → Fin 52 := ![17,22,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test13 : PaidTree.Plan ledger 17 :=
  (.fork r2 1 10 (.fork r1 0 10 (.endCut face4) (.endCut face62)) (.endCut face62))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 17 → Fin 52 := ![17,0,23,3,4,5,6,7,22,9,10,11,12,13,14,15,16]

def test14 : PaidTree.Plan ledger 17 :=
  (.endCut face9)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 17 → Fin 52 := ![17,23,2,3,4,5,6,7,22,9,10,11,12,13,14,15,16]

def test15 : PaidTree.Plan ledger 17 :=
  (.fork r3 8 6 (.endCut face47) (.endCut face5))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 17 → Fin 52 := ![17,0,2,3,4,5,6,7,22,9,10,23,12,13,14,15,16]

def test16 : PaidTree.Plan ledger 17 :=
  (.endCut face12)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 17 → Fin 52 := ![17,0,2,3,4,5,6,7,22,9,10,11,12,13,14,15,16]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {2,1,11}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node14 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node15 (by decide +kernel)
  · exact take_child (i := 11) (t := 23) node16 (by decide +kernel)

def selector18 : Fin 17 → Fin 52 := ![17,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node18 : Proves ledger selector18 := by
  refine divide (g := {2,1,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node12 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node13 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node17 (by decide +kernel)

def selector19 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,6,7,25,9,10,11,12,13,14,15,16]

def test19 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 17 → Fin 52 := ![20,0,29,17,4,5,6,7,8,9,10,25,12,13,14,15,16]

def test20 : PaidTree.Plan ledger 17 :=
  (.endCut face39)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,6,7,29,9,10,25,12,13,14,15,16]

def test21 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 17 → Fin 52 := ![20,0,23,17,4,29,6,7,8,9,10,25,12,13,14,15,16]

def test22 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,29,7,8,9,10,25,12,13,14,15,16]

def test23 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 17 → Fin 52 := ![20,0,23,17,29,5,6,7,8,9,10,25,12,13,14,15,16]

def test24 : PaidTree.Plan ledger 17 :=
  (.endCut face17)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 17 → Fin 52 := ![29,0,23,17,4,5,6,7,8,9,10,25,12,13,14,15,16]

def test25 : PaidTree.Plan ledger 17 :=
  (.endCut face9)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,6,7,8,9,10,25,12,13,14,15,16]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {2,8,5,6,4,0}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 29) node20 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node21 (by decide +kernel)
  · exact take_child (i := 5) (t := 29) node22 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node23 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node24 (by decide +kernel)
  · exact take_child (i := 0) (t := 29) node25 (by decide +kernel)

def selector27 : Fin 17 → Fin 52 := ![20,0,23,17,4,25,6,7,8,9,10,11,12,13,14,15,16]

def test27 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 17 → Fin 52 := ![20,0,29,25,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test28 : PaidTree.Plan ledger 17 :=
  (.endCut face55)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 17 → Fin 52 := ![20,0,23,25,4,5,6,7,29,9,10,11,12,13,14,15,16]

def test29 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 17 → Fin 52 := ![20,0,23,25,4,29,6,7,8,9,10,11,12,13,14,15,16]

def test30 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 17 → Fin 52 := ![20,0,23,25,4,5,29,7,8,9,10,11,12,13,14,15,16]

def test31 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 17 → Fin 52 := ![20,0,23,25,29,5,6,7,8,9,10,11,12,13,14,15,16]

def test32 : PaidTree.Plan ledger 17 :=
  (.endCut face17)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 17 → Fin 52 := ![29,0,23,25,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test33 : PaidTree.Plan ledger 17 :=
  (.endCut face9)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 17 → Fin 52 := ![20,0,23,25,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {2,8,5,6,4,0}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 29) node28 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node29 (by decide +kernel)
  · exact take_child (i := 5) (t := 29) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node31 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node32 (by decide +kernel)
  · exact take_child (i := 0) (t := 29) node33 (by decide +kernel)

def selector35 : Fin 17 → Fin 52 := ![20,0,23,17,25,5,6,7,8,9,10,11,12,13,14,15,16]

def test35 : PaidTree.Plan ledger 17 :=
  (.endCut face17)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,25,7,8,9,10,11,12,13,14,15,16]

def test36 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 17 → Fin 52 := ![20,0,23,17,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node37 : Proves ledger selector37 := by
  refine divide (g := {8,11,5,3,4,6}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 25) node19 (by decide +kernel)
  · exact take_child (i := 11) (t := 25) node26 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node27 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node34 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node35 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node36 (by decide +kernel)

def selector38 : Fin 17 → Fin 52 := ![30,28,2,17,4,33,6,7,8,9,26,11,12,13,14,15,16]

def test38 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 17 → Fin 52 := ![30,28,2,17,4,5,6,7,8,9,26,33,12,13,14,15,16]

def test39 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 17 → Fin 52 := ![30,28,2,17,4,5,6,7,33,9,26,11,12,13,14,15,16]

def test40 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 17 → Fin 52 := ![30,28,2,33,4,5,6,7,8,9,26,11,12,13,14,15,16]

def test41 : PaidTree.Plan ledger 17 :=
  (.endCut face22)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 17 → Fin 52 := ![33,28,2,17,4,5,6,7,8,9,26,11,12,13,14,15,16]

def test42 : PaidTree.Plan ledger 17 :=
  (.endCut face62)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 17 → Fin 52 := ![30,28,2,17,33,5,6,7,8,9,26,11,12,13,14,15,16]

def test43 : PaidTree.Plan ledger 17 :=
  (.endCut face34)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 17 → Fin 52 := ![30,28,2,17,4,5,33,7,8,9,26,11,12,13,14,15,16]

def test44 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 17 → Fin 52 := ![30,28,2,17,4,5,6,7,8,9,26,11,12,13,14,15,16]

theorem node45 : Proves ledger selector45 := by
  refine divide (g := {5,11,8,3,0,4,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 33) node38 (by decide +kernel)
  · exact take_child (i := 11) (t := 33) node39 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node40 (by decide +kernel)
  · exact take_child (i := 3) (t := 33) node41 (by decide +kernel)
  · exact take_child (i := 0) (t := 33) node42 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node43 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node44 (by decide +kernel)

def selector46 : Fin 17 → Fin 52 := ![20,23,2,17,4,29,6,7,8,9,28,11,12,13,14,15,16]

def test46 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,6,7,29,9,28,11,12,13,14,15,16]

def test47 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 17 → Fin 52 := ![20,25,2,17,4,5,6,7,8,9,28,29,12,13,14,15,16]

def test48 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 17 → Fin 52 := ![20,23,2,17,4,25,6,7,8,9,28,29,12,13,14,15,16]

def test49 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,6,7,25,9,28,29,12,13,14,15,16]

def test50 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,25,7,8,9,28,29,12,13,14,15,16]

def test51 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 17 → Fin 52 := ![20,23,2,17,25,5,6,7,8,9,28,29,12,13,14,15,16]

def test52 : PaidTree.Plan ledger 17 :=
  (.endCut face34)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,6,7,8,9,28,29,12,13,14,15,16]

theorem node53 : Proves ledger selector53 := by
  refine divide (g := {1,5,8,6,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 25) node48 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node49 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node50 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node51 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node52 (by decide +kernel)

def selector54 : Fin 17 → Fin 52 := ![31,23,2,29,4,32,6,7,8,9,28,11,12,13,14,15,16]

def test54 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 17 → Fin 52 := ![31,32,2,29,4,5,6,7,8,9,28,11,12,13,14,15,16]

def test55 : PaidTree.Plan ledger 17 :=
  (.endCut face22)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 17 → Fin 52 := ![31,23,2,29,4,5,6,7,32,9,28,11,12,13,14,15,16]

def test56 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 17 → Fin 52 := ![32,23,2,29,4,5,6,7,8,9,28,11,12,13,14,15,16]

def test57 : PaidTree.Plan ledger 17 :=
  (.endCut face62)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 17 → Fin 52 := ![31,23,2,29,32,5,6,7,8,9,28,11,12,13,14,15,16]

def test58 : PaidTree.Plan ledger 17 :=
  (.endCut face34)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 17 → Fin 52 := ![31,23,2,29,4,5,32,7,8,9,28,11,12,13,14,15,16]

def test59 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 17 → Fin 52 := ![31,23,2,29,4,5,6,7,8,9,28,11,12,13,14,15,16]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {5,1,8,0,4,6}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node54 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node55 (by decide +kernel)
  · exact take_child (i := 8) (t := 32) node56 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node57 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node58 (by decide +kernel)
  · exact take_child (i := 6) (t := 32) node59 (by decide +kernel)

def selector61 : Fin 17 → Fin 52 := ![20,23,2,29,4,5,6,7,8,9,28,11,12,13,14,15,16]

def test61 : PaidTree.Plan ledger 17 :=
  (.fork r5 1 0 (.endCut face22) (.proved selector60 node60))

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,29,7,8,9,28,11,12,13,14,15,16]

def test62 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 17 → Fin 52 := ![29,23,2,17,4,5,6,7,8,9,28,11,12,13,14,15,16]

def test63 : PaidTree.Plan ledger 17 :=
  (.endCut face62)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 17 → Fin 52 := ![20,23,2,17,29,5,6,7,8,9,28,11,12,13,14,15,16]

def test64 : PaidTree.Plan ledger 17 :=
  (.endCut face34)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,6,7,8,9,28,11,12,13,14,15,16]

theorem node65 : Proves ledger selector65 := by
  refine divide (g := {5,8,11,3,6,0,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 29) node46 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node47 (by decide +kernel)
  · exact take_child (i := 11) (t := 29) node53 (by decide +kernel)
  · exact take_child (i := 3) (t := 29) node61 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node62 (by decide +kernel)
  · exact take_child (i := 0) (t := 29) node63 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node64 (by decide +kernel)

def selector66 : Fin 17 → Fin 52 := ![20,23,2,17,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test66 : PaidTree.Plan ledger 17 :=
  (.fork r6 1 10 (.fork r1 3 10 (.endCut face110) (.fork r4 3 0 (.endCut face22) (.proved selector45 node45))) (.proved selector65 node65))

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 17 → Fin 52 := ![20,0,22,17,4,5,6,7,8,9,10,25,12,13,14,15,16]

def test67 : PaidTree.Plan ledger 17 :=
  (.endCut face39)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 17 → Fin 52 := ![20,0,22,17,4,5,6,7,25,9,10,23,12,13,14,15,16]

def test68 : PaidTree.Plan ledger 17 :=
  (.endCut face59)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 17 → Fin 52 := ![20,0,22,17,4,25,6,7,8,9,10,23,12,13,14,15,16]

def test69 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 17 → Fin 52 := ![20,0,22,17,4,5,25,7,8,9,10,23,12,13,14,15,16]

def test70 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 17 → Fin 52 := ![20,0,22,17,25,5,6,7,8,9,10,23,12,13,14,15,16]

def test71 : PaidTree.Plan ledger 17 :=
  (.endCut face17)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 17 → Fin 52 := ![20,0,22,17,4,5,6,7,8,9,10,23,12,13,14,15,16]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {11,8,5,6,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node67 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node68 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node69 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node70 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node71 (by decide +kernel)

def selector73 : Fin 17 → Fin 52 := ![20,22,2,17,4,5,6,7,8,9,28,25,12,13,14,15,16]

def test73 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 17 → Fin 52 := ![20,22,2,17,4,25,6,7,8,9,28,23,12,13,14,15,16]

def test74 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 17 → Fin 52 := ![20,22,2,17,4,5,6,7,25,9,28,23,12,13,14,15,16]

def test75 : PaidTree.Plan ledger 17 :=
  (.endCut face121)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 17 → Fin 52 := ![20,22,2,17,4,5,25,7,8,9,28,23,12,13,14,15,16]

def test76 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 17 → Fin 52 := ![20,22,2,17,25,5,6,7,8,9,28,23,12,13,14,15,16]

def test77 : PaidTree.Plan ledger 17 :=
  (.endCut face34)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 17 → Fin 52 := ![20,22,2,17,4,5,6,7,8,9,28,23,12,13,14,15,16]

theorem node78 : Proves ledger selector78 := by
  refine divide (g := {11,5,8,6,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node73 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node74 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node75 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node76 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node77 (by decide +kernel)

def selector79 : Fin 17 → Fin 52 := ![20,22,2,17,4,5,6,7,8,9,10,23,12,13,14,15,16]

def test79 : PaidTree.Plan ledger 17 :=
  (.fork r6 11 10 (.endCut face71) (.proved selector78 node78))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 17 → Fin 52 := ![20,0,24,17,4,5,6,7,22,9,10,23,12,13,14,15,16]

def test80 : PaidTree.Plan ledger 17 :=
  (.endCut face59)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 17 → Fin 52 := ![20,24,2,17,4,5,6,7,22,9,10,23,12,13,14,15,16]

def test81 : PaidTree.Plan ledger 17 :=
  (.endCut face121)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 17 → Fin 52 := ![20,0,2,17,4,24,6,7,22,9,10,23,12,13,14,15,16]

def test82 : PaidTree.Plan ledger 17 :=
  (.endCut face37)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 17 → Fin 52 := ![20,0,2,17,4,5,6,7,22,9,10,23,12,13,14,15,16]

theorem node83 : Proves ledger selector83 := by
  refine divide (g := {2,1,5}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node80 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node81 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node82 (by decide +kernel)

def selector84 : Fin 17 → Fin 52 := ![20,0,2,17,4,5,6,7,8,9,10,23,12,13,14,15,16]

theorem node84 : Proves ledger selector84 := by
  refine divide (g := {2,1,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node72 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node79 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node83 (by decide +kernel)

def selector85 : Fin 17 → Fin 52 := ![20,0,2,17,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {2,1,11}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node66 (by decide +kernel)
  · exact take_child (i := 11) (t := 23) node84 (by decide +kernel)

def selector86 : Fin 17 → Fin 52 := ![20,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test86 : PaidTree.Plan ledger 17 :=
  (.fork r7 0 3 (.proved selector18 node18) (.proved selector85 node85))

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 17 → Fin 52 := ![20,0,1,19,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test87 : PaidTree.Plan ledger 17 :=
  (.endCut face55)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 17 → Fin 52 := ![20,0,1,17,4,5,6,7,19,9,10,11,12,13,14,15,16]

def test88 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 17 → Fin 52 := ![20,0,1,17,4,5,6,7,8,9,10,19,12,13,14,15,16]

def test89 : PaidTree.Plan ledger 17 :=
  (.endCut face39)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 17 → Fin 52 := ![20,0,1,17,4,19,6,7,8,9,10,11,12,13,14,15,16]

def test90 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 17 → Fin 52 := ![20,0,1,17,4,5,19,7,8,9,10,11,12,13,14,15,16]

def test91 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 17 → Fin 52 := ![20,0,1,17,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node92 : Proves ledger selector92 := by
  refine divide (g := {3,8,11,5,6}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node87 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node88 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node89 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node90 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node91 (by decide +kernel)

def selector93 : Fin 17 → Fin 52 := ![20,17,1,2,4,5,6,7,8,9,10,19,12,13,14,15,16]

def test93 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 17 → Fin 52 := ![20,17,1,2,4,19,6,7,8,9,10,11,12,13,14,15,16]

def test94 : PaidTree.Plan ledger 17 :=
  (.fork r8 5 1 (.endCut face72) (.endCut face72))

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 17 → Fin 52 := ![20,19,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test95 : PaidTree.Plan ledger 17 :=
  (.fork r9 1 2 (.endCut face73) (.endCut face110))

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 17 → Fin 52 := ![20,17,1,2,4,5,6,7,19,9,10,11,12,13,14,15,16]

def test96 : PaidTree.Plan ledger 17 :=
  (.fork r11 0 8 (.fork r10 0 2 (.endCut face47) (.endCut face76)) (.endCut face49))

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 17 → Fin 52 := ![20,17,1,2,4,5,19,7,8,9,10,11,12,13,14,15,16]

def test97 : PaidTree.Plan ledger 17 :=
  (.fork r9 6 2 (.endCut face50) (.fork r11 0 6 (.endCut face112) (.endCut face112)))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 17 → Fin 52 := ![20,17,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16]

theorem node98 : Proves ledger selector98 := by
  refine divide (g := {11,5,1,8,6}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 19) node93 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node94 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node95 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node96 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node97 (by decide +kernel)

def selector99 : Fin 17 → Fin 52 := ![20,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test99 : PaidTree.Plan ledger 17 :=
  (.fork r0 3 1 (.proved selector92 node92) (.proved selector98 node98))

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 17 → Fin 52 := ![17,22,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16]

def test100 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 17 → Fin 52 := ![17,0,1,22,3,4,5,7,8,9,10,11,12,13,14,15,16]

def test101 : PaidTree.Plan ledger 17 :=
  (.endCut face3)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 17 → Fin 52 := ![17,0,1,2,3,4,5,7,22,9,10,11,12,13,14,15,16]

def test102 : PaidTree.Plan ledger 17 :=
  (.endCut face53)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 17 → Fin 52 := ![17,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {1,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 22) node100 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node101 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node102 (by decide +kernel)

def selector104 : Fin 17 → Fin 52 := ![20,22,1,2,17,4,5,7,8,9,10,11,12,13,14,15,16]

def test104 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 17 → Fin 52 := ![20,0,1,22,17,4,5,7,8,9,10,11,12,13,14,15,16]

def test105 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 17 → Fin 52 := ![20,23,1,2,17,4,5,7,22,9,10,11,12,13,14,15,16]

def test106 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 17 → Fin 52 := ![20,0,1,23,17,4,5,7,22,9,10,11,12,13,14,15,16]

def test107 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 17 → Fin 52 := ![20,0,1,2,17,4,5,7,22,9,10,23,12,13,14,15,16]

def test108 : PaidTree.Plan ledger 17 :=
  (.endCut face122)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 17 → Fin 52 := ![20,0,1,2,17,4,5,7,22,9,10,11,12,13,14,15,16]

theorem node109 : Proves ledger selector109 := by
  refine divide (g := {1,3,11}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 23) node106 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node107 (by decide +kernel)
  · exact take_child (i := 11) (t := 23) node108 (by decide +kernel)

def selector110 : Fin 17 → Fin 52 := ![20,0,1,2,17,4,5,7,8,9,10,11,12,13,14,15,16]

theorem node110 : Proves ledger selector110 := by
  refine divide (g := {1,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 22) node104 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node105 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node109 (by decide +kernel)

def selector111 : Fin 17 → Fin 52 := ![20,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16]

def test111 : PaidTree.Plan ledger 17 :=
  (.fork r7 0 4 (.proved selector103 node103) (.proved selector110 node110))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 17 → Fin 52 := ![21,0,1,18,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test112 : PaidTree.Plan ledger 17 :=
  (.endCut face0)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 17 → Fin 52 := ![21,0,1,17,3,4,5,6,7,18,10,11,12,13,14,15,16]

def test113 : PaidTree.Plan ledger 17 :=
  (.endCut face1)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 17 → Fin 52 := ![21,0,1,17,3,4,5,6,7,8,10,18,12,13,14,15,16]

def test114 : PaidTree.Plan ledger 17 :=
  (.endCut face2)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 17 → Fin 52 := ![21,0,1,17,3,4,5,18,7,8,10,11,12,13,14,15,16]

def test115 : PaidTree.Plan ledger 17 :=
  (.endCut face3)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 17 → Fin 52 := ![21,0,1,17,3,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node116 : Proves ledger selector116 := by
  refine divide (g := {3,9,11,7}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 18) node112 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node113 (by decide +kernel)
  · exact take_child (i := 11) (t := 18) node114 (by decide +kernel)
  · exact take_child (i := 7) (t := 18) node115 (by decide +kernel)

def selector117 : Fin 17 → Fin 52 := ![22,0,1,17,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test117 : PaidTree.Plan ledger 17 :=
  (.fork r12 7 0 (.endCut face3) (.proved selector116 node116))

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 17 → Fin 52 := ![20,0,1,19,21,4,5,6,7,8,10,11,12,13,14,15,16]

def test118 : PaidTree.Plan ledger 17 :=
  (.endCut face55)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 17 → Fin 52 := ![20,0,1,17,21,4,5,6,7,8,10,19,12,13,14,15,16]

def test119 : PaidTree.Plan ledger 17 :=
  (.endCut face39)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 17 → Fin 52 := ![20,0,1,17,21,4,5,6,7,19,10,11,12,13,14,15,16]

def test120 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 17 → Fin 52 := ![20,0,1,17,21,4,19,6,7,8,10,11,12,13,14,15,16]

def test121 : PaidTree.Plan ledger 17 :=
  (.endCut face40)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 17 → Fin 52 := ![20,0,1,17,21,4,5,19,7,8,10,11,12,13,14,15,16]

def test122 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 17 → Fin 52 := ![20,0,1,17,21,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node123 : Proves ledger selector123 := by
  refine divide (g := {3,11,9,6,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node118 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node119 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node120 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node121 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node122 (by decide +kernel)

def selector124 : Fin 17 → Fin 52 := ![20,0,1,17,22,4,5,6,7,8,10,11,12,13,14,15,16]

def test124 : PaidTree.Plan ledger 17 :=
  (.fork r12 7 4 (.endCut face41) (.proved selector123 node123))

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 17 → Fin 52 := ![23,0,1,17,3,4,5,6,7,22,10,11,12,13,14,15,16]

def test125 : PaidTree.Plan ledger 17 :=
  (.fork r3 9 7 (.endCut face1) (.endCut face3))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 17 → Fin 52 := ![20,0,1,17,23,4,5,6,7,22,10,11,12,13,14,15,16]

def test126 : PaidTree.Plan ledger 17 :=
  (.fork r3 9 7 (.endCut face56) (.endCut face41))

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 17 → Fin 52 := ![42,0,1,17,3,4,5,6,7,22,10,23,12,13,14,15,16]

def test127 : PaidTree.Plan ledger 17 :=
  (.endCut face57)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 17 → Fin 52 := ![20,0,1,17,3,4,5,6,7,42,10,23,12,13,14,15,16]

def test128 : PaidTree.Plan ledger 17 :=
  (.endCut face123)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 17 → Fin 52 := ![20,0,1,17,42,4,5,6,7,22,10,23,12,13,14,15,16]

def test129 : PaidTree.Plan ledger 17 :=
  (.endCut face59)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 17 → Fin 52 := ![20,0,1,17,3,4,5,42,7,22,10,23,12,13,14,15,16]

def test130 : PaidTree.Plan ledger 17 :=
  (.endCut face122)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 17 → Fin 52 := ![20,0,1,17,3,4,5,6,7,22,10,23,12,13,14,15,16]

theorem node131 : Proves ledger selector131 := by
  refine divide (g := {0,9,4,7}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 42) node127 (by decide +kernel)
  · exact take_child (i := 9) (t := 42) node128 (by decide +kernel)
  · exact take_child (i := 4) (t := 42) node129 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node130 (by decide +kernel)

def selector132 : Fin 17 → Fin 52 := ![20,0,1,17,3,4,5,6,7,22,10,11,12,13,14,15,16]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {0,4,11}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node125 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node126 (by decide +kernel)
  · exact take_child (i := 11) (t := 23) node131 (by decide +kernel)

def selector133 : Fin 17 → Fin 52 := ![20,0,1,17,3,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node133 : Proves ledger selector133 := by
  refine divide (g := {0,4,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node117 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node124 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node132 (by decide +kernel)

def selector134 : Fin 17 → Fin 52 := ![28,17,41,2,3,4,5,43,7,8,44,11,12,13,14,15,16]

def test134 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 17 → Fin 52 := ![28,17,41,2,3,4,43,6,7,8,44,11,12,13,14,15,16]

def test135 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 17 → Fin 52 := ![28,43,41,2,3,4,5,6,7,8,44,11,12,13,14,15,16]

def test136 : PaidTree.Plan ledger 17 :=
  (.endCut face4)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 17 → Fin 52 := ![28,17,41,2,3,4,5,6,7,43,44,11,12,13,14,15,16]

def test137 : PaidTree.Plan ledger 17 :=
  (.endCut face47)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
