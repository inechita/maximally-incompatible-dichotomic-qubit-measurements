import QubitMeasurements.Seven.TenJoint3602Cut00
import QubitMeasurements.Seven.TenJoint3602Cut01
import QubitMeasurements.Seven.TenJoint3602Cut02
import QubitMeasurements.Seven.TenJoint3602Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 81 := ![15,1,2,19,4,16,6,7,8,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 81 := ![15,1,2,3,4,16,6,7,8,9,19,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 81 := ![15,1,2,3,19,16,6,7,8,9,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 81 := ![19,1,2,3,4,16,6,7,8,9,10,11,12,13,14]

def test3 : PaidTree.Plan ledger 15 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 15 → Fin 81 := ![15,1,2,3,4,16,6,7,8,9,10,11,12,13,14]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {3,10,4,0}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node0 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node1 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node2 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node3 (by decide +kernel)

def selector5 : Fin 15 → Fin 81 := ![15,1,2,19,4,5,6,7,8,16,10,11,12,13,14]

def test5 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 15 → Fin 81 := ![15,1,2,3,23,5,6,17,8,16,19,11,12,13,14]

def test6 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 15 → Fin 81 := ![15,1,2,23,4,5,6,17,8,16,19,11,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 81 := ![23,1,2,3,4,5,6,17,8,16,19,11,12,13,14]

def test8 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 15 → Fin 81 := ![15,1,23,3,4,5,6,17,8,16,19,11,12,13,14]

def test9 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 81 := ![15,1,2,3,4,23,6,17,8,16,19,11,12,13,14]

def test10 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 81 := ![15,23,2,3,4,5,6,17,8,16,19,11,12,13,14]

def test11 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 81 := ![15,1,2,3,4,5,6,17,8,16,19,11,12,13,14]

theorem node12 : Proves ledger selector12 := by
  refine divide (g := {4,3,0,2,5,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node6 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node7 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node8 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node9 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node10 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node11 (by decide +kernel)

def selector13 : Fin 15 → Fin 81 := ![15,1,2,3,4,5,6,7,8,16,19,11,12,13,14]

def test13 : PaidTree.Plan ledger 15 :=
  (.fork r0 0 7 (.endCut face5) (.proved selector12 node12))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 81 := ![15,1,2,3,19,5,6,7,8,16,10,11,12,13,14]

def test14 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 15 → Fin 81 := ![19,1,2,3,4,5,6,7,8,16,10,11,12,13,14]

def test15 : PaidTree.Plan ledger 15 :=
  (.endCut face3)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 15 → Fin 81 := ![15,1,2,3,4,5,6,7,8,16,10,11,12,13,14]

theorem node16 : Proves ledger selector16 := by
  refine divide (g := {3,10,4,0}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node5 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node13 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node14 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node15 (by decide +kernel)

def selector17 : Fin 15 → Fin 81 := ![0,1,2,16,4,21,6,7,15,9,10,11,12,13,14]

def test17 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 15 → Fin 81 := ![0,1,24,16,4,22,6,7,15,26,10,11,12,13,14]

def test18 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 81 := ![24,1,2,16,4,22,6,7,15,26,10,11,12,13,14]

def test19 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 15 → Fin 81 := ![0,1,2,16,24,22,6,7,15,26,10,11,12,13,14]

def test20 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 81 := ![0,1,2,24,4,22,6,7,15,26,10,11,12,13,14]

def test21 : PaidTree.Plan ledger 15 :=
  (.endCut face14)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 81 := ![0,1,2,16,4,22,6,24,15,26,10,11,12,13,14]

def test22 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 15 → Fin 81 := ![0,1,2,16,4,22,24,7,15,26,10,11,12,13,14]

def test23 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 15 → Fin 81 := ![0,1,2,16,4,22,6,7,15,26,10,11,12,13,14]

theorem node24 : Proves ledger selector24 := by
  refine divide (g := {2,0,4,3,7,6}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node18 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node19 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node20 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node21 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node22 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node23 (by decide +kernel)

def selector25 : Fin 15 → Fin 81 := ![27,1,2,16,4,5,6,7,26,21,10,11,12,13,14]

def test25 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 15 → Fin 81 := ![0,1,2,16,27,5,6,7,26,21,10,11,12,13,14]

def test26 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 81 := ![0,1,27,16,4,5,6,7,26,24,10,11,12,13,14]

def test27 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 15 → Fin 81 := ![24,1,27,16,4,5,6,7,26,21,10,11,12,13,14]

def test28 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 15 → Fin 81 := ![0,1,27,16,24,5,6,7,26,21,10,11,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 81 := ![0,1,27,16,4,5,24,7,26,21,10,11,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 81 := ![0,1,27,16,4,5,6,24,26,21,10,11,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 81 := ![0,1,27,16,4,5,6,7,26,21,10,11,12,13,14]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {9,0,4,6,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 24) node27 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node28 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node29 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node30 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node31 (by decide +kernel)

def selector33 : Fin 15 → Fin 81 := ![0,1,2,27,4,5,6,7,26,24,10,11,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.endCut face14)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 81 := ![24,1,2,27,4,5,6,7,26,21,10,11,12,13,14]

def test34 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 15 → Fin 81 := ![0,1,2,27,24,5,6,7,26,21,10,11,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 15 → Fin 81 := ![0,1,2,27,4,5,24,7,26,21,10,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 81 := ![0,1,2,27,4,5,6,24,26,21,10,11,12,13,14]

def test37 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 15 → Fin 81 := ![0,1,2,27,4,5,6,7,26,21,10,11,12,13,14]

theorem node38 : Proves ledger selector38 := by
  refine divide (g := {9,0,4,6,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 24) node33 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node34 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node35 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node36 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node37 (by decide +kernel)

def selector39 : Fin 15 → Fin 81 := ![0,1,2,16,4,5,27,7,26,21,10,11,12,13,14]

def test39 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 15 → Fin 81 := ![0,1,2,16,4,27,6,7,26,21,10,11,12,13,14]

def test40 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 15 → Fin 81 := ![0,1,2,16,4,5,6,27,26,21,10,11,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 81 := ![0,1,2,16,4,5,6,7,26,21,10,11,12,13,14]

theorem node42 : Proves ledger selector42 := by
  refine divide (g := {0,4,2,3,6,5,7}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 27) node25 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node26 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node32 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node38 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node39 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node40 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node41 (by decide +kernel)

def selector43 : Fin 15 → Fin 81 := ![0,1,2,16,4,5,6,7,15,21,10,11,12,13,14]

def test43 : PaidTree.Plan ledger 15 :=
  (.fork r3 9 8 (.fork r2 3 5 (.endCut face14) (.proved selector24 node24)) (.proved selector42 node42))

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 15 → Fin 81 := ![0,1,21,16,4,18,6,7,15,9,10,11,12,13,14]

def test44 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 15 → Fin 81 := ![0,1,24,16,4,5,6,7,26,18,10,11,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 15 → Fin 81 := ![24,1,21,16,4,5,6,7,26,18,10,11,12,13,14]

def test46 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 15 → Fin 81 := ![0,1,21,16,24,5,6,7,26,18,10,11,12,13,14]

def test47 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 15 → Fin 81 := ![0,1,21,16,4,5,24,7,26,18,10,11,12,13,14]

def test48 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 15 → Fin 81 := ![0,1,21,16,4,5,6,24,26,18,10,11,12,13,14]

def test49 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 15 → Fin 81 := ![0,1,21,16,4,5,6,7,26,18,10,11,12,13,14]

theorem node50 : Proves ledger selector50 := by
  refine divide (g := {2,0,4,6,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node45 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node46 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node47 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node48 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node49 (by decide +kernel)

def selector51 : Fin 15 → Fin 81 := ![0,1,21,16,4,5,6,7,15,18,10,11,12,13,14]

def test51 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 8 (.endCut face266) (.proved selector50 node50))

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 15 → Fin 81 := ![0,1,21,16,18,25,6,7,15,9,10,11,12,13,14]

def test52 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 15 → Fin 81 := ![0,1,21,16,18,5,6,7,15,25,10,11,12,13,14]

def test53 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 15 → Fin 81 := ![25,1,21,16,18,5,6,7,15,9,10,11,12,13,14]

def test54 : PaidTree.Plan ledger 15 :=
  (.endCut face31)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 15 → Fin 81 := ![0,1,21,16,18,5,6,7,15,9,10,11,12,13,14]

theorem node55 : Proves ledger selector55 := by
  refine divide (g := {5,9,0}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node52 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node53 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node54 (by decide +kernel)

def selector56 : Fin 15 → Fin 81 := ![0,1,21,16,4,5,6,7,15,9,10,11,12,13,14]

theorem node56 : Proves ledger selector56 := by
  refine divide (g := {5,9,4}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node44 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node51 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node55 (by decide +kernel)

def selector57 : Fin 15 → Fin 81 := ![0,1,2,16,4,5,6,7,15,9,10,11,12,13,14]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node17 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node43 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node56 (by decide +kernel)

def selector58 : Fin 15 → Fin 81 := ![0,1,2,3,4,21,6,7,15,9,16,11,12,13,14]

def test58 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 15 → Fin 81 := ![0,1,2,3,24,5,6,7,28,21,16,11,12,13,14]

def test59 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 15 → Fin 81 := ![24,1,2,3,4,5,6,7,28,21,16,11,12,13,14]

def test60 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 15 → Fin 81 := ![0,1,24,3,4,5,6,7,28,27,16,11,12,13,14]

def test61 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 15 → Fin 81 := ![0,1,24,3,27,5,6,7,28,21,16,11,12,13,14]

def test62 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 15 → Fin 81 := ![27,1,24,3,4,5,6,7,28,21,16,11,12,13,14]

def test63 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 15 → Fin 81 := ![0,1,24,3,4,5,6,27,28,21,16,11,12,13,14]

def test64 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 15 → Fin 81 := ![0,1,24,3,4,5,27,7,28,21,16,11,12,13,14]

def test65 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 15 → Fin 81 := ![0,1,24,3,4,27,6,7,28,21,16,11,12,13,14]

def test66 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 15 → Fin 81 := ![0,1,24,3,4,5,6,7,28,21,16,11,12,13,14]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {9,4,0,7,6,5}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 27) node61 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node62 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node63 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node64 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node65 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node66 (by decide +kernel)

def selector68 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,28,27,24,11,12,13,14]

def test68 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 15 → Fin 81 := ![0,1,2,3,27,5,6,7,28,21,24,11,12,13,14]

def test69 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 15 → Fin 81 := ![27,1,2,3,4,5,6,7,28,21,24,11,12,13,14]

def test70 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,27,28,21,24,11,12,13,14]

def test71 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,27,7,28,21,24,11,12,13,14]

def test72 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 15 → Fin 81 := ![0,1,2,3,4,27,6,7,28,21,24,11,12,13,14]

def test73 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,28,21,24,11,12,13,14]

theorem node74 : Proves ledger selector74 := by
  refine divide (g := {9,4,0,7,6,5}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 27) node68 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node69 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node70 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node71 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node72 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node73 (by decide +kernel)

def selector75 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,24,28,21,16,11,12,13,14]

def test75 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,24,7,28,21,16,11,12,13,14]

def test76 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,28,21,16,11,12,13,14]

theorem node77 : Proves ledger selector77 := by
  refine divide (g := {4,0,2,10,7,6}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node59 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node60 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node67 (by decide +kernel)
  · exact take_child (i := 10) (t := 24) node74 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node75 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node76 (by decide +kernel)

def selector78 : Fin 15 → Fin 81 := ![0,1,2,3,20,5,6,7,15,26,16,11,12,13,14]

def test78 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 15 → Fin 81 := ![0,1,20,3,4,5,6,7,15,26,16,11,12,13,14]

def test79 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 15 → Fin 81 := ![0,1,27,3,4,5,6,7,20,28,16,11,12,13,14]

def test80 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 15 → Fin 81 := ![0,1,2,3,27,5,6,7,20,28,16,11,12,13,14]

def test81 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,20,28,27,11,12,13,14]

def test82 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 15 → Fin 81 := ![27,1,2,3,4,5,6,7,20,28,16,11,12,13,14]

def test83 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,27,20,28,16,11,12,13,14]

def test84 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 15 → Fin 81 := ![0,1,2,3,4,27,6,7,20,28,16,11,12,13,14]

def test85 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,27,7,20,28,16,11,12,13,14]

def test86 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,20,28,16,11,12,13,14]

theorem node87 : Proves ledger selector87 := by
  refine divide (g := {2,4,10,0,7,5,6}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 27) node80 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node81 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node82 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node83 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node84 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node85 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node86 (by decide +kernel)

def selector88 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,20,26,16,11,12,13,14]

def test88 : PaidTree.Plan ledger 15 :=
  (.fork r4 6 9 (.endCut face33) (.proved selector87 node87))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 15 → Fin 81 := ![0,1,2,3,23,5,6,17,15,26,20,11,12,13,14]

def test89 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 15 → Fin 81 := ![0,1,23,3,4,5,6,17,15,26,20,11,12,13,14]

def test90 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 15 → Fin 81 := ![0,1,2,23,4,5,6,17,15,26,20,11,12,13,14]

def test91 : PaidTree.Plan ledger 15 :=
  (.endCut face14)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 15 → Fin 81 := ![0,1,2,3,4,23,6,17,15,26,20,11,12,13,14]

def test92 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,17,23,26,20,11,12,13,14]

def test93 : PaidTree.Plan ledger 15 :=
  (.fork r5 7 0 (.endCut face45) (.endCut face46))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 15 → Fin 81 := ![0,23,2,3,4,5,6,17,15,26,20,11,12,13,14]

def test94 : PaidTree.Plan ledger 15 :=
  (.endCut face242)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,17,15,26,20,11,12,13,14]

theorem node95 : Proves ledger selector95 := by
  refine divide (g := {4,2,3,5,8,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node89 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node90 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node91 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node92 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node93 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node94 (by decide +kernel)

def selector96 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,15,26,20,11,12,13,14]

def test96 : PaidTree.Plan ledger 15 :=
  (.fork r0 8 7 (.fork r5 8 0 (.endCut face45) (.endCut face46)) (.proved selector95 node95))

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,15,26,16,11,12,13,14]

theorem node97 : Proves ledger selector97 := by
  refine divide (g := {4,2,8,10}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 20) node78 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node79 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node88 (by decide +kernel)
  · exact take_child (i := 10) (t := 20) node96 (by decide +kernel)

def selector98 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,15,21,16,11,12,13,14]

def test98 : PaidTree.Plan ledger 15 :=
  (.fork r6 8 9 (.fork r4 6 8 (.endCut face33) (.proved selector77 node77)) (.proved selector97 node97))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 15 → Fin 81 := ![0,1,21,3,4,25,6,7,15,9,16,11,12,13,14]

def test99 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 15 → Fin 81 := ![0,1,24,3,4,5,6,7,26,25,16,11,12,13,14]

def test100 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 15 → Fin 81 := ![0,1,21,3,24,5,6,7,26,25,16,11,12,13,14]

def test101 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 15 → Fin 81 := ![24,1,21,3,4,5,6,7,26,25,16,11,12,13,14]

def test102 : PaidTree.Plan ledger 15 :=
  (.endCut face48)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 15 → Fin 81 := ![0,1,21,3,4,5,24,7,26,25,16,11,12,13,14]

def test103 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 15 → Fin 81 := ![0,1,21,3,4,5,6,24,26,25,16,11,12,13,14]

def test104 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 15 → Fin 81 := ![0,1,21,3,4,5,6,7,26,25,16,11,12,13,14]

theorem node105 : Proves ledger selector105 := by
  refine divide (g := {2,4,0,6,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node100 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node101 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node102 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node103 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node104 (by decide +kernel)

def selector106 : Fin 15 → Fin 81 := ![0,1,21,3,4,5,6,7,15,25,16,11,12,13,14]

def test106 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 8 (.endCut face42) (.proved selector105 node105))

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 15 → Fin 81 := ![25,1,21,3,4,18,6,7,26,9,16,11,12,13,14]

def test107 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 15 → Fin 81 := ![25,1,21,3,4,5,6,7,26,18,16,11,12,13,14]

def test108 : PaidTree.Plan ledger 15 :=
  (.endCut face48)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 15 → Fin 81 := ![25,1,21,3,18,5,6,7,26,9,16,11,12,13,14]

def test109 : PaidTree.Plan ledger 15 :=
  (.endCut face49)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 15 → Fin 81 := ![25,1,21,3,4,5,6,7,26,9,16,11,12,13,14]

theorem node110 : Proves ledger selector110 := by
  refine divide (g := {5,9,4}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node107 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node108 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node109 (by decide +kernel)

def selector111 : Fin 15 → Fin 81 := ![25,1,21,3,4,5,6,7,15,9,16,11,12,13,14]

def test111 : PaidTree.Plan ledger 15 :=
  (.fork r6 8 2 (.proved selector110 node110) (.endCut face50))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 15 → Fin 81 := ![0,1,21,3,4,5,6,7,15,9,16,11,12,13,14]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {5,9,0}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node99 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node106 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node111 (by decide +kernel)

def selector113 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,15,9,16,11,12,13,14]

theorem node113 : Proves ledger selector113 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node58 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node98 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node112 (by decide +kernel)

def selector114 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test114 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.fork r1 5 9 (.proved selector4 node4) (.proved selector16 node16)) (.fork r7 3 10 (.proved selector57 node57) (.proved selector113 node113)))

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 15 → Fin 81 := ![15,30,2,16,4,25,6,32,8,9,10,11,12,13,14]

def test115 : PaidTree.Plan ledger 15 :=
  (.endCut face51)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 15 → Fin 81 := ![15,32,2,16,4,25,6,7,8,9,10,11,12,13,14]

def test116 : PaidTree.Plan ledger 15 :=
  (.fork r9 5 8 (.endCut face0) (.endCut face13))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 15 → Fin 81 := ![15,30,32,16,4,25,6,7,8,9,10,11,12,13,14]

def test117 : PaidTree.Plan ledger 15 :=
  (.endCut face54)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 15 → Fin 81 := ![15,30,2,16,4,25,6,7,8,9,10,11,12,13,14]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {7,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node115 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node116 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node117 (by decide +kernel)

def selector119 : Fin 15 → Fin 81 := ![0,30,2,16,4,25,6,26,15,9,10,11,12,13,14]

def test119 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 15 → Fin 81 := ![0,26,2,16,4,25,6,7,15,9,10,11,12,13,14]

def test120 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 15 → Fin 81 := ![0,30,26,16,4,25,6,7,15,9,10,11,12,13,14]

def test121 : PaidTree.Plan ledger 15 :=
  (.endCut face129)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 15 → Fin 81 := ![0,30,2,26,4,25,6,38,15,9,10,11,12,13,14]

def test122 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 15 → Fin 81 := ![0,30,38,26,4,25,6,7,15,9,10,11,12,13,14]

def test123 : PaidTree.Plan ledger 15 :=
  (.endCut face129)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 15 → Fin 81 := ![0,30,2,26,4,38,6,7,15,9,10,11,12,13,14]

def test124 : PaidTree.Plan ledger 15 :=
  (.endCut face127)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 15 → Fin 81 := ![0,38,2,26,4,25,6,7,15,9,10,11,12,13,14]

def test125 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 15 → Fin 81 := ![0,30,2,26,4,25,6,7,15,9,10,11,12,13,14]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {7,2,5,1}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 38) node122 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node123 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node124 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node125 (by decide +kernel)

def selector127 : Fin 15 → Fin 81 := ![0,30,2,16,4,25,6,7,15,9,10,11,12,13,14]

theorem node127 : Proves ledger selector127 := by
  refine divide (g := {7,1,2,3}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 26) node119 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node120 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node121 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node126 (by decide +kernel)

def selector128 : Fin 15 → Fin 81 := ![0,30,2,16,4,25,6,7,8,9,10,11,12,13,14]

def test128 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.proved selector118 node118) (.proved selector127 node127))

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 15 → Fin 81 := ![32,30,2,16,4,5,6,15,8,25,10,11,12,13,14]

def test129 : PaidTree.Plan ledger 15 :=
  (.fork r9 9 8 (.endCut face222) (.endCut face225))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 15 → Fin 81 := ![0,30,2,16,4,5,6,15,32,25,10,11,12,13,14]

def test130 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 15 → Fin 81 := ![0,30,32,16,4,5,6,15,8,25,10,11,12,13,14]

def test131 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 15 → Fin 81 := ![0,30,2,16,4,5,6,15,8,25,10,11,12,13,14]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {0,8,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 32) node129 (by decide +kernel)
  · exact take_child (i := 8) (t := 32) node130 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node131 (by decide +kernel)

def selector133 : Fin 15 → Fin 81 := ![0,15,24,16,4,22,6,7,33,42,10,11,12,13,14]

def test133 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 15 → Fin 81 := ![24,15,2,16,4,22,6,7,33,42,10,11,12,13,14]

def test134 : PaidTree.Plan ledger 15 :=
  (.endCut face115)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 15 → Fin 81 := ![0,15,2,16,24,22,6,7,33,42,10,11,12,13,14]

def test135 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 15 → Fin 81 := ![0,15,2,24,4,22,6,7,33,42,10,11,12,13,14]

def test136 : PaidTree.Plan ledger 15 :=
  (.endCut face62)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,6,24,33,42,10,11,12,13,14]

def test137 : PaidTree.Plan ledger 15 :=
  (.endCut face61)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,24,7,33,42,10,11,12,13,14]

def test138 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
