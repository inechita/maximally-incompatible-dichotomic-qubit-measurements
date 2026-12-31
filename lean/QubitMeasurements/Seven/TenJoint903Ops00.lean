import QubitMeasurements.Seven.TenJoint903Cut00
import QubitMeasurements.Seven.TenJoint903Cut01
import QubitMeasurements.Seven.TenJoint903Cut02
import QubitMeasurements.Seven.TenJoint903Cut03
import QubitMeasurements.Seven.TenJoint903Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 16 → Fin 99 := ![0,16,2,17,4,18,6,7,8,9,10,11,12,13,14,15]

def test0 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 16 → Fin 99 := ![0,16,18,17,4,5,6,7,8,9,10,11,12,13,14,15]

def test1 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 16 → Fin 99 := ![0,16,2,17,4,5,6,7,8,9,18,11,12,13,14,15]

def test2 : PaidTree.Plan ledger 16 :=
  (.endCut face6)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 16 → Fin 99 := ![0,18,2,17,4,5,6,7,8,9,10,11,12,13,14,15]

def test3 : PaidTree.Plan ledger 16 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 16 → Fin 99 := ![0,16,2,17,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {5,2,10,1}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node0 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node1 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node2 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node3 (by decide +kernel)

def selector5 : Fin 16 → Fin 99 := ![0,16,2,3,17,18,6,7,8,9,10,11,12,13,14,15]

def test5 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 16 → Fin 99 := ![0,16,18,3,17,5,6,7,8,9,10,11,12,13,14,15]

def test6 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 16 → Fin 99 := ![0,16,2,3,17,5,6,7,8,9,18,11,12,13,14,15]

def test7 : PaidTree.Plan ledger 16 :=
  (.endCut face6)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 16 → Fin 99 := ![0,18,2,3,17,5,6,7,8,9,10,11,12,13,14,15]

def test8 : PaidTree.Plan ledger 16 :=
  (.endCut face3)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 16 → Fin 99 := ![0,16,2,3,17,5,6,7,8,9,10,11,12,13,14,15]

theorem node9 : Proves ledger selector9 := by
  refine divide (g := {5,2,10,1}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node5 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node6 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node7 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node8 (by decide +kernel)

def selector10 : Fin 16 → Fin 99 := ![0,1,2,25,4,26,16,7,8,9,10,11,12,13,14,15]

def test10 : PaidTree.Plan ledger 16 :=
  (.endCut face180)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 16 → Fin 99 := ![26,1,2,25,4,17,16,7,8,9,10,11,12,13,14,15]

def test11 : PaidTree.Plan ledger 16 :=
  (.endCut face203)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 16 → Fin 99 := ![0,26,2,25,4,17,16,7,8,9,10,11,12,13,14,15]

def test12 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 16 → Fin 99 := ![0,1,2,25,4,17,16,7,26,9,10,11,12,13,14,15]

def test13 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 16 → Fin 99 := ![0,1,2,25,4,17,16,7,8,26,10,11,12,13,14,15]

def test14 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 16 → Fin 99 := ![0,1,2,25,4,17,16,7,8,9,10,11,12,13,14,15]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {5,0,1,8,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 26) node10 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node11 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node12 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node13 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node14 (by decide +kernel)

def selector16 : Fin 16 → Fin 99 := ![0,1,2,20,4,17,16,7,8,9,10,11,12,13,14,15]

def test16 : PaidTree.Plan ledger 16 :=
  (.fork r1 8 3 (.endCut face169) (.proved selector15 node15))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 16 → Fin 99 := ![0,23,2,27,25,17,16,7,8,9,10,11,12,13,14,15]

def test17 : PaidTree.Plan ledger 16 :=
  (.endCut face15)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 16 → Fin 99 := ![23,1,2,27,25,17,16,7,8,9,10,11,12,13,14,15]

def test18 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 16 → Fin 99 := ![0,1,2,27,25,23,16,7,8,9,10,11,12,13,14,15]

def test19 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 16 → Fin 99 := ![0,1,2,27,25,17,16,7,8,9,23,11,12,13,14,15]

def test20 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 16 → Fin 99 := ![0,1,2,27,25,17,16,7,23,9,10,11,12,13,14,15]

def test21 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 16 → Fin 99 := ![0,1,2,27,25,17,16,7,8,23,10,11,12,13,14,15]

def test22 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 16 → Fin 99 := ![0,1,2,27,25,17,16,7,8,9,10,11,12,13,14,15]

theorem node23 : Proves ledger selector23 := by
  refine divide (g := {1,0,5,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 23) node17 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node18 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node19 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node20 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node21 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node22 (by decide +kernel)

def selector24 : Fin 16 → Fin 99 := ![0,1,2,3,20,17,16,7,8,9,10,11,12,13,14,15]

def test24 : PaidTree.Plan ledger 16 :=
  (.fork r3 5 3 (.fork r2 4 8 (.endCut face13) (.endCut face198)) (.fork r1 8 4 (.endCut face198) (.proved selector23 node23)))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 16 → Fin 99 := ![0,20,2,24,4,17,16,7,8,9,10,11,12,13,14,15]

def test25 : PaidTree.Plan ledger 16 :=
  (.fork r2 1 8 (.endCut face168) (.endCut face169))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 16 → Fin 99 := ![0,23,2,3,24,17,16,7,8,9,10,11,12,13,14,15]

def test26 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 16 → Fin 99 := ![0,21,2,3,24,17,16,7,23,9,10,11,12,13,14,15]

def test27 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 16 → Fin 99 := ![0,21,2,3,24,17,16,7,8,23,10,11,12,13,14,15]

def test28 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 16 → Fin 99 := ![0,21,2,3,24,17,16,7,8,9,10,11,12,13,14,15]

theorem node29 : Proves ledger selector29 := by
  refine divide (g := {1,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 23) node26 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node27 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node28 (by decide +kernel)

def selector30 : Fin 16 → Fin 99 := ![21,20,2,3,24,17,16,7,8,9,10,11,12,13,14,15]

def test30 : PaidTree.Plan ledger 16 :=
  (.fork r4 0 8 (.endCut face21) (.endCut face198))

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 16 → Fin 99 := ![0,20,2,3,24,17,16,7,8,9,23,11,12,13,14,15]

def test31 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 16 → Fin 99 := ![0,20,2,3,24,17,16,7,23,9,21,11,12,13,14,15]

def test32 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 16 → Fin 99 := ![0,20,2,3,24,17,16,7,8,23,21,11,12,13,14,15]

def test33 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 16 → Fin 99 := ![0,20,2,3,24,17,16,7,8,9,21,11,12,13,14,15]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 23) node31 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node32 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node33 (by decide +kernel)

def selector35 : Fin 16 → Fin 99 := ![0,20,2,3,24,17,16,7,8,9,10,11,12,13,14,15]

theorem node35 : Proves ledger selector35 := by
  refine divide (g := {1,0,10}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 21) node29 (by decide +kernel)
  · exact take_child (i := 0) (t := 21) node30 (by decide +kernel)
  · exact take_child (i := 10) (t := 21) node34 (by decide +kernel)

def selector36 : Fin 16 → Fin 99 := ![24,20,2,28,4,17,16,7,8,9,10,11,12,13,14,15]

def test36 : PaidTree.Plan ledger 16 :=
  (.endCut face204)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 16 → Fin 99 := ![24,20,2,3,28,17,16,7,8,9,10,11,12,13,14,15]

def test37 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 16 → Fin 99 := ![28,20,2,3,4,17,16,7,8,9,10,11,12,13,14,15]

def test38 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 16 → Fin 99 := ![24,20,2,3,4,17,16,7,8,9,10,11,12,13,14,15]

theorem node39 : Proves ledger selector39 := by
  refine divide (g := {3,4,0}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 28) node36 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node37 (by decide +kernel)
  · exact take_child (i := 0) (t := 28) node38 (by decide +kernel)

def selector40 : Fin 16 → Fin 99 := ![0,20,2,3,4,17,16,7,8,9,10,11,12,13,14,15]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {3,4,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 24) node25 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node35 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node39 (by decide +kernel)

def selector41 : Fin 16 → Fin 99 := ![0,1,2,3,4,17,16,7,8,9,10,11,12,13,14,15]

theorem node41 : Proves ledger selector41 := by
  refine divide (g := {3,4,1}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 20) node16 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node24 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node40 (by decide +kernel)

def selector42 : Fin 16 → Fin 99 := ![22,1,17,29,4,5,16,7,8,9,10,11,12,13,14,15]

def test42 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 16 → Fin 99 := ![0,22,17,29,4,5,16,7,8,9,10,11,12,13,14,15]

def test43 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 16 → Fin 99 := ![0,1,17,29,4,5,16,7,8,9,22,11,12,13,14,15]

def test44 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 16 → Fin 99 := ![0,1,22,29,4,5,16,7,8,9,10,11,12,13,14,15]

def test45 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 16 → Fin 99 := ![0,1,17,29,4,5,16,7,22,9,10,11,12,13,14,15]

def test46 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face175) (.endCut face30))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 16 → Fin 99 := ![0,1,17,29,4,5,16,7,8,9,10,11,12,13,14,15]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {0,1,10,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node42 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node43 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node44 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node45 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node46 (by decide +kernel)

def selector48 : Fin 16 → Fin 99 := ![22,1,17,35,4,32,16,7,8,9,10,11,12,13,14,29]

def test48 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 16 → Fin 99 := ![0,22,17,35,4,32,16,7,8,9,10,11,12,13,14,29]

def test49 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 16 → Fin 99 := ![0,1,17,35,4,32,16,7,8,9,22,11,12,13,14,29]

def test50 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 16 → Fin 99 := ![0,1,17,35,4,32,16,7,22,9,10,11,12,13,14,29]

def test51 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 16 → Fin 99 := ![0,1,22,35,4,32,16,7,8,9,10,11,12,13,14,29]

def test52 : PaidTree.Plan ledger 16 :=
  (.fork r6 5 15 (.endCut face28) (.endCut face229))

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 16 → Fin 99 := ![0,1,17,35,4,32,16,7,8,9,10,11,12,13,14,29]

theorem node53 : Proves ledger selector53 := by
  refine divide (g := {0,1,10,8,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node48 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node49 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node50 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node51 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node52 (by decide +kernel)

def selector54 : Fin 16 → Fin 99 := ![0,37,17,24,4,32,16,7,8,9,10,11,12,13,14,35]

def test54 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 16 → Fin 99 := ![0,1,17,24,4,32,16,7,8,9,37,11,12,13,14,35]

def test55 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 16 → Fin 99 := ![37,1,17,24,4,32,16,7,8,9,10,11,12,13,14,35]

def test56 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 16 → Fin 99 := ![0,1,17,24,4,32,16,7,37,9,10,11,12,13,14,35]

def test57 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 16 → Fin 99 := ![0,22,37,24,4,32,16,7,8,9,10,11,12,13,14,39]

def test58 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 16 → Fin 99 := ![0,1,37,24,4,32,16,7,8,9,22,11,12,13,14,39]

def test59 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 16 → Fin 99 := ![0,1,37,22,4,32,16,7,8,9,10,11,12,13,14,39]

def test60 : PaidTree.Plan ledger 16 :=
  (.endCut face229)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 16 → Fin 99 := ![0,1,37,24,4,32,16,7,22,9,10,11,12,13,14,39]

def test61 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 16 → Fin 99 := ![0,1,37,24,4,32,16,7,8,9,10,11,12,13,14,39]

theorem node62 : Proves ledger selector62 := by
  refine divide (g := {1,10,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 22) node58 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node59 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node60 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node61 (by decide +kernel)

def selector63 : Fin 16 → Fin 99 := ![0,1,37,24,4,32,16,7,8,9,10,11,12,13,14,35]

def test63 : PaidTree.Plan ledger 16 :=
  (.fork r7 1 15 (.endCut face179) (.proved selector62 node62))

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 16 → Fin 99 := ![0,1,17,24,4,37,16,7,8,9,10,11,12,13,14,35]

def test64 : PaidTree.Plan ledger 16 :=
  (.endCut face43)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 16 → Fin 99 := ![38,1,17,37,4,32,16,7,8,9,10,11,12,13,14,35]

def test65 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 16 → Fin 99 := ![0,1,17,37,4,32,16,7,8,9,38,11,12,13,14,35]

def test66 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 16 → Fin 99 := ![0,38,17,37,4,32,16,7,8,9,10,11,12,13,14,35]

def test67 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 16 → Fin 99 := ![0,1,17,37,4,32,16,7,38,9,10,11,12,13,14,35]

def test68 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 16 → Fin 99 := ![0,1,17,37,4,38,16,7,8,9,10,11,12,13,14,35]

def test69 : PaidTree.Plan ledger 16 :=
  (.endCut face43)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 16 → Fin 99 := ![0,1,38,37,4,32,16,7,8,9,10,11,12,13,14,35]

def test70 : PaidTree.Plan ledger 16 :=
  (.endCut face229)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 16 → Fin 99 := ![0,1,17,37,4,32,16,7,8,38,10,11,12,13,14,35]

def test71 : PaidTree.Plan ledger 16 :=
  (.endCut face346)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 16 → Fin 99 := ![0,1,17,37,4,32,16,7,8,9,10,11,12,13,14,35]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {0,10,1,8,5,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 38) node65 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node66 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node67 (by decide +kernel)
  · exact take_child (i := 8) (t := 38) node68 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node69 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node70 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node71 (by decide +kernel)

def selector73 : Fin 16 → Fin 99 := ![0,1,17,24,4,32,16,7,8,37,10,11,12,13,14,35]

def test73 : PaidTree.Plan ledger 16 :=
  (.endCut face346)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 16 → Fin 99 := ![0,1,17,24,4,32,16,7,8,9,10,11,12,13,14,35]

theorem node74 : Proves ledger selector74 := by
  refine divide (g := {1,10,0,8,2,5,3,9}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 37) node54 (by decide +kernel)
  · exact take_child (i := 10) (t := 37) node55 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node56 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node57 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node63 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node64 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node72 (by decide +kernel)
  · exact take_child (i := 9) (t := 37) node73 (by decide +kernel)

def selector75 : Fin 16 → Fin 99 := ![0,1,32,24,4,5,16,7,8,9,22,11,12,13,14,29]

def test75 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 16 → Fin 99 := ![0,22,32,24,4,5,16,7,8,9,10,11,12,13,14,29]

def test76 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 16 → Fin 99 := ![0,1,32,22,4,5,16,7,8,9,10,11,12,13,14,29]

def test77 : PaidTree.Plan ledger 16 :=
  (.fork r6 2 15 (.endCut face28) (.endCut face229))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 16 → Fin 99 := ![0,1,32,24,4,5,16,7,22,9,10,11,12,13,14,29]

def test78 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 16 → Fin 99 := ![0,1,32,24,4,5,16,7,8,9,10,11,12,13,14,29]

theorem node79 : Proves ledger selector79 := by
  refine divide (g := {10,1,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node75 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node76 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node77 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node78 (by decide +kernel)

def selector80 : Fin 16 → Fin 99 := ![0,1,17,24,4,5,16,7,8,9,10,11,12,13,14,15]

def test80 : PaidTree.Plan ledger 16 :=
  (.fork r10 3 15 (.proved selector47 node47) (.fork r9 5 2 (.fork r8 3 15 (.proved selector53 node53) (.proved selector74 node74)) (.proved selector79 node79)))

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 16 → Fin 99 := ![41,1,32,3,31,5,16,7,8,9,10,11,12,13,14,15]

def test81 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 16 → Fin 99 := ![0,1,32,3,31,5,16,7,8,9,41,11,12,13,14,15]

def test82 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 16 → Fin 99 := ![0,1,32,3,31,5,16,7,41,9,10,11,12,13,14,15]

def test83 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 16 → Fin 99 := ![0,1,41,3,31,5,16,7,8,9,10,11,12,13,14,15]

def test84 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 16 → Fin 99 := ![0,1,32,3,31,5,41,7,8,9,10,11,12,13,14,15]

def test85 : PaidTree.Plan ledger 16 :=
  (.fork r12 2 15 (.endCut face56) (.fork r11 2 3 (.endCut face56) (.endCut face52)))

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 16 → Fin 99 := ![0,1,32,3,31,5,16,7,8,9,10,11,12,13,14,15]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {0,10,8,2,6}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 41) node81 (by decide +kernel)
  · exact take_child (i := 10) (t := 41) node82 (by decide +kernel)
  · exact take_child (i := 8) (t := 41) node83 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node84 (by decide +kernel)
  · exact take_child (i := 6) (t := 41) node85 (by decide +kernel)

def selector87 : Fin 16 → Fin 99 := ![23,1,17,3,31,40,16,7,8,9,10,11,12,13,14,15]

def test87 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 16 → Fin 99 := ![0,23,17,3,31,40,16,7,8,9,10,11,12,13,14,15]

def test88 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,8,9,23,11,12,13,14,15]

def test89 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 16 → Fin 99 := ![0,1,23,3,31,40,16,7,8,9,10,11,12,13,14,15]

def test90 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,23,9,10,11,12,13,14,15]

def test91 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 16 → Fin 99 := ![45,1,17,3,31,40,16,7,8,23,10,11,12,13,14,15]

def test92 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 16 → Fin 99 := ![0,45,17,3,31,40,16,7,8,23,10,11,12,13,14,15]

def test93 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,8,23,45,11,12,13,14,15]

def test94 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,45,23,10,11,12,13,14,15]

def test95 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 16 → Fin 99 := ![0,1,45,3,31,40,16,7,8,23,10,11,12,13,14,15]

def test96 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 16 → Fin 99 := ![0,1,17,3,31,45,16,7,8,23,10,11,12,13,14,15]

def test97 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 16 → Fin 99 := ![22,1,17,3,31,40,45,7,8,23,10,11,12,13,14,44]

def test98 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 16 → Fin 99 := ![0,22,17,3,31,40,45,7,8,23,10,11,12,13,14,44]

def test99 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,45,7,8,23,22,11,12,13,14,44]

def test100 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,45,7,22,23,10,11,12,13,14,44]

def test101 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 16 → Fin 99 := ![0,1,22,3,31,40,45,7,8,23,10,11,12,13,14,44]

def test102 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,45,7,8,23,10,11,12,13,14,44]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {0,1,10,8,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node98 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node99 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node100 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node101 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node102 (by decide +kernel)

def selector104 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,45,7,8,23,10,11,12,13,14,15]

def test104 : PaidTree.Plan ledger 16 :=
  (.fork r13 5 15 (.endCut face63) (.proved selector103 node103))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,8,23,10,11,12,13,14,15]

theorem node105 : Proves ledger selector105 := by
  refine divide (g := {0,1,10,8,2,5,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node93 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node94 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node95 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node96 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node97 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node104 (by decide +kernel)

def selector106 : Fin 16 → Fin 99 := ![0,1,17,3,31,40,16,7,8,9,10,11,12,13,14,15]

theorem node106 : Proves ledger selector106 := by
  refine divide (g := {0,1,10,2,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node87 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node88 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node89 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node90 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node91 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node105 (by decide +kernel)

def selector107 : Fin 16 → Fin 99 := ![23,1,17,40,31,42,16,7,8,9,10,11,12,13,14,15]

def test107 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 16 → Fin 99 := ![0,23,17,40,31,42,16,7,8,9,10,11,12,13,14,15]

def test108 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,8,9,23,11,12,13,14,15]

def test109 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 16 → Fin 99 := ![0,1,23,40,31,42,16,7,8,9,10,11,12,13,14,15]

def test110 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,23,9,10,11,12,13,14,15]

def test111 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 16 → Fin 99 := ![45,1,17,40,31,42,16,7,8,23,10,11,12,13,14,15]

def test112 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,8,23,45,11,12,13,14,15]

def test113 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 16 → Fin 99 := ![0,45,17,40,31,42,16,7,8,23,10,11,12,13,14,15]

def test114 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,45,23,10,11,12,13,14,15]

def test115 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 16 → Fin 99 := ![0,1,45,40,31,42,16,7,8,23,10,11,12,13,14,15]

def test116 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 16 → Fin 99 := ![0,1,17,45,31,42,16,7,8,23,10,11,12,13,14,15]

def test117 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 16 → Fin 99 := ![22,1,17,40,31,42,45,7,8,23,10,11,12,13,14,44]

def test118 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,45,7,8,23,22,11,12,13,14,44]

def test119 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 16 → Fin 99 := ![0,22,17,40,31,42,45,7,8,23,10,11,12,13,14,44]

def test120 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,45,7,22,23,10,11,12,13,14,44]

def test121 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 16 → Fin 99 := ![0,1,22,40,31,42,45,7,8,23,10,11,12,13,14,44]

def test122 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,45,7,8,23,10,11,12,13,14,44]

theorem node123 : Proves ledger selector123 := by
  refine divide (g := {0,10,1,8,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node118 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node119 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node120 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node121 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node122 (by decide +kernel)

def selector124 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,45,7,8,23,10,11,12,13,14,15]

def test124 : PaidTree.Plan ledger 16 :=
  (.fork r13 3 15 (.endCut face63) (.proved selector123 node123))

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,8,23,10,11,12,13,14,15]

theorem node125 : Proves ledger selector125 := by
  refine divide (g := {0,10,1,8,2,3,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node112 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node113 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node114 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node115 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node116 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node117 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node124 (by decide +kernel)

def selector126 : Fin 16 → Fin 99 := ![0,1,17,40,31,42,16,7,8,9,10,11,12,13,14,15]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {0,1,10,2,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node107 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node108 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node109 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node110 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node111 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node125 (by decide +kernel)

def selector127 : Fin 16 → Fin 99 := ![22,1,17,40,31,33,16,7,8,9,10,11,12,13,14,42]

def test127 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 16 → Fin 99 := ![0,1,17,40,31,33,16,7,8,9,22,11,12,13,14,42]

def test128 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 16 → Fin 99 := ![0,22,17,40,31,33,16,7,8,9,10,11,12,13,14,42]

def test129 : PaidTree.Plan ledger 16 :=
  (.endCut face70)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 16 → Fin 99 := ![0,1,22,40,31,33,16,7,8,9,10,11,12,13,14,42]

def test130 : PaidTree.Plan ledger 16 :=
  (.endCut face71)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 16 → Fin 99 := ![0,1,17,40,31,33,16,7,22,9,10,11,12,13,14,42]

def test131 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 16 → Fin 99 := ![0,1,17,40,31,33,16,7,8,9,10,11,12,13,14,42]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {0,10,1,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node127 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node128 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node129 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node130 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node131 (by decide +kernel)

def selector133 : Fin 16 → Fin 99 := ![33,1,17,40,31,32,16,7,8,9,10,11,12,13,14,42]

def test133 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 16 → Fin 99 := ![0,1,17,40,31,32,16,7,8,9,33,11,12,13,14,42]

def test134 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 16 → Fin 99 := ![0,33,17,40,31,32,16,7,8,9,10,11,12,13,14,42]

def test135 : PaidTree.Plan ledger 16 :=
  (.endCut face70)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 16 → Fin 99 := ![0,1,17,40,31,32,16,7,33,9,10,11,12,13,14,42]

def test136 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
