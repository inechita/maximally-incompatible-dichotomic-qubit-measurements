import QubitMeasurements.Seven.TenJoint176Cut00
import QubitMeasurements.Seven.TenJoint176Cut01
import QubitMeasurements.Seven.TenJoint176Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 20 → Fin 61 := ![0,1,2,3,4,5,6,7,8,9,20,23,12,13,14,15,16,17,18,19]

def test0 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 20 → Fin 61 := ![0,1,23,3,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

def test1 : PaidTree.Plan ledger 20 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 20 → Fin 61 := ![0,1,2,23,4,5,6,7,8,9,20,25,12,13,14,15,16,17,18,19]

def test2 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 20 → Fin 61 := ![0,1,25,23,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

def test3 : PaidTree.Plan ledger 20 :=
  (.endCut face1)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 20 → Fin 61 := ![0,25,2,23,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

def test4 : PaidTree.Plan ledger 20 :=
  (.endCut face4)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 20 → Fin 61 := ![0,1,2,23,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {11,2,1}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node2 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node3 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node4 (by decide +kernel)

def selector6 : Fin 20 → Fin 61 := ![0,1,2,3,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {11,2,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 23) node0 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node1 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node5 (by decide +kernel)

def selector7 : Fin 20 → Fin 61 := ![0,1,2,3,20,5,6,7,8,9,10,24,12,13,14,15,16,17,18,19]

def test7 : PaidTree.Plan ledger 20 :=
  (.endCut face105)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 20 → Fin 61 := ![0,1,24,3,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test8 : PaidTree.Plan ledger 20 :=
  (.fork r3 13 7 (.fork r1 11 7 (.endCut face83) (.fork r0 11 4 (.endCut face83) (.endCut face69))) (.fork r2 10 4 (.endCut face8) (.endCut face69)))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 20 → Fin 61 := ![0,24,2,3,20,5,6,7,8,9,10,27,12,13,14,15,16,17,18,19]

def test9 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 20 → Fin 61 := ![0,24,2,3,20,27,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test10 : PaidTree.Plan ledger 20 :=
  (.endCut face111)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 20 → Fin 61 := ![0,24,27,3,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test11 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 20 → Fin 61 := ![0,24,2,3,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node12 : Proves ledger selector12 := by
  refine divide (g := {11,5,2}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 27) node9 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node10 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node11 (by decide +kernel)

def selector13 : Fin 20 → Fin 61 := ![0,1,2,24,20,5,6,7,8,9,10,26,12,13,14,15,16,17,18,19]

def test13 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 20 → Fin 61 := ![0,1,26,24,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test14 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 20 → Fin 61 := ![26,1,2,24,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test15 : PaidTree.Plan ledger 20 :=
  (.endCut face14)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 20 → Fin 61 := ![0,1,2,24,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node16 : Proves ledger selector16 := by
  refine divide (g := {11,2,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 26) node13 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node14 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node15 (by decide +kernel)

def selector17 : Fin 20 → Fin 61 := ![0,1,2,3,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {11,2,1,3}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 24) node7 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node8 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node12 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node16 (by decide +kernel)

def selector18 : Fin 20 → Fin 61 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test18 : PaidTree.Plan ledger 20 :=
  (.fork r4 10 4 (.proved selector6 node6) (.proved selector17 node17))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 20 → Fin 61 := ![0,1,2,31,30,5,6,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test19 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 20 → Fin 61 := ![0,1,2,3,30,5,6,7,8,9,10,31,12,13,14,15,16,17,18,19]

def test20 : PaidTree.Plan ledger 20 :=
  (.endCut face16)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 20 → Fin 61 := ![0,1,2,3,30,31,6,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test21 : PaidTree.Plan ledger 20 :=
  (.endCut face17)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 20 → Fin 61 := ![31,1,2,3,30,5,6,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test22 : PaidTree.Plan ledger 20 :=
  (.endCut face18)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 20 → Fin 61 := ![0,31,2,3,30,5,6,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test23 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 20 → Fin 61 := ![0,1,2,3,30,5,6,7,8,9,10,20,12,13,14,15,16,17,18,19]

theorem node24 : Proves ledger selector24 := by
  refine divide (g := {3,11,5,0,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node19 (by decide +kernel)
  · exact take_child (i := 11) (t := 31) node20 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node21 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node22 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node23 (by decide +kernel)

def selector25 : Fin 20 → Fin 61 := ![0,1,20,3,30,31,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test25 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 20 → Fin 61 := ![31,1,20,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test26 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 20 → Fin 61 := ![0,1,31,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test27 : PaidTree.Plan ledger 20 :=
  (.fork r5 2 4 (.endCut face43) (.endCut face69))

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 20 → Fin 61 := ![0,31,20,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test28 : PaidTree.Plan ledger 20 :=
  (.fork r5 1 4 (.endCut face24) (.endCut face42))

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 20 → Fin 61 := ![0,1,20,31,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test29 : PaidTree.Plan ledger 20 :=
  (.fork r5 3 4 (.endCut face26) (.endCut face47))

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 20 → Fin 61 := ![0,1,20,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node30 : Proves ledger selector30 := by
  refine divide (g := {5,0,2,1,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node25 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node26 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node27 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node28 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node29 (by decide +kernel)

def selector31 : Fin 20 → Fin 61 := ![0,1,2,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test31 : PaidTree.Plan ledger 20 :=
  (.fork r6 11 2 (.proved selector24 node24) (.proved selector30 node30))

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 20 → Fin 61 := ![0,1,25,3,30,4,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

def test32 : PaidTree.Plan ledger 20 :=
  (.endCut face91)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,6,7,8,9,20,25,12,13,14,15,16,17,18,19]

def test33 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 20 → Fin 61 := ![0,25,2,3,30,4,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

def test34 : PaidTree.Plan ledger 20 :=
  (.endCut face31)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,6,7,8,9,20,11,12,13,14,15,16,17,18,19]

theorem node35 : Proves ledger selector35 := by
  refine divide (g := {2,11,1}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 25) node32 (by decide +kernel)
  · exact take_child (i := 11) (t := 25) node33 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node34 (by decide +kernel)

def selector36 : Fin 20 → Fin 61 := ![0,1,25,3,30,20,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test36 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,6,7,8,9,10,25,12,13,14,15,16,17,18,19]

def test37 : PaidTree.Plan ledger 20 :=
  (.endCut face17)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 20 → Fin 61 := ![0,25,2,3,30,20,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test38 : PaidTree.Plan ledger 20 :=
  (.endCut face31)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node39 : Proves ledger selector39 := by
  refine divide (g := {2,11,1}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 25) node36 (by decide +kernel)
  · exact take_child (i := 11) (t := 25) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node38 (by decide +kernel)

def selector40 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test40 : PaidTree.Plan ledger 20 :=
  (.fork r4 10 5 (.proved selector35 node35) (.proved selector39 node39))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,7,8,9,23,20,12,13,14,15,16,17,18,19]

def test41 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 20 → Fin 61 := ![0,1,2,31,30,24,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test42 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 20 → Fin 61 := ![0,1,2,3,30,24,5,7,8,9,10,31,12,13,14,15,16,17,18,19]

def test43 : PaidTree.Plan ledger 20 :=
  (.endCut face16)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 20 → Fin 61 := ![0,1,2,3,30,24,31,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test44 : PaidTree.Plan ledger 20 :=
  (.endCut face17)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 20 → Fin 61 := ![31,1,2,3,30,24,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test45 : PaidTree.Plan ledger 20 :=
  (.endCut face18)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 20 → Fin 61 := ![0,31,2,3,30,24,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test46 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 20 → Fin 61 := ![0,1,2,3,30,24,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {3,11,6,0,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node42 (by decide +kernel)
  · exact take_child (i := 11) (t := 31) node43 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node44 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node45 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node46 (by decide +kernel)

def selector48 : Fin 20 → Fin 61 := ![0,1,2,3,30,23,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test48 : PaidTree.Plan ledger 20 :=
  (.fork r7 1 5 (.endCut face19) (.proved selector47 node47))

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 20 → Fin 61 := ![0,1,2,23,30,4,5,7,8,9,35,20,12,13,14,15,16,17,18,19]

def test49 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 20 → Fin 61 := ![0,1,2,23,30,35,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test50 : PaidTree.Plan ledger 20 :=
  (.fork r8 3 1 (.endCut face15) (.endCut face19))

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 20 → Fin 61 := ![0,1,2,35,30,4,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test51 : PaidTree.Plan ledger 20 :=
  (.endCut face33)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 20 → Fin 61 := ![0,35,2,23,30,4,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

def test52 : PaidTree.Plan ledger 20 :=
  (.endCut face34)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 20 → Fin 61 := ![0,1,2,23,30,4,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

theorem node53 : Proves ledger selector53 := by
  refine divide (g := {10,5,3,1}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 35) node49 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node50 (by decide +kernel)
  · exact take_child (i := 3) (t := 35) node51 (by decide +kernel)
  · exact take_child (i := 1) (t := 35) node52 (by decide +kernel)

def selector54 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,7,8,9,10,20,12,13,14,15,16,17,18,19]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {10,5,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 23) node41 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node48 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node53 (by decide +kernel)

def selector55 : Fin 20 → Fin 61 := ![0,37,20,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test55 : PaidTree.Plan ledger 20 :=
  (.endCut face35)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 20 → Fin 61 := ![37,1,20,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test56 : PaidTree.Plan ledger 20 :=
  (.endCut face36)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 20 → Fin 61 := ![0,1,20,37,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test57 : PaidTree.Plan ledger 20 :=
  (.endCut face37)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 20 → Fin 61 := ![0,31,37,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test58 : PaidTree.Plan ledger 20 :=
  (.endCut face35)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 20 → Fin 61 := ![31,1,37,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test59 : PaidTree.Plan ledger 20 :=
  (.endCut face36)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 20 → Fin 61 := ![0,1,37,3,30,4,5,7,8,9,31,11,12,13,14,15,16,17,18,19]

def test60 : PaidTree.Plan ledger 20 :=
  (.endCut face38)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 20 → Fin 61 := ![0,1,37,31,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

def test61 : PaidTree.Plan ledger 20 :=
  (.endCut face37)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 20 → Fin 61 := ![0,1,37,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

theorem node62 : Proves ledger selector62 := by
  refine divide (g := {1,0,10,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node58 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node59 (by decide +kernel)
  · exact take_child (i := 10) (t := 31) node60 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node61 (by decide +kernel)

def selector63 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,5,7,8,9,27,11,12,13,14,15,16,17,18,19]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {1,0,3,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 37) node55 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node56 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node57 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node62 (by decide +kernel)

def selector64 : Fin 20 → Fin 61 := ![31,1,20,3,30,41,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test64 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 20 → Fin 61 := ![0,1,20,3,30,41,31,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test65 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 20 → Fin 61 := ![0,31,20,3,30,41,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test66 : PaidTree.Plan ledger 20 :=
  (.fork r5 1 4 (.endCut face24) (.endCut face42))

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 20 → Fin 61 := ![0,1,31,3,30,41,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test67 : PaidTree.Plan ledger 20 :=
  (.fork r9 2 5 (.endCut face43) (.fork r5 2 4 (.endCut face43) (.endCut face69)))

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 20 → Fin 61 := ![0,1,20,31,30,41,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test68 : PaidTree.Plan ledger 20 :=
  (.fork r5 3 4 (.endCut face26) (.fork r10 3 13 (.endCut face47) (.endCut face47)))

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 20 → Fin 61 := ![0,1,20,3,30,41,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {0,6,1,2,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 31) node64 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node65 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node66 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node67 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node68 (by decide +kernel)

def selector70 : Fin 20 → Fin 61 := ![0,37,20,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test70 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 20 → Fin 61 := ![0,1,20,37,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test71 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 20 → Fin 61 := ![37,1,20,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test72 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 20 → Fin 61 := ![0,1,37,31,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test73 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 20 → Fin 61 := ![0,31,37,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test74 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 20 → Fin 61 := ![31,1,37,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test75 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 20 → Fin 61 := ![0,1,37,3,41,31,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

def test76 : PaidTree.Plan ledger 20 :=
  (.endCut face102)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 20 → Fin 61 := ![0,1,37,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

theorem node77 : Proves ledger selector77 := by
  refine divide (g := {3,1,0,5}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node73 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node74 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node75 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node76 (by decide +kernel)

def selector78 : Fin 20 → Fin 61 := ![0,1,20,3,41,27,5,7,8,9,43,47,12,13,14,15,16,17,18,19]

theorem node78 : Proves ledger selector78 := by
  refine divide (g := {1,3,0,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 37) node70 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node71 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node72 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node77 (by decide +kernel)

def selector79 : Fin 20 → Fin 61 := ![0,31,20,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test79 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 20 → Fin 61 := ![31,1,20,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test80 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 20 → Fin 61 := ![0,1,20,31,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test81 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 20 → Fin 61 := ![0,1,20,39,41,27,31,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test82 : PaidTree.Plan ledger 20 :=
  (.fork r12 3 10 (.endCut face47) (.endCut face57))

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 20 → Fin 61 := ![0,1,20,3,41,39,31,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test83 : PaidTree.Plan ledger 20 :=
  (.fork r13 5 4 (.endCut face40) (.fork r12 5 10 (.endCut face40) (.endCut face59)))

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 20 → Fin 61 := ![39,1,20,3,41,27,31,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test84 : PaidTree.Plan ledger 20 :=
  (.fork r14 0 7 (.endCut face21) (.endCut face61))

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 20 → Fin 61 := ![0,1,20,3,41,27,31,7,8,9,46,11,12,13,14,15,16,17,18,19]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {3,5,0}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 39) node82 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 39) node84 (by decide +kernel)

def selector86 : Fin 20 → Fin 61 := ![45,1,31,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test86 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 20 → Fin 61 := ![0,45,31,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test87 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 20 → Fin 61 := ![0,1,31,45,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test88 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 20 → Fin 61 := ![0,1,31,3,41,45,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

def test89 : PaidTree.Plan ledger 20 :=
  (.endCut face102)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 20 → Fin 61 := ![0,1,31,3,41,27,5,7,8,9,45,11,12,13,14,15,16,17,18,19]

def test90 : PaidTree.Plan ledger 20 :=
  (.endCut face63)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 20 → Fin 61 := ![0,1,31,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

theorem node91 : Proves ledger selector91 := by
  refine divide (g := {0,1,3,5,10}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node86 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node87 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node88 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node89 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node90 (by decide +kernel)

def selector92 : Fin 20 → Fin 61 := ![0,1,20,3,41,27,5,7,8,9,46,11,12,13,14,15,16,17,18,19]

theorem node92 : Proves ledger selector92 := by
  refine divide (g := {1,0,3,6,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node79 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node80 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node81 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node85 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node91 (by decide +kernel)

def selector93 : Fin 20 → Fin 61 := ![53,1,52,3,43,40,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test93 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 20 → Fin 61 := ![0,53,52,3,43,40,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test94 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 20 → Fin 61 := ![0,1,52,53,43,40,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test95 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 20 → Fin 61 := ![0,1,52,3,43,53,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test96 : PaidTree.Plan ledger 20 :=
  (.endCut face43)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 20 → Fin 61 := ![0,1,52,3,43,40,53,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test97 : PaidTree.Plan ledger 20 :=
  (.endCut face68)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 20 → Fin 61 := ![0,1,52,3,53,40,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test98 : PaidTree.Plan ledger 20 :=
  (.fork r17 2 11 (.endCut face69) (.fork r16 5 2 (.endCut face75) (.endCut face71)))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 20 → Fin 61 := ![0,1,52,3,43,40,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node99 : Proves ledger selector99 := by
  refine divide (g := {0,1,3,5,6,4}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 53) node93 (by decide +kernel)
  · exact take_child (i := 1) (t := 53) node94 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node95 (by decide +kernel)
  · exact take_child (i := 5) (t := 53) node96 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node97 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node98 (by decide +kernel)

def selector100 : Fin 20 → Fin 61 := ![45,1,52,3,43,27,5,7,8,9,10,40,12,13,14,15,16,17,18,19]

def test100 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 20 → Fin 61 := ![0,1,52,45,43,27,5,7,8,9,10,40,12,13,14,15,16,17,18,19]

def test101 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 20 → Fin 61 := ![0,45,52,3,43,27,5,7,8,9,10,40,12,13,14,15,16,17,18,19]

def test102 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 20 → Fin 61 := ![0,1,52,3,43,27,5,7,8,9,10,45,12,13,14,15,16,17,18,19]

def test103 : PaidTree.Plan ledger 20 :=
  (.endCut face105)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 20 → Fin 61 := ![0,1,52,3,45,27,5,7,8,9,10,40,12,13,14,15,16,17,18,19]

def test104 : PaidTree.Plan ledger 20 :=
  (.fork r18 11 10 (.endCut face73) (.endCut face74))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 20 → Fin 61 := ![0,1,52,3,43,27,5,7,8,9,10,40,12,13,14,15,16,17,18,19]

theorem node105 : Proves ledger selector105 := by
  refine divide (g := {0,3,1,11,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node100 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node101 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node102 (by decide +kernel)
  · exact take_child (i := 11) (t := 45) node103 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node104 (by decide +kernel)

def selector106 : Fin 20 → Fin 61 := ![0,1,52,3,43,27,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test106 : PaidTree.Plan ledger 20 :=
  (.fork r19 5 11 (.proved selector99 node99) (.proved selector105 node105))

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 20 → Fin 61 := ![52,1,20,3,43,27,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test107 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 20 → Fin 61 := ![0,57,20,3,48,56,5,21,8,9,10,29,12,22,14,15,16,17,18,19]

def test108 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 20 → Fin 61 := ![0,1,20,57,48,56,5,21,8,9,10,29,12,22,14,15,16,17,18,19]

def test109 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 20 → Fin 61 := ![0,1,20,3,48,56,57,21,8,9,10,29,12,22,14,15,16,17,18,19]

def test110 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 20 → Fin 61 := ![0,1,20,3,48,56,5,21,8,9,10,57,12,22,14,15,16,17,18,19]

def test111 : PaidTree.Plan ledger 20 :=
  (.endCut face83)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 20 → Fin 61 := ![0,1,20,3,48,56,5,21,8,9,10,29,12,22,14,15,16,17,18,19]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {1,3,6,11}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 57) node108 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node109 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node110 (by decide +kernel)
  · exact take_child (i := 11) (t := 57) node111 (by decide +kernel)

def selector113 : Fin 20 → Fin 61 := ![0,1,20,3,52,27,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test113 : PaidTree.Plan ledger 20 :=
  (.fork r24 11 4 (.endCut face75) (.fork r23 5 13 (.fork r3 13 7 (.fork r1 11 7 (.endCut face83) (.fork r0 11 2 (.proved selector112 node112) (.endCut face69))) (.fork r22 1 16 (.endCut face42) (.fork r21 10 13 (.endCut face81) (.fork r20 2 11 (.endCut face69) (.endCut face83))))) (.fork r0 11 2 (.endCut face83) (.fork r19 5 11 (.endCut face69) (.endCut face83)))))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 20 → Fin 61 := ![0,1,20,3,43,27,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {2,0,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 52) node106 (by decide +kernel)
  · exact take_child (i := 0) (t := 52) node107 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node113 (by decide +kernel)

def selector115 : Fin 20 → Fin 61 := ![0,1,20,3,30,27,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test115 : PaidTree.Plan ledger 20 :=
  (.fork r26 5 4 (.proved selector69 node69) (.fork r25 10 4 (.fork r15 11 10 (.fork r11 0 11 (.endCut face21) (.proved selector78 node78)) (.proved selector92 node92)) (.proved selector114 node114)))

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 20 → Fin 61 := ![0,1,20,34,30,4,27,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test116 : PaidTree.Plan ledger 20 :=
  (.fork r29 3 5 (.fork r27 10 3 (.endCut face37) (.endCut face112)) (.fork r28 3 4 (.endCut face86) (.endCut face47)))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 20 → Fin 61 := ![0,34,20,3,30,4,27,7,8,9,36,11,12,13,14,15,16,17,18,19]

def test117 : PaidTree.Plan ledger 20 :=
  (.endCut face35)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 20 → Fin 61 := ![0,34,20,3,30,36,27,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test118 : PaidTree.Plan ledger 20 :=
  (.fork r28 1 4 (.endCut face111) (.endCut face42))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 20 → Fin 61 := ![0,36,20,3,30,4,27,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test119 : PaidTree.Plan ledger 20 :=
  (.endCut face111)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 20 → Fin 61 := ![0,34,20,3,30,4,27,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node120 : Proves ledger selector120 := by
  refine divide (g := {10,5,1}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 36) node117 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node118 (by decide +kernel)
  · exact take_child (i := 1) (t := 36) node119 (by decide +kernel)

def selector121 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,34,7,8,9,26,11,12,13,14,15,16,17,18,19]

def test121 : PaidTree.Plan ledger 20 :=
  (.endCut face91)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 20 → Fin 61 := ![0,1,20,3,30,26,34,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test122 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 20 → Fin 61 := ![26,1,20,3,30,4,34,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test123 : PaidTree.Plan ledger 20 :=
  (.endCut face92)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,34,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node124 : Proves ledger selector124 := by
  refine divide (g := {10,5,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 26) node121 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node122 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node123 (by decide +kernel)

def selector125 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,27,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node125 : Proves ledger selector125 := by
  refine divide (g := {3,1,6}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 34) node116 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node120 (by decide +kernel)
  · exact take_child (i := 6) (t := 34) node124 (by decide +kernel)

def selector126 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {10,5,6}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 27) node63 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node115 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node125 (by decide +kernel)

def selector127 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

def test127 : PaidTree.Plan ledger 20 :=
  (.fork r6 11 2 (.proved selector54 node54) (.proved selector126 node126))

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 20 → Fin 61 := ![0,31,20,3,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test128 : PaidTree.Plan ledger 20 :=
  (.endCut face35)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 20 → Fin 61 := ![0,1,31,3,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test129 : PaidTree.Plan ledger 20 :=
  (.endCut face38)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 20 → Fin 61 := ![31,1,20,3,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test130 : PaidTree.Plan ledger 20 :=
  (.endCut face36)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,31,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test131 : PaidTree.Plan ledger 20 :=
  (.endCut face91)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 20 → Fin 61 := ![0,1,20,31,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test132 : PaidTree.Plan ledger 20 :=
  (.endCut face37)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
