import QubitMeasurements.Seven.TenJoint162Cut00
import QubitMeasurements.Seven.TenJoint162Cut01
import QubitMeasurements.Seven.TenJoint162Cut02
import QubitMeasurements.Seven.TenJoint162Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 19 → Fin 89 := ![0,29,2,3,4,5,6,7,19,26,10,11,12,13,14,15,16,17,18]

def test0 : PaidTree.Plan ledger 19 :=
  (.endCut face105)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 19 → Fin 89 := ![0,33,29,3,4,5,6,7,19,26,10,11,12,13,14,15,16,17,18]

def test1 : PaidTree.Plan ledger 19 :=
  (.endCut face105)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 19 → Fin 89 := ![0,1,29,3,4,33,6,7,19,26,10,11,12,13,14,15,16,17,18]

def test2 : PaidTree.Plan ledger 19 :=
  (.endCut face1)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 19 → Fin 89 := ![0,1,29,3,4,5,6,33,19,26,10,11,12,13,14,15,16,17,18]

def test3 : PaidTree.Plan ledger 19 :=
  (.endCut face2)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 19 → Fin 89 := ![0,1,29,3,4,5,6,7,19,26,10,11,12,13,14,15,16,17,18]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {1,5,7}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 33) node1 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node2 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node3 (by decide +kernel)

def selector5 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,29,19,26,10,11,12,13,14,15,16,17,18]

def test5 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 2 (.endCut face8) (.endCut face2))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,7,19,26,10,11,12,13,14,15,16,17,18]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {1,2,7}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 29) node0 (by decide +kernel)
  · exact take_child (i := 2) (t := 29) node4 (by decide +kernel)
  · exact take_child (i := 7) (t := 29) node5 (by decide +kernel)

def selector7 : Fin 19 → Fin 89 := ![0,33,26,3,4,5,6,7,19,20,10,11,12,13,14,15,16,17,18]

def test7 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 19 → Fin 89 := ![0,1,26,3,4,33,6,7,19,20,10,11,12,13,14,15,16,17,18]

def test8 : PaidTree.Plan ledger 19 :=
  (.endCut face1)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 19 → Fin 89 := ![0,1,26,3,4,5,6,33,19,20,10,11,12,13,14,15,16,17,18]

def test9 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 19 → Fin 89 := ![0,1,26,3,4,5,6,7,19,20,10,11,12,13,14,15,16,17,18]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {1,5,7}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 33) node7 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node8 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node9 (by decide +kernel)

def selector11 : Fin 19 → Fin 89 := ![0,29,2,3,4,26,6,7,19,20,10,11,12,13,14,15,16,17,18]

def test11 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 19 → Fin 89 := ![0,1,29,3,4,26,6,7,19,20,10,11,12,13,14,15,16,17,18]

def test12 : PaidTree.Plan ledger 19 :=
  (.endCut face1)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 19 → Fin 89 := ![0,1,2,3,4,26,6,29,19,20,10,11,12,13,14,15,16,17,18]

def test13 : PaidTree.Plan ledger 19 :=
  (.fork r1 10 9 (.endCut face62) (.fork r0 17 2 (.endCut face8) (.endCut face62)))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 19 → Fin 89 := ![0,1,2,3,4,26,6,7,19,20,10,11,12,13,14,15,16,17,18]

theorem node14 : Proves ledger selector14 := by
  refine divide (g := {1,2,7}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 29) node11 (by decide +kernel)
  · exact take_child (i := 2) (t := 29) node12 (by decide +kernel)
  · exact take_child (i := 7) (t := 29) node13 (by decide +kernel)

def selector15 : Fin 19 → Fin 89 := ![0,33,2,3,4,5,26,7,19,20,10,11,12,13,14,15,16,17,18]

def test15 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 19 → Fin 89 := ![0,1,2,3,4,33,26,7,19,20,10,11,12,13,14,15,16,17,18]

def test16 : PaidTree.Plan ledger 19 :=
  (.endCut face10)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,26,33,19,20,10,11,12,13,14,15,16,17,18]

def test17 : PaidTree.Plan ledger 19 :=
  (.endCut face11)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,26,7,19,20,10,11,12,13,14,15,16,17,18]

theorem node18 : Proves ledger selector18 := by
  refine divide (g := {1,5,7}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 33) node15 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node16 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node17 (by decide +kernel)

def selector19 : Fin 19 → Fin 89 := ![0,1,21,3,4,5,6,26,19,20,24,11,12,13,14,15,16,17,18]

def test19 : PaidTree.Plan ledger 19 :=
  (.fork r2 2 0 (.endCut face63) (.endCut face63))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 19 → Fin 89 := ![0,1,2,3,4,21,6,26,19,20,24,11,12,13,14,15,16,17,18]

def test20 : PaidTree.Plan ledger 19 :=
  (.endCut face62)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,21,26,19,20,24,11,12,13,14,15,16,17,18]

def test21 : PaidTree.Plan ledger 19 :=
  (.endCut face13)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 19 → Fin 89 := ![0,1,2,21,4,5,6,26,19,20,24,11,12,13,14,15,16,17,18]

def test22 : PaidTree.Plan ledger 19 :=
  (.fork r2 3 0 (.endCut face61) (.endCut face61))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,26,19,21,24,11,12,13,14,15,16,17,18]

def test23 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 2 (.endCut face8) (.fork r2 9 0 (.endCut face63) (.endCut face63)))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,26,19,20,24,11,12,13,14,15,16,17,18]

theorem node24 : Proves ledger selector24 := by
  refine divide (g := {2,5,6,3,9}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node19 (by decide +kernel)
  · exact take_child (i := 5) (t := 21) node20 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node21 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node22 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node23 (by decide +kernel)

def selector25 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,26,19,20,10,11,12,13,14,15,16,17,18]

def test25 : PaidTree.Plan ledger 19 :=
  (.fork r1 10 9 (.proved selector24 node24) (.fork r0 17 2 (.endCut face8) (.endCut face63)))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,7,19,20,10,11,12,13,14,15,16,17,18]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {9,2,5,6,7}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 26) node6 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node10 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node14 (by decide +kernel)
  · exact take_child (i := 6) (t := 26) node18 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node25 (by decide +kernel)

def selector27 : Fin 19 → Fin 89 := ![19,1,2,3,4,5,6,31,8,20,10,11,12,13,14,15,16,17,18]

def test27 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 19 → Fin 89 := ![19,31,2,3,4,38,6,7,8,20,10,11,12,13,14,15,16,17,18]

def test28 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 19 → Fin 89 := ![19,31,2,3,4,5,6,7,8,38,10,11,12,13,14,15,16,17,18]

def test29 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 19 → Fin 89 := ![19,31,38,3,4,5,6,7,8,20,10,11,12,13,14,15,16,17,18]

def test30 : PaidTree.Plan ledger 19 :=
  (.endCut face17)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 19 → Fin 89 := ![19,31,2,3,4,5,6,38,8,20,10,11,12,13,14,15,16,17,18]

def test31 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 19 → Fin 89 := ![19,31,2,3,4,5,6,7,8,20,10,11,12,13,14,15,16,17,18]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {5,9,2,7}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 38) node28 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node29 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node30 (by decide +kernel)
  · exact take_child (i := 7) (t := 38) node31 (by decide +kernel)

def selector33 : Fin 19 → Fin 89 := ![19,29,2,3,4,5,6,7,8,31,10,11,12,13,14,15,16,17,18]

def test33 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 19 → Fin 89 := ![19,1,2,3,4,5,6,29,8,31,10,11,12,13,14,15,16,17,18]

def test34 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 19 → Fin 89 := ![19,1,29,3,4,5,6,7,8,31,10,11,12,13,14,15,16,17,18]

def test35 : PaidTree.Plan ledger 19 :=
  (.endCut face18)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 19 → Fin 89 := ![19,1,2,3,4,5,6,7,8,31,10,11,12,13,14,15,16,17,18]

theorem node36 : Proves ledger selector36 := by
  refine divide (g := {1,7,2}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 29) node33 (by decide +kernel)
  · exact take_child (i := 7) (t := 29) node34 (by decide +kernel)
  · exact take_child (i := 2) (t := 29) node35 (by decide +kernel)

def selector37 : Fin 19 → Fin 89 := ![19,1,2,3,4,31,6,29,8,20,10,11,12,13,14,15,16,17,18]

def test37 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 19 → Fin 89 := ![19,29,2,3,4,31,6,7,8,20,10,11,12,13,14,15,16,17,18]

def test38 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 19 → Fin 89 := ![19,1,29,3,4,31,6,7,8,20,10,11,12,13,14,15,16,17,18]

def test39 : PaidTree.Plan ledger 19 :=
  (.endCut face1)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 19 → Fin 89 := ![19,1,2,3,4,31,6,7,8,20,10,11,12,13,14,15,16,17,18]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {7,1,2}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 29) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 29) node38 (by decide +kernel)
  · exact take_child (i := 2) (t := 29) node39 (by decide +kernel)

def selector41 : Fin 19 → Fin 89 := ![19,1,2,3,4,5,6,7,8,20,10,11,12,13,14,15,16,17,18]

theorem node41 : Proves ledger selector41 := by
  refine divide (g := {7,1,9,5}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node27 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node32 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node36 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node40 (by decide +kernel)

def selector42 : Fin 19 → Fin 89 := ![0,20,2,3,4,5,21,7,19,9,10,11,12,13,14,15,16,17,18]

def test42 : PaidTree.Plan ledger 19 :=
  (.fork r2 6 0 (.endCut face20) (.fork r4 6 0 (.endCut face20) (.endCut face107)))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 19 → Fin 89 := ![0,20,2,3,4,21,6,7,19,9,10,11,12,13,14,15,16,17,18]

def test43 : PaidTree.Plan ledger 19 :=
  (.endCut face6)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 19 → Fin 89 := ![0,20,2,21,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

def test44 : PaidTree.Plan ledger 19 :=
  (.fork r8 10 3 (.fork r7 10 0 (.fork r5 7 3 (.endCut face22) (.endCut face26)) (.fork r6 10 7 (.endCut face108) (.endCut face108))) (.fork r7 3 0 (.endCut face26) (.endCut face108)))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 19 → Fin 89 := ![0,20,21,3,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

def test45 : PaidTree.Plan ledger 19 :=
  (.fork r5 7 2 (.fork r2 2 0 (.endCut face28) (.endCut face29)) (.endCut face28))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 19 → Fin 89 := ![0,21,2,3,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

def test46 : PaidTree.Plan ledger 19 :=
  (.fork r2 1 0 (.endCut face105) (.fork r10 9 1 (.endCut face16) (.fork r9 10 1 (.endCut face31) (.endCut face32))))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 19 → Fin 89 := ![0,20,2,3,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {6,5,3,2,1}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 21) node42 (by decide +kernel)
  · exact take_child (i := 5) (t := 21) node43 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node44 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node45 (by decide +kernel)
  · exact take_child (i := 1) (t := 21) node46 (by decide +kernel)

def selector48 : Fin 19 → Fin 89 := ![19,20,2,3,4,27,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test48 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 19 → Fin 89 := ![19,20,2,3,4,5,27,7,8,9,10,11,12,13,14,15,16,17,18]

def test49 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 19 → Fin 89 := ![19,20,2,27,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test50 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 19 → Fin 89 := ![19,27,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test51 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 19 → Fin 89 := ![19,20,27,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test52 : PaidTree.Plan ledger 19 :=
  (.fork r11 12 1 (.endCut face34) (.endCut face33))

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 19 → Fin 89 := ![19,20,2,3,4,5,6,7,8,9,27,11,12,13,14,15,16,17,18]

def test53 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 19 → Fin 89 := ![27,26,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test54 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 19 → Fin 89 := ![27,20,26,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test55 : PaidTree.Plan ledger 19 :=
  (.fork r11 12 1 (.endCut face34) (.endCut face33))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 19 → Fin 89 := ![27,20,2,3,4,26,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test56 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 19 → Fin 89 := ![27,20,2,3,4,5,26,7,8,9,10,11,12,13,14,15,16,17,18]

def test57 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 19 → Fin 89 := ![27,20,2,3,4,5,6,26,8,9,10,11,12,13,14,15,16,17,18]

def test58 : PaidTree.Plan ledger 19 :=
  (.fork r11 12 1 (.endCut face36) (.endCut face33))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 19 → Fin 89 := ![27,20,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

theorem node59 : Proves ledger selector59 := by
  refine divide (g := {1,2,5,6,7}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 26) node54 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node55 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node56 (by decide +kernel)
  · exact take_child (i := 6) (t := 26) node57 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node58 (by decide +kernel)

def selector60 : Fin 19 → Fin 89 := ![19,20,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {5,6,3,1,2,10,0}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 27) node48 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node49 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node50 (by decide +kernel)
  · exact take_child (i := 1) (t := 27) node51 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node52 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node53 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node59 (by decide +kernel)

def selector61 : Fin 19 → Fin 89 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test61 : PaidTree.Plan ledger 19 :=
  (.fork r12 9 1 (.fork r3 8 0 (.proved selector26 node26) (.proved selector41 node41)) (.fork r3 8 0 (.proved selector47 node47) (.proved selector60 node60)))

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 19 → Fin 89 := ![47,1,2,3,4,5,6,19,8,20,41,11,12,13,14,15,16,17,18]

def test62 : PaidTree.Plan ledger 19 :=
  (.fork r13 12 1 (.endCut face37) (.endCut face35))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 19 → Fin 89 := ![41,1,2,3,4,5,6,19,8,20,10,11,12,13,14,15,16,17,18]

def test63 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 19 → Fin 89 := ![47,1,2,41,4,5,6,19,8,20,40,11,12,13,14,15,16,17,18]

def test64 : PaidTree.Plan ledger 19 :=
  (.endCut face38)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 19 → Fin 89 := ![40,1,2,41,4,5,6,19,8,20,10,11,12,13,14,15,16,17,18]

def test65 : PaidTree.Plan ledger 19 :=
  (.endCut face12)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 19 → Fin 89 := ![47,1,40,41,4,5,6,19,8,20,10,11,12,13,14,15,16,17,18]

def test66 : PaidTree.Plan ledger 19 :=
  (.endCut face42)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 19 → Fin 89 := ![47,1,2,41,4,5,6,19,8,20,10,11,12,13,14,15,16,17,18]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {10,0,2}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 40) node64 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node65 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node66 (by decide +kernel)

def selector68 : Fin 19 → Fin 89 := ![47,1,2,3,4,5,6,19,8,20,10,11,12,13,14,15,16,17,18]

theorem node68 : Proves ledger selector68 := by
  refine divide (g := {10,0,3}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 41) node62 (by decide +kernel)
  · exact take_child (i := 0) (t := 41) node63 (by decide +kernel)
  · exact take_child (i := 3) (t := 41) node67 (by decide +kernel)

def selector69 : Fin 19 → Fin 89 := ![47,20,2,3,4,5,6,19,8,9,41,11,12,13,14,15,16,17,18]

def test69 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 19 → Fin 89 := ![41,20,2,3,4,42,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test70 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 19 → Fin 89 := ![41,20,2,3,4,5,42,19,8,9,10,11,12,13,14,15,16,17,18]

def test71 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 19 → Fin 89 := ![41,20,42,3,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test72 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 19 → Fin 89 := ![41,20,2,3,4,5,6,19,8,9,42,11,12,13,14,15,16,17,18]

def test73 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 19 → Fin 89 := ![41,20,2,3,4,5,6,42,8,9,10,11,12,13,14,15,16,17,18]

def test74 : PaidTree.Plan ledger 19 :=
  (.fork r14 12 0 (.endCut face36) (.fork r11 12 1 (.endCut face36) (.endCut face33)))

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 19 → Fin 89 := ![45,20,2,42,4,49,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test75 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 19 → Fin 89 := ![49,20,2,42,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test76 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 19 → Fin 89 := ![45,20,2,42,4,5,6,49,8,9,10,11,12,13,14,15,16,17,18]

def test77 : PaidTree.Plan ledger 19 :=
  (.fork r15 16 2 (.endCut face108) (.endCut face108))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 19 → Fin 89 := ![45,20,2,42,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node78 : Proves ledger selector78 := by
  refine divide (g := {5,0,7}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 49) node75 (by decide +kernel)
  · exact take_child (i := 0) (t := 49) node76 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node77 (by decide +kernel)

def selector79 : Fin 19 → Fin 89 := ![41,20,2,42,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test79 : PaidTree.Plan ledger 19 :=
  (.fork r16 2 0 (.endCut face29) (.proved selector78 node78))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 19 → Fin 89 := ![41,20,2,3,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node80 : Proves ledger selector80 := by
  refine divide (g := {5,6,2,10,7,3}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 42) node70 (by decide +kernel)
  · exact take_child (i := 6) (t := 42) node71 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node72 (by decide +kernel)
  · exact take_child (i := 10) (t := 42) node73 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node74 (by decide +kernel)
  · exact take_child (i := 3) (t := 42) node79 (by decide +kernel)

def selector81 : Fin 19 → Fin 89 := ![47,20,2,45,4,5,6,19,8,9,39,11,12,13,14,15,16,17,18]

def test81 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 19 → Fin 89 := ![47,20,2,45,4,39,6,19,8,9,40,11,12,13,14,15,16,17,18]

def test82 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 19 → Fin 89 := ![40,20,2,45,4,39,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test83 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 19 → Fin 89 := ![47,20,40,45,4,39,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test84 : PaidTree.Plan ledger 19 :=
  (.endCut face42)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 19 → Fin 89 := ![47,20,2,45,4,39,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {10,0,2}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 40) node82 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node83 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node84 (by decide +kernel)

def selector86 : Fin 19 → Fin 89 := ![39,20,2,45,4,49,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test86 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 19 → Fin 89 := ![39,20,2,49,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test87 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 19 → Fin 89 := ![39,20,2,45,4,5,6,49,8,9,10,11,12,13,14,15,16,17,18]

def test88 : PaidTree.Plan ledger 19 :=
  (.fork r15 16 2 (.endCut face108) (.endCut face108))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 19 → Fin 89 := ![39,20,2,45,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node89 : Proves ledger selector89 := by
  refine divide (g := {5,3,7}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 49) node86 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node87 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node88 (by decide +kernel)

def selector90 : Fin 19 → Fin 89 := ![47,20,2,45,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node90 : Proves ledger selector90 := by
  refine divide (g := {10,5,0}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 39) node81 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node85 (by decide +kernel)
  · exact take_child (i := 0) (t := 39) node89 (by decide +kernel)

def selector91 : Fin 19 → Fin 89 := ![47,20,2,41,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

def test91 : PaidTree.Plan ledger 19 :=
  (.fork r17 3 2 (.proved selector90 node90) (.endCut face42))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 19 → Fin 89 := ![47,20,2,3,4,5,6,19,8,9,10,11,12,13,14,15,16,17,18]

theorem node92 : Proves ledger selector92 := by
  refine divide (g := {10,0,3}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 41) node69 (by decide +kernel)
  · exact take_child (i := 0) (t := 41) node80 (by decide +kernel)
  · exact take_child (i := 3) (t := 41) node91 (by decide +kernel)

def selector93 : Fin 19 → Fin 89 := ![20,19,43,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test93 : PaidTree.Plan ledger 19 :=
  (.endCut face34)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 19 → Fin 89 := ![20,19,2,3,4,43,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test94 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 19 → Fin 89 := ![20,19,2,3,4,5,43,7,8,9,10,11,30,13,14,15,16,17,18]

def test95 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 19 → Fin 89 := ![43,19,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test96 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 19 → Fin 89 := ![20,43,2,3,4,25,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test97 : PaidTree.Plan ledger 19 :=
  (.endCut face15)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 19 → Fin 89 := ![25,43,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test98 : PaidTree.Plan ledger 19 :=
  (.endCut face33)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 19 → Fin 89 := ![20,43,2,3,4,5,25,7,8,9,10,11,30,13,14,15,16,17,18]

def test99 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 19 → Fin 89 := ![20,43,25,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test100 : PaidTree.Plan ledger 19 :=
  (.endCut face34)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 19 → Fin 89 := ![20,43,2,25,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

def test101 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 19 → Fin 89 := ![20,43,2,3,4,5,6,25,8,9,10,11,30,13,14,15,16,17,18]

def test102 : PaidTree.Plan ledger 19 :=
  (.endCut face36)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 19 → Fin 89 := ![20,43,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {5,0,6,2,3,7}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node97 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node98 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node99 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node100 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node101 (by decide +kernel)
  · exact take_child (i := 7) (t := 25) node102 (by decide +kernel)

def selector104 : Fin 19 → Fin 89 := ![20,19,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {2,5,6,0,1}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 43) node93 (by decide +kernel)
  · exact take_child (i := 5) (t := 43) node94 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node95 (by decide +kernel)
  · exact take_child (i := 0) (t := 43) node96 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node103 (by decide +kernel)

def selector105 : Fin 19 → Fin 89 := ![47,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test105 : PaidTree.Plan ledger 19 :=
  (.fork r19 7 1 (.fork r12 9 1 (.proved selector68 node68) (.proved selector92 node92)) (.fork r18 10 0 (.endCut face35) (.fork r11 12 0 (.proved selector104 node104) (.endCut face33))))

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 19 → Fin 89 := ![47,0,50,2,4,5,6,7,19,9,20,11,12,13,14,15,16,17,18]

def test106 : PaidTree.Plan ledger 19 :=
  (.endCut face23)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 19 → Fin 89 := ![47,0,1,2,4,5,6,7,19,50,20,11,12,13,14,15,16,17,18]

def test107 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 19 → Fin 89 := ![47,0,1,2,4,5,6,50,19,39,20,11,12,13,14,15,16,17,18]

def test108 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 19 → Fin 89 := ![47,0,39,2,4,5,6,50,19,9,20,11,12,13,14,15,16,17,18]

def test109 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 19 → Fin 89 := ![47,0,1,2,4,39,6,50,19,9,20,11,12,13,14,15,16,17,18]

def test110 : PaidTree.Plan ledger 19 :=
  (.endCut face44)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 19 → Fin 89 := ![47,0,1,2,4,5,6,50,19,9,20,11,12,13,14,15,16,17,18]

theorem node111 : Proves ledger selector111 := by
  refine divide (g := {9,2,5}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 39) node108 (by decide +kernel)
  · exact take_child (i := 2) (t := 39) node109 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node110 (by decide +kernel)

def selector112 : Fin 19 → Fin 89 := ![47,0,1,2,4,5,6,7,19,9,20,11,12,13,14,15,16,17,18]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node106 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node107 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node111 (by decide +kernel)

def selector113 : Fin 19 → Fin 89 := ![20,0,50,2,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

def test113 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 19 → Fin 89 := ![20,0,1,2,4,5,6,7,19,50,10,11,12,13,14,15,16,17,18]

def test114 : PaidTree.Plan ledger 19 :=
  (.endCut face45)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 19 → Fin 89 := ![20,0,39,2,4,5,6,50,19,9,10,11,12,13,14,15,16,17,18]

def test115 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 19 → Fin 89 := ![20,0,1,2,4,5,6,50,19,39,10,11,12,13,14,15,16,17,18]

def test116 : PaidTree.Plan ledger 19 :=
  (.endCut face45)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 19 → Fin 89 := ![20,0,1,2,4,39,6,50,19,9,10,11,12,13,14,15,16,17,18]

def test117 : PaidTree.Plan ledger 19 :=
  (.endCut face44)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 19 → Fin 89 := ![20,0,1,2,4,5,6,50,19,9,10,11,12,13,14,15,16,17,18]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {2,9,5}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node115 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node116 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node117 (by decide +kernel)

def selector119 : Fin 19 → Fin 89 := ![20,0,1,2,4,5,6,7,19,9,10,11,12,13,14,15,16,17,18]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node113 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node114 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node118 (by decide +kernel)

def selector120 : Fin 19 → Fin 89 := ![47,19,50,2,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18]

def test120 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 19 → Fin 89 := ![47,19,1,2,4,5,6,50,8,9,20,11,12,13,14,15,16,17,18]

def test121 : PaidTree.Plan ledger 19 :=
  (.endCut face46)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 19 → Fin 89 := ![47,19,1,2,4,5,6,7,8,50,20,11,12,13,14,15,16,17,18]

def test122 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 19 → Fin 89 := ![47,19,1,2,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18]

theorem node123 : Proves ledger selector123 := by
  refine divide (g := {2,7,9}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node120 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node121 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node122 (by decide +kernel)

def selector124 : Fin 19 → Fin 89 := ![20,19,50,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test124 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 19 → Fin 89 := ![20,19,40,2,4,5,6,50,8,9,10,11,12,13,14,15,16,17,18]

def test125 : PaidTree.Plan ledger 19 :=
  (.endCut face108)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 19 → Fin 89 := ![20,19,1,2,4,5,6,50,8,40,10,11,12,13,14,15,16,17,18]

def test126 : PaidTree.Plan ledger 19 :=
  (.endCut face45)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 19 → Fin 89 := ![20,19,1,40,4,5,6,50,8,9,10,11,12,13,14,15,16,17,18]

def test127 : PaidTree.Plan ledger 19 :=
  (.endCut face42)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 19 → Fin 89 := ![20,19,1,2,4,5,6,50,8,9,10,11,12,13,14,15,16,17,18]

theorem node128 : Proves ledger selector128 := by
  refine divide (g := {2,9,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node125 (by decide +kernel)
  · exact take_child (i := 9) (t := 40) node126 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node127 (by decide +kernel)

def selector129 : Fin 19 → Fin 89 := ![20,19,1,2,4,5,6,7,8,50,10,11,12,13,14,15,16,17,18]

def test129 : PaidTree.Plan ledger 19 :=
  (.endCut face45)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 19 → Fin 89 := ![20,19,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

theorem node130 : Proves ledger selector130 := by
  refine divide (g := {2,7,9}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node124 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node128 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node129 (by decide +kernel)

def selector131 : Fin 19 → Fin 89 := ![47,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def test131 : PaidTree.Plan ledger 19 :=
  (.fork r3 8 1 (.fork r18 10 0 (.proved selector112 node112) (.proved selector119 node119)) (.fork r18 10 0 (.proved selector123 node123) (.proved selector130 node130)))

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 19 → Fin 89 := ![47,0,50,2,3,4,5,7,19,9,20,11,12,13,14,15,16,17,18]

def test132 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 19 → Fin 89 := ![47,0,33,2,3,4,5,7,19,50,20,11,12,13,14,15,16,17,18]

def test133 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,33,19,50,20,11,12,13,14,15,16,17,18]

def test134 : PaidTree.Plan ledger 19 :=
  (.endCut face48)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,33,7,19,50,20,11,12,13,14,15,16,17,18]

def test135 : PaidTree.Plan ledger 19 :=
  (.endCut face49)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,7,19,50,20,11,12,13,14,15,16,17,18]

theorem node136 : Proves ledger selector136 := by
  refine divide (g := {2,7,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 33) node133 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node134 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node135 (by decide +kernel)

def selector137 : Fin 19 → Fin 89 := ![47,0,39,2,3,4,5,50,19,9,20,11,12,13,14,15,16,17,18]

def test137 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
