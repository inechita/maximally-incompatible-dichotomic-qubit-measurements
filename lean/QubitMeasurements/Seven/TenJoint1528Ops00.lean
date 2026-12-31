import QubitMeasurements.Seven.TenJoint1528Cut00
import QubitMeasurements.Seven.TenJoint1528Cut01
import QubitMeasurements.Seven.TenJoint1528Cut02
import QubitMeasurements.Seven.TenJoint1528Cut03
import QubitMeasurements.Seven.TenJoint1528Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 12 → Fin 76 := ![0,12,2,3,4,5,15,7,8,9,17,18]

def test0 : PaidTree.Plan ledger 12 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 12 → Fin 76 := ![0,12,2,3,4,15,6,7,8,9,17,18]

def test1 : PaidTree.Plan ledger 12 :=
  (.endCut face27)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 12 → Fin 76 := ![0,15,2,3,4,5,6,7,8,9,17,18]

def test2 : PaidTree.Plan ledger 12 :=
  (.endCut face25)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 12 → Fin 76 := ![0,12,2,3,15,5,6,7,8,9,17,18]

def test3 : PaidTree.Plan ledger 12 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 12 → Fin 76 := ![0,12,2,3,4,5,6,7,15,9,17,18]

def test4 : PaidTree.Plan ledger 12 :=
  (.fork r1 10 0 (.endCut face4) (.fork r0 9 6 (.endCut face5) (.endCut face17)))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 12 → Fin 76 := ![0,12,2,3,4,5,6,15,8,9,17,18]

def test5 : PaidTree.Plan ledger 12 :=
  (.endCut face120)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 12 → Fin 76 := ![0,12,2,3,4,5,6,7,8,9,17,18]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {6,5,1,4,8,7}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 15) node0 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node1 (by decide +kernel)
  · exact take_child (i := 1) (t := 15) node2 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node3 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node4 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node5 (by decide +kernel)

def selector7 : Fin 12 → Fin 76 := ![18,15,2,3,4,5,6,7,8,9,17,14]

def test7 : PaidTree.Plan ledger 12 :=
  (.endCut face26)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 12 → Fin 76 := ![18,12,2,3,4,15,6,7,8,9,17,14]

def test8 : PaidTree.Plan ledger 12 :=
  (.endCut face59)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 12 → Fin 76 := ![18,12,2,3,15,5,6,7,8,9,17,14]

def test9 : PaidTree.Plan ledger 12 :=
  (.endCut face8)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 12 → Fin 76 := ![18,12,2,3,4,5,15,7,8,9,17,14]

def test10 : PaidTree.Plan ledger 12 :=
  (.fork r2 11 1 (.endCut face9) (.endCut face26))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 12 → Fin 76 := ![18,12,2,3,4,5,6,15,8,9,17,14]

def test11 : PaidTree.Plan ledger 12 :=
  (.endCut face122)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 12 → Fin 76 := ![18,12,2,3,4,5,6,7,15,9,17,14]

def test12 : PaidTree.Plan ledger 12 :=
  (.fork r3 2 1 (.endCut face11) (.endCut face12))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 12 → Fin 76 := ![18,12,2,3,4,5,6,7,8,9,17,14]

theorem node13 : Proves ledger selector13 := by
  refine divide (g := {1,5,4,6,7,8}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 15) node7 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node8 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node9 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node10 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node11 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node12 (by decide +kernel)

def selector14 : Fin 12 → Fin 76 := ![17,15,2,3,4,5,6,7,8,9,13,14]

def test14 : PaidTree.Plan ledger 12 :=
  (.endCut face26)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 12 → Fin 76 := ![17,12,2,3,4,15,6,7,8,9,13,14]

def test15 : PaidTree.Plan ledger 12 :=
  (.endCut face59)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 12 → Fin 76 := ![17,12,2,3,15,5,6,7,8,9,13,14]

def test16 : PaidTree.Plan ledger 12 :=
  (.endCut face8)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 12 → Fin 76 := ![17,12,2,3,4,5,15,7,8,9,13,14]

def test17 : PaidTree.Plan ledger 12 :=
  (.fork r2 11 1 (.endCut face9) (.endCut face26))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 12 → Fin 76 := ![17,12,2,3,4,5,6,15,8,9,13,14]

def test18 : PaidTree.Plan ledger 12 :=
  (.endCut face122)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 12 → Fin 76 := ![17,12,2,3,4,5,6,7,15,9,13,14]

def test19 : PaidTree.Plan ledger 12 :=
  (.fork r5 10 1 (.fork r3 2 1 (.endCut face11) (.endCut face12)) (.endCut face26))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 12 → Fin 76 := ![17,12,2,3,4,5,6,7,8,9,13,14]

theorem node20 : Proves ledger selector20 := by
  refine divide (g := {1,5,4,6,7,8}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 15) node14 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node15 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node16 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node17 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node18 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node19 (by decide +kernel)

def selector21 : Fin 12 → Fin 76 := ![21,15,2,3,4,5,6,7,8,9,10,11]

def test21 : PaidTree.Plan ledger 12 :=
  (.endCut face26)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 12 → Fin 76 := ![21,12,2,3,4,15,6,7,8,9,10,11]

def test22 : PaidTree.Plan ledger 12 :=
  (.endCut face59)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 12 → Fin 76 := ![21,12,2,3,15,5,6,7,8,9,10,11]

def test23 : PaidTree.Plan ledger 12 :=
  (.endCut face8)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 12 → Fin 76 := ![21,12,2,3,4,5,15,7,8,9,10,11]

def test24 : PaidTree.Plan ledger 12 :=
  (.fork r17 11 8 (.fork r15 11 1 (.endCut face9) (.endCut face26)) (.fork r16 11 1 (.endCut face17) (.endCut face26)))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 12 → Fin 76 := ![21,12,2,3,4,5,6,15,8,9,10,11]

def test25 : PaidTree.Plan ledger 12 :=
  (.fork r18 11 9 (.fork r3 2 1 (.fork r12 10 1 (.endCut face122) (.endCut face20)) (.endCut face20)) (.endCut face21))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 12 → Fin 76 := ![21,12,2,3,4,5,6,7,15,9,10,11]

def test26 : PaidTree.Plan ledger 12 :=
  (.fork r16 11 1 (.fork r12 10 1 (.fork r0 9 6 (.fork r10 10 1 (.fork r3 2 1 (.endCut face11) (.endCut face23)) (.endCut face26)) (.endCut face17)) (.endCut face26)) (.endCut face26))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 12 → Fin 76 := ![21,12,2,3,4,5,6,7,8,9,10,11]

theorem node27 : Proves ledger selector27 := by
  refine divide (g := {1,5,4,6,7,8}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 15) node21 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node22 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node23 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node24 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node25 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node26 (by decide +kernel)

def selector28 : Fin 12 → Fin 76 := ![15,1,2,3,4,5,6,7,8,9,10,11]

def test28 : PaidTree.Plan ledger 12 :=
  (.fork r0 9 6 (.endCut face24) (.endCut face16))

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 12 → Fin 76 := ![12,1,2,3,4,15,6,7,8,9,10,11]

def test29 : PaidTree.Plan ledger 12 :=
  (.endCut face59)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 12 → Fin 76 := ![12,1,2,3,15,5,6,7,8,9,10,11]

def test30 : PaidTree.Plan ledger 12 :=
  (.endCut face8)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 12 → Fin 76 := ![12,1,2,3,4,5,15,7,8,9,10,11]

def test31 : PaidTree.Plan ledger 12 :=
  (.fork r17 11 8 (.fork r15 11 0 (.endCut face9) (.endCut face16)) (.fork r16 11 0 (.endCut face17) (.endCut face16)))

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 12 → Fin 76 := ![12,1,2,3,4,5,6,15,8,9,10,11]

def test32 : PaidTree.Plan ledger 12 :=
  (.fork r18 11 9 (.fork r3 2 0 (.fork r12 10 0 (.endCut face18) (.endCut face20)) (.endCut face20)) (.endCut face21))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 12 → Fin 76 := ![12,1,2,3,4,5,6,7,15,9,10,11]

def test33 : PaidTree.Plan ledger 12 :=
  (.fork r16 11 0 (.fork r12 10 0 (.fork r0 9 6 (.fork r10 10 0 (.fork r3 2 0 (.endCut face22) (.endCut face23)) (.endCut face24)) (.endCut face17)) (.fork r0 9 6 (.endCut face24) (.endCut face17))) (.fork r0 9 6 (.endCut face24) (.endCut face16)))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 12 → Fin 76 := ![12,1,2,3,4,5,6,7,8,9,10,11]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {0,5,4,6,7,8}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 15) node28 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node29 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node31 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node32 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node33 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
