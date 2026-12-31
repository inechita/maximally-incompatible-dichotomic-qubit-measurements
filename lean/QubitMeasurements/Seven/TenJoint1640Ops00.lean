import QubitMeasurements.Seven.TenJoint1640Cut00
import QubitMeasurements.Seven.TenJoint1640Cut01
import QubitMeasurements.Seven.TenJoint1640Rule00
import QubitMeasurements.Seven.TenJoint1640Rule01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 176 := ![0,1,35,3,21,20,31,7,34,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.fork r0 6 1 (.endCut face42) (.endCut face55))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 176 := ![0,1,15,3,21,35,31,7,34,9,10,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 176 := ![0,1,15,3,21,20,31,7,35,9,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 176 := ![0,1,15,3,21,20,31,7,34,9,10,11,12,13,14]

theorem node3 : Proves ledger selector3 := by
  refine divide (g := {2,5,8}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 35) node0 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node1 (by decide +kernel)
  · exact take_child (i := 8) (t := 35) node2 (by decide +kernel)

def selector4 : Fin 15 → Fin 176 := ![0,1,15,3,21,20,23,7,8,9,10,11,12,13,14]

def test4 : PaidTree.Plan ledger 15 :=
  (.fork r7 6 2 (.fork r6 8 6 (.fork r5 6 3 (.fork r4 6 5 (.fork r3 8 5 (.fork r2 8 3 (.fork r1 6 0 (.proved selector3 node3) (.endCut face42)) (.endCut face42)) (.endCut face42)) (.endCut face42)) (.endCut face42)) (.endCut face42)) (.endCut face42))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 15 → Fin 176 := ![0,1,15,3,4,21,23,7,8,9,10,11,12,13,14]

def test5 : PaidTree.Plan ledger 15 :=
  (.fork r7 6 2 (.endCut face10) (.endCut face8))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 15 → Fin 176 := ![0,1,15,21,4,20,23,7,8,9,10,11,12,13,14]

def test6 : PaidTree.Plan ledger 15 :=
  (.fork r8 8 6 (.endCut face15) (.endCut face15))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 15 → Fin 176 := ![0,21,15,3,4,20,23,7,8,9,10,11,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.fork r10 6 3 (.fork r9 8 5 (.endCut face55) (.endCut face55)) (.endCut face55))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 176 := ![0,1,15,3,4,20,23,7,8,9,10,11,12,13,14]

theorem node8 : Proves ledger selector8 := by
  refine divide (g := {4,5,3,1}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 21) node4 (by decide +kernel)
  · exact take_child (i := 5) (t := 21) node5 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node6 (by decide +kernel)
  · exact take_child (i := 1) (t := 21) node7 (by decide +kernel)

def selector9 : Fin 15 → Fin 176 := ![0,1,15,3,4,20,17,7,8,9,10,11,12,13,14]

def test9 : PaidTree.Plan ledger 15 :=
  (.fork r11 6 1 (.proved selector8 node8) (.endCut face55))

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 176 := ![0,1,15,3,38,5,17,7,8,20,10,11,12,13,14]

def test10 : PaidTree.Plan ledger 15 :=
  (.fork r12 6 2 (.endCut face5) (.endCut face8))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 176 := ![0,21,15,3,4,38,17,7,8,20,10,11,12,13,14]

def test11 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 176 := ![0,1,15,3,4,38,17,7,8,21,10,11,12,13,14]

def test12 : PaidTree.Plan ledger 15 :=
  (.fork r12 6 2 (.fork r15 6 0 (.fork r14 13 5 (.fork r13 7 6 (.endCut face9) (.endCut face9)) (.endCut face9)) (.endCut face32)) (.endCut face8))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 15 → Fin 176 := ![0,1,15,21,4,38,17,7,8,20,10,11,12,13,14]

def test13 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 176 := ![0,1,15,3,21,38,17,7,8,20,10,11,12,13,14]

def test14 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 15 → Fin 176 := ![0,1,15,3,4,38,17,7,8,20,10,11,12,13,14]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {1,9,3,4}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 21) node11 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node12 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node13 (by decide +kernel)
  · exact take_child (i := 4) (t := 21) node14 (by decide +kernel)

def selector16 : Fin 15 → Fin 176 := ![0,38,15,3,4,5,17,7,8,20,10,11,12,13,14]

def test16 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,17,7,8,20,10,11,12,13,14]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {4,5,1}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 38) node10 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node15 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node16 (by decide +kernel)

def selector18 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,17,20,8,9,10,11,12,13,14]

def test18 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,17,7,8,9,10,11,12,13,14]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {5,9,7}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node9 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node17 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node18 (by decide +kernel)

def selector20 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,16,7,8,9,10,11,12,13,14]

def test20 : PaidTree.Plan ledger 15 :=
  (.fork r16 7 6 (.endCut face0) (.proved selector19 node19))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 176 := ![0,1,16,3,4,5,6,7,8,9,10,11,12,13,14]

def test21 : PaidTree.Plan ledger 15 :=
  (.endCut face8)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,6,7,8,16,10,11,12,13,14]

def test22 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 15 → Fin 176 := ![0,1,15,3,4,16,6,7,8,9,10,11,12,13,14]

def test23 : PaidTree.Plan ledger 15 :=
  (.endCut face10)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 15 → Fin 176 := ![0,1,15,3,17,45,6,7,8,9,10,11,12,13,14]

def test24 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 15 → Fin 176 := ![0,1,15,3,17,5,6,7,8,45,10,11,12,13,14]

def test25 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 15 → Fin 176 := ![0,1,45,3,17,5,6,7,8,9,10,11,12,13,14]

def test26 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 176 := ![0,1,15,3,26,47,45,7,19,9,10,11,12,13,14]

def test27 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 15 → Fin 176 := ![0,1,47,3,26,5,45,7,19,9,10,11,12,13,14]

def test28 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 15 → Fin 176 := ![0,1,15,3,26,5,45,47,19,9,10,11,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 176 := ![0,1,15,3,26,5,45,7,19,47,10,11,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 176 := ![0,1,15,3,26,5,45,7,47,9,10,11,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 176 := ![0,1,15,3,26,5,45,7,19,9,10,11,12,13,14]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {5,2,7,9,8}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 47) node27 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node28 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node29 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node30 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node31 (by decide +kernel)

def selector33 : Fin 15 → Fin 176 := ![0,1,15,3,17,5,45,7,8,9,10,11,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 2 (.fork r11 4 1 (.fork r10 4 3 (.proved selector32 node32) (.endCut face42)) (.endCut face55)) (.endCut face42))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 176 := ![45,1,15,3,17,5,6,7,8,9,10,11,12,13,14]

def test34 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 15 → Fin 176 := ![0,1,15,3,17,5,6,45,8,9,10,11,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 15 → Fin 176 := ![0,1,15,45,17,5,6,7,8,9,10,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 176 := ![0,1,15,3,17,5,6,7,8,9,10,11,12,13,14]

theorem node37 : Proves ledger selector37 := by
  refine divide (g := {5,9,2,6,0,7,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 45) node24 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node25 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node26 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node33 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node34 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node35 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node36 (by decide +kernel)

def selector38 : Fin 15 → Fin 176 := ![0,1,15,3,16,5,6,7,8,9,10,11,12,13,14]

def test38 : PaidTree.Plan ledger 15 :=
  (.fork r16 7 4 (.fork r17 2 0 (.endCut face11) (.endCut face11)) (.proved selector37 node37))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 15 → Fin 176 := ![0,1,15,16,4,5,6,7,8,9,10,11,12,13,14]

def test39 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 15 → Fin 176 := ![0,1,15,3,4,5,6,7,8,9,10,11,12,13,14]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {6,2,9,5,4,3}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node20 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node21 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node22 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node23 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node38 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node39 (by decide +kernel)

def selector41 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,6,7,8,17,10,11,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 176 := ![17,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test42 : PaidTree.Plan ledger 15 :=
  (.endCut face17)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 15 → Fin 176 := ![48,1,2,17,4,5,6,7,8,9,10,11,12,13,14]

def test43 : PaidTree.Plan ledger 15 :=
  (.fork r21 10 0 (.fork r20 8 0 (.fork r19 10 0 (.endCut face33) (.endCut face33)) (.endCut face33)) (.endCut face33))

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 15 → Fin 176 := ![48,38,2,3,4,5,17,20,8,9,10,11,12,13,14]

def test44 : PaidTree.Plan ledger 15 :=
  (.fork r20 8 0 (.fork r23 10 6 (.fork r14 13 1 (.fork r22 6 0 (.endCut face81) (.endCut face81)) (.endCut face81)) (.endCut face81)) (.endCut face81))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 15 → Fin 176 := ![48,1,2,3,38,5,17,20,8,9,10,11,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.fork r24 1 0 (.fork r20 8 0 (.endCut face81) (.endCut face81)) (.endCut face17))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 15 → Fin 176 := ![48,40,2,3,4,38,17,20,8,9,10,11,12,13,14]

def test46 : PaidTree.Plan ledger 15 :=
  (.fork r20 8 0 (.endCut face32) (.endCut face32))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 15 → Fin 176 := ![40,1,2,3,4,38,17,20,8,9,10,11,12,13,14]

def test47 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 15 → Fin 176 := ![48,1,2,40,4,38,17,20,8,9,10,11,12,13,14]

def test48 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 15 → Fin 176 := ![48,1,2,3,4,38,17,40,8,9,10,11,12,13,14]

def test49 : PaidTree.Plan ledger 15 :=
  (.fork r24 1 0 (.fork r20 8 0 (.endCut face35) (.endCut face35)) (.endCut face35))

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 15 → Fin 176 := ![48,1,2,3,4,38,17,20,8,9,10,11,12,13,14]

theorem node50 : Proves ledger selector50 := by
  refine divide (g := {1,0,3,7}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 40) node46 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node47 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node48 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node49 (by decide +kernel)

def selector51 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,17,20,8,9,10,11,12,13,14]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {1,4,5}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node44 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node45 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node50 (by decide +kernel)

def selector52 : Fin 15 → Fin 176 := ![48,1,2,3,4,20,17,7,8,9,10,11,12,13,14]

def test52 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,17,7,8,20,10,11,12,13,14]

def test53 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,17,7,8,9,10,11,12,13,14]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {7,5,9}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 20) node51 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node52 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node53 (by decide +kernel)

def selector55 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,6,17,8,9,10,11,12,13,14]

def test55 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 15 → Fin 176 := ![48,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

theorem node56 : Proves ledger selector56 := by
  refine divide (g := {9,0,3,6,7}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node41 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node42 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node43 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node54 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node55 (by decide +kernel)

def selector57 : Fin 15 → Fin 176 := ![15,1,2,3,17,5,6,7,8,9,10,11,12,13,14]

def test57 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,58,7,8,17,50,11,12,13,14]

def test58 : PaidTree.Plan ledger 15 :=
  (.fork r20 8 4 (.fork r25 4 1 (.endCut face22) (.endCut face107)) (.endCut face22))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 15 → Fin 176 := ![15,1,2,3,58,5,6,7,8,17,50,11,12,13,14]

def test59 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 15 → Fin 176 := ![58,1,2,3,48,5,6,7,8,17,50,11,12,13,14]

def test60 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 15 → Fin 176 := ![15,1,2,58,48,5,6,7,8,17,50,11,12,13,14]

def test61 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 15 → Fin 176 := ![15,1,2,3,48,58,57,7,8,17,50,11,12,13,14]

def test62 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 15 → Fin 176 := ![15,1,2,3,57,58,6,7,8,17,50,11,12,13,14]

def test63 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 15 → Fin 176 := ![15,1,2,3,48,58,6,57,8,17,50,11,12,13,14]

def test64 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 15 → Fin 176 := ![57,1,2,3,48,58,6,7,8,17,50,11,12,13,14]

def test65 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 15 → Fin 176 := ![15,1,2,57,48,58,6,7,8,17,50,11,12,13,14]

def test66 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 15 → Fin 176 := ![15,1,2,3,48,58,6,7,8,17,50,11,12,13,14]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {6,4,7,0,3}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 57) node62 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node63 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node64 (by decide +kernel)
  · exact take_child (i := 0) (t := 57) node65 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node66 (by decide +kernel)

def selector68 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,6,58,8,17,50,11,12,13,14]

def test68 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,6,7,8,17,50,11,12,13,14]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {6,4,0,3,5,7}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 58) node58 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node59 (by decide +kernel)
  · exact take_child (i := 0) (t := 58) node60 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node61 (by decide +kernel)
  · exact take_child (i := 5) (t := 58) node67 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node68 (by decide +kernel)

def selector70 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,6,7,8,17,10,11,12,13,14]

def test70 : PaidTree.Plan ledger 15 :=
  (.fork r21 10 4 (.proved selector69 node69) (.endCut face22))

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,17,7,51,22,10,11,12,13,14]

def test71 : PaidTree.Plan ledger 15 :=
  (.fork r25 4 1 (.endCut face22) (.endCut face36))

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,17,22,51,9,10,11,12,13,14]

def test72 : PaidTree.Plan ledger 15 :=
  (.fork r11 6 1 (.fork r26 6 4 (.endCut face35) (.endCut face35)) (.endCut face35))

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 15 → Fin 176 := ![15,22,56,3,48,5,17,7,51,59,10,11,12,13,14]

def test73 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 15 → Fin 176 := ![59,22,56,3,48,5,17,7,51,37,10,11,12,13,14]

def test74 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 15 → Fin 176 := ![59,22,56,3,48,5,17,37,51,9,10,11,12,13,14]

def test75 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 15 → Fin 176 := ![59,22,56,3,37,5,17,7,51,9,10,11,12,13,14]

def test76 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 15 → Fin 176 := ![59,22,56,3,48,5,17,7,51,9,10,11,12,13,14]

theorem node77 : Proves ledger selector77 := by
  refine divide (g := {9,7,4}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node74 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node75 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node76 (by decide +kernel)

def selector78 : Fin 15 → Fin 176 := ![15,22,56,3,48,5,17,59,51,9,10,11,12,13,14]

def test78 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 15 → Fin 176 := ![15,22,56,3,48,59,17,7,51,9,10,11,12,13,14]

def test79 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 15 → Fin 176 := ![15,22,56,3,48,5,17,7,59,9,10,11,12,13,14]

def test80 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 15 → Fin 176 := ![15,22,56,3,48,5,17,7,51,9,10,11,12,13,14]

theorem node81 : Proves ledger selector81 := by
  refine divide (g := {9,0,7,5,8}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 59) node73 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node77 (by decide +kernel)
  · exact take_child (i := 7) (t := 59) node78 (by decide +kernel)
  · exact take_child (i := 5) (t := 59) node79 (by decide +kernel)
  · exact take_child (i := 8) (t := 59) node80 (by decide +kernel)

def selector82 : Fin 15 → Fin 176 := ![15,22,2,3,48,5,17,7,51,9,10,11,12,13,14]

def test82 : PaidTree.Plan ledger 15 :=
  (.fork r29 8 2 (.fork r28 8 7 (.fork r27 9 8 (.endCut face27) (.endCut face27)) (.endCut face35)) (.proved selector81 node81))

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 15 → Fin 176 := ![15,1,2,22,48,5,46,7,51,61,10,11,12,13,14]

def test83 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 15 → Fin 176 := ![61,1,2,22,48,5,46,7,51,9,10,11,12,13,14]

def test84 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 15 → Fin 176 := ![15,1,2,22,48,5,46,61,51,9,10,11,12,13,14]

def test85 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 15 → Fin 176 := ![15,1,2,22,48,5,46,7,61,9,10,11,12,13,14]

def test86 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 15 → Fin 176 := ![15,1,2,22,48,5,46,7,51,9,10,11,12,13,14]

theorem node87 : Proves ledger selector87 := by
  refine divide (g := {9,0,7,8}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 61) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 61) node84 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node85 (by decide +kernel)
  · exact take_child (i := 8) (t := 61) node86 (by decide +kernel)

def selector88 : Fin 15 → Fin 176 := ![15,1,2,22,48,5,17,7,51,9,10,11,12,13,14]

def test88 : PaidTree.Plan ledger 15 :=
  (.fork r30 7 6 (.endCut face33) (.proved selector87 node87))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 15 → Fin 176 := ![15,1,2,3,22,5,17,7,51,9,10,11,12,13,14]

def test89 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,17,7,51,9,10,11,12,13,14]

theorem node90 : Proves ledger selector90 := by
  refine divide (g := {9,7,1,3,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 22) node71 (by decide +kernel)
  · exact take_child (i := 7) (t := 22) node72 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node82 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node88 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node89 (by decide +kernel)

def selector91 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,17,7,8,9,10,11,12,13,14]

def test91 : PaidTree.Plan ledger 15 :=
  (.fork r20 8 4 (.proved selector90 node90) (.endCut face22))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 15 → Fin 176 := ![15,1,2,17,48,5,6,7,8,9,10,11,12,13,14]

def test92 : PaidTree.Plan ledger 15 :=
  (.fork r20 8 4 (.endCut face33) (.endCut face33))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,6,17,8,9,10,11,12,13,14]

def test93 : PaidTree.Plan ledger 15 :=
  (.fork r34 4 3 (.fork r33 6 4 (.fork r11 7 1 (.fork r32 7 6 (.fork r31 6 1 (.endCut face35) (.endCut face35)) (.endCut face35)) (.endCut face35)) (.endCut face35)) (.endCut face35))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 15 → Fin 176 := ![15,1,2,3,48,5,6,7,8,9,10,11,12,13,14]

theorem node94 : Proves ledger selector94 := by
  refine divide (g := {4,9,6,3,7}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node57 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node70 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node91 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node92 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node93 (by decide +kernel)

def selector95 : Fin 15 → Fin 176 := ![15,1,2,3,4,48,6,7,8,9,10,11,12,13,14]

def test95 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 15 → Fin 176 := ![15,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

theorem node96 : Proves ledger selector96 := by
  refine divide (g := {0,4,5}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 48) node56 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node94 (by decide +kernel)
  · exact take_child (i := 5) (t := 48) node95 (by decide +kernel)

def selector97 : Fin 15 → Fin 176 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test97 : PaidTree.Plan ledger 15 :=
  (.fork r35 2 0 (.proved selector40 node40) (.proved selector96 node96))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 15 → Fin 176 := ![65,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test98 : PaidTree.Plan ledger 15 :=
  (.endCut face17)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 15 → Fin 176 := ![65,0,1,3,4,5,6,7,8,9,10,11,12,13,14]

def test99 : PaidTree.Plan ledger 15 :=
  (.endCut face8)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 15 → Fin 176 := ![65,0,1,2,4,5,6,7,8,9,10,11,12,13,14]

def test100 : PaidTree.Plan ledger 15 :=
  (.fork r35 3 1 (.endCut face15) (.endCut face33))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 15 → Fin 176 := ![65,0,1,15,3,4,66,6,8,9,10,11,12,13,14]

def test101 : PaidTree.Plan ledger 15 :=
  (.fork r36 6 4 (.endCut face139) (.endCut face15))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 15 → Fin 176 := ![65,0,1,66,3,4,5,6,8,9,10,11,12,13,14]

def test102 : PaidTree.Plan ledger 15 :=
  (.fork r37 4 3 (.endCut face15) (.endCut face8))

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 15 → Fin 176 := ![65,0,1,15,3,4,5,6,8,66,10,11,12,13,14]

def test103 : PaidTree.Plan ledger 15 :=
  (.endCut face34)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 15 → Fin 176 := ![65,0,1,15,3,4,5,66,8,9,10,11,12,13,14]

def test104 : PaidTree.Plan ledger 15 :=
  (.fork r36 7 4 (.endCut face0) (.endCut face15))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 15 → Fin 176 := ![65,0,1,15,3,66,5,6,8,9,10,11,12,13,14]

def test105 : PaidTree.Plan ledger 15 :=
  (.fork r36 5 4 (.endCut face11) (.endCut face15))

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 15 → Fin 176 := ![65,0,1,15,3,4,5,6,8,9,10,11,12,13,14]

theorem node106 : Proves ledger selector106 := by
  refine divide (g := {6,3,9,7,5}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 66) node101 (by decide +kernel)
  · exact take_child (i := 3) (t := 66) node102 (by decide +kernel)
  · exact take_child (i := 9) (t := 66) node103 (by decide +kernel)
  · exact take_child (i := 7) (t := 66) node104 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node105 (by decide +kernel)

def selector107 : Fin 15 → Fin 176 := ![65,0,1,2,3,4,5,6,8,9,10,11,12,13,14]

def test107 : PaidTree.Plan ledger 15 :=
  (.fork r35 3 1 (.proved selector106 node106) (.endCut face35))

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 15 → Fin 176 := ![65,15,1,2,3,4,48,6,7,8,10,11,12,13,14]

def test108 : PaidTree.Plan ledger 15 :=
  (.endCut face32)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 15 → Fin 176 := ![65,15,1,2,3,48,5,57,7,8,50,11,12,13,14]

def test109 : PaidTree.Plan ledger 15 :=
  (.endCut face36)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 15 → Fin 176 := ![65,15,1,2,3,48,5,6,57,8,50,11,12,13,14]

def test110 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 15 → Fin 176 := ![65,57,1,2,3,48,5,6,7,8,50,11,12,13,14]

def test111 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 15 → Fin 176 := ![65,15,1,2,3,57,5,6,7,8,50,11,12,13,14]

def test112 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 15 → Fin 176 := ![65,15,1,2,57,48,5,6,7,8,50,11,12,13,14]

def test113 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 15 → Fin 176 := ![65,15,1,2,3,48,5,6,7,8,50,11,12,13,14]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {7,8,1,5,4}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 57) node109 (by decide +kernel)
  · exact take_child (i := 8) (t := 57) node110 (by decide +kernel)
  · exact take_child (i := 1) (t := 57) node111 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node112 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node113 (by decide +kernel)

def selector115 : Fin 15 → Fin 176 := ![65,15,1,2,3,48,5,6,7,8,10,11,12,13,14]

def test115 : PaidTree.Plan ledger 15 :=
  (.fork r21 10 5 (.proved selector114 node114) (.endCut face22))

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 15 → Fin 176 := ![65,48,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test116 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 15 → Fin 176 := ![65,15,1,2,3,4,5,6,7,8,10,11,12,13,14]

theorem node117 : Proves ledger selector117 := by
  refine divide (g := {6,5,1}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 48) node108 (by decide +kernel)
  · exact take_child (i := 5) (t := 48) node115 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node116 (by decide +kernel)

def selector118 : Fin 15 → Fin 176 := ![65,0,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test118 : PaidTree.Plan ledger 15 :=
  (.fork r35 3 1 (.endCut face9) (.proved selector117 node117))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 14 → Fin 176 := ![0,77,18,3,4,69,76,7,8,9,11,12,13,14]

def test119 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 14 → Fin 176 := ![0,77,18,3,4,5,76,7,8,69,11,12,13,14]

def test120 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 14 → Fin 176 := ![0,77,18,3,69,5,76,7,8,9,11,12,13,14]

def test121 : PaidTree.Plan ledger 14 :=
  (.fork r38 8 6 (.endCut face55) (.endCut face55))

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 14 → Fin 176 := ![0,77,18,3,4,5,76,69,8,9,11,12,13,14]

def test122 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 14 → Fin 176 := ![0,77,18,69,4,5,76,7,8,9,11,12,13,14]

def test123 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 14 → Fin 176 := ![0,77,18,3,4,5,76,7,8,9,11,12,13,14]

theorem node124 : Proves ledger selector124 := by
  refine divide (g := {5,9,4,7,3}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 69) node119 (by decide +kernel)
  · exact take_child (i := 9) (t := 69) node120 (by decide +kernel)
  · exact take_child (i := 4) (t := 69) node121 (by decide +kernel)
  · exact take_child (i := 7) (t := 69) node122 (by decide +kernel)
  · exact take_child (i := 3) (t := 69) node123 (by decide +kernel)

def selector125 : Fin 14 → Fin 176 := ![0,73,18,3,4,5,76,7,8,9,11,12,13,14]

def test125 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.endCut face55) (.proved selector124 node124))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 14 → Fin 176 := ![0,73,18,3,4,5,6,7,8,76,11,12,13,14]

def test126 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 14 → Fin 176 := ![0,73,18,3,4,76,6,7,8,9,11,12,13,14]

def test127 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 14 → Fin 176 := ![0,73,18,3,76,5,6,7,8,9,11,12,13,14]

def test128 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.endCut face41) (.fork r38 8 4 (.endCut face42) (.endCut face42)))

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 14 → Fin 176 := ![0,73,76,3,4,5,6,7,8,79,11,12,13,14]

def test129 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 14 → Fin 176 := ![0,73,76,3,4,5,79,7,8,9,11,12,13,14]

def test130 : PaidTree.Plan ledger 14 :=
  (.fork r40 8 6 (.endCut face55) (.endCut face55))

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 14 → Fin 176 := ![0,73,76,3,4,79,6,7,8,9,11,12,13,14]

def test131 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 14 → Fin 176 := ![79,73,76,3,4,5,6,7,8,9,11,12,13,14]

def test132 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 14 → Fin 176 := ![0,79,76,3,4,5,6,7,8,9,11,12,13,14]

def test133 : PaidTree.Plan ledger 14 :=
  (.fork r41 7 1 (.endCut face51) (.endCut face8))

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 14 → Fin 176 := ![0,73,76,3,79,5,6,7,8,9,11,12,13,14]

def test134 : PaidTree.Plan ledger 14 :=
  (.endCut face46)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 14 → Fin 176 := ![0,73,76,79,4,5,6,7,8,9,11,12,13,14]

def test135 : PaidTree.Plan ledger 14 :=
  (.fork r42 12 11 (.endCut face47) (.endCut face47))

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 14 → Fin 176 := ![0,73,76,3,4,5,6,7,8,9,11,12,13,14]

theorem node136 : Proves ledger selector136 := by
  refine divide (g := {9,6,5,0,1,4,3}) (t := 79) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 79) node129 (by decide +kernel)
  · exact take_child (i := 6) (t := 79) node130 (by decide +kernel)
  · exact take_child (i := 5) (t := 79) node131 (by decide +kernel)
  · exact take_child (i := 0) (t := 79) node132 (by decide +kernel)
  · exact take_child (i := 1) (t := 79) node133 (by decide +kernel)
  · exact take_child (i := 4) (t := 79) node134 (by decide +kernel)
  · exact take_child (i := 3) (t := 79) node135 (by decide +kernel)

def selector137 : Fin 14 → Fin 176 := ![0,73,18,76,4,5,6,7,8,9,11,12,13,14]

def test137 : PaidTree.Plan ledger 14 :=
  (.endCut face48)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
