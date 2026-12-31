import QubitMeasurements.Seven.TenJoint1688Cut00
import QubitMeasurements.Seven.TenJoint1688Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1688
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 17 → Fin 32 := ![17,1,2,3,4,19,6,7,8,9,10,21,12,13,14,15,16]

def test0 : PaidTree.Plan ledger 17 :=
  (.endCut face15)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 17 → Fin 32 := ![19,1,2,3,4,5,6,7,8,9,10,21,12,13,14,15,16]

def test1 : PaidTree.Plan ledger 17 :=
  (.endCut face0)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 17 → Fin 32 := ![17,1,2,3,4,5,19,7,8,9,10,21,12,13,14,15,16]

def test2 : PaidTree.Plan ledger 17 :=
  (.endCut face2)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 17 → Fin 32 := ![17,19,2,3,4,5,6,7,8,9,10,21,12,13,14,15,16]

def test3 : PaidTree.Plan ledger 17 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 17 → Fin 32 := ![17,1,19,3,4,5,6,7,8,9,10,21,12,13,14,15,16]

def test4 : PaidTree.Plan ledger 17 :=
  (.endCut face12)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 17 → Fin 32 := ![17,1,2,3,4,5,6,19,8,9,10,21,12,13,14,15,16]

def test5 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 17 → Fin 32 := ![17,1,2,3,4,5,6,7,8,9,10,21,12,13,14,15,16]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {5,0,6,1,2,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node0 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node1 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node2 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node3 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node4 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node5 (by decide +kernel)

def selector7 : Fin 17 → Fin 32 := ![18,1,2,3,4,5,6,7,8,20,10,11,12,13,14,15,16]

def test7 : PaidTree.Plan ledger 17 :=
  (.endCut face35)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 17 → Fin 32 := ![18,1,2,3,4,5,20,7,8,17,10,11,12,13,14,15,16]

def test8 : PaidTree.Plan ledger 17 :=
  (.endCut face2)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 17 → Fin 32 := ![18,1,2,3,4,20,6,7,8,17,10,11,12,13,14,15,16]

def test9 : PaidTree.Plan ledger 17 :=
  (.endCut face15)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 17 → Fin 32 := ![18,20,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16]

def test10 : PaidTree.Plan ledger 17 :=
  (.endCut face3)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 17 → Fin 32 := ![18,1,20,3,4,5,6,7,8,17,10,11,12,13,14,15,16]

def test11 : PaidTree.Plan ledger 17 :=
  (.endCut face12)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 17 → Fin 32 := ![18,1,2,3,4,5,6,7,8,17,20,11,12,13,14,15,16]

def test12 : PaidTree.Plan ledger 17 :=
  (.fork r0 9 11 (.endCut face35) (.endCut face38))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 17 → Fin 32 := ![18,1,2,3,4,5,6,20,8,17,10,11,12,13,14,15,16]

def test13 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 17 → Fin 32 := ![18,1,2,3,4,5,6,7,8,17,10,11,12,13,14,15,16]

theorem node14 : Proves ledger selector14 := by
  refine divide (g := {9,6,5,1,2,10,7}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 20) node7 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node8 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node9 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node10 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node11 (by decide +kernel)
  · exact take_child (i := 10) (t := 20) node12 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node13 (by decide +kernel)

def selector15 : Fin 17 → Fin 32 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test15 : PaidTree.Plan ledger 17 :=
  (.fork r2 0 9 (.fork r0 0 11 (.endCut face0) (.proved selector6 node6)) (.fork r1 7 0 (.endCut face6) (.proved selector14 node14)))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 17 → Fin 32 := ![22,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16]

def test16 : PaidTree.Plan ledger 17 :=
  (.fork r2 1 9 (.fork r3 8 0 (.endCut face28) (.endCut face12)) (.endCut face13))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16]

def test17 : PaidTree.Plan ledger 17 :=
  (.fork r4 9 1 (.endCut face14) (.endCut face15))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16]

def test18 : PaidTree.Plan ledger 17 :=
  (.fork r2 1 9 (.fork r5 0 8 (.endCut face2) (.endCut face26)) (.endCut face17))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 17 → Fin 32 := ![22,0,26,2,3,4,5,6,18,17,10,11,12,13,14,15,16]

def test19 : PaidTree.Plan ledger 17 :=
  (.endCut face18)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,6,18,26,10,11,12,13,14,15,16]

def test20 : PaidTree.Plan ledger 17 :=
  (.endCut face19)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,26,18,17,10,11,12,13,14,15,16]

def test21 : PaidTree.Plan ledger 17 :=
  (.endCut face20)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 17 → Fin 32 := ![22,0,1,26,3,4,5,6,18,17,10,11,12,13,14,15,16]

def test22 : PaidTree.Plan ledger 17 :=
  (.endCut face21)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,6,18,17,10,11,12,13,14,15,16]

theorem node23 : Proves ledger selector23 := by
  refine divide (g := {2,9,7,3}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node19 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node20 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node21 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node22 (by decide +kernel)

def selector24 : Fin 17 → Fin 32 := ![22,18,1,2,3,4,5,6,7,23,10,11,12,13,14,15,16]

def test24 : PaidTree.Plan ledger 17 :=
  (.endCut face22)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 17 → Fin 32 := ![22,18,1,2,3,4,5,23,7,17,10,11,12,13,14,15,16]

def test25 : PaidTree.Plan ledger 17 :=
  (.endCut face26)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 17 → Fin 32 := ![22,18,1,2,3,4,23,6,7,17,10,11,12,13,14,15,16]

def test26 : PaidTree.Plan ledger 17 :=
  (.endCut face27)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 17 → Fin 32 := ![22,18,23,2,3,4,5,6,7,17,10,11,12,13,14,15,16]

def test27 : PaidTree.Plan ledger 17 :=
  (.endCut face25)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 17 → Fin 32 := ![22,18,1,23,3,4,5,6,7,17,10,11,12,13,14,15,16]

def test28 : PaidTree.Plan ledger 17 :=
  (.fork r6 3 8 (.endCut face28) (.endCut face21))

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 17 → Fin 32 := ![22,18,1,2,3,4,5,6,7,17,10,11,12,13,14,15,16]

theorem node29 : Proves ledger selector29 := by
  refine divide (g := {9,7,6,2,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 23) node24 (by decide +kernel)
  · exact take_child (i := 7) (t := 23) node25 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node26 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node27 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node28 (by decide +kernel)

def selector30 : Fin 17 → Fin 32 := ![22,17,1,2,3,4,5,23,7,9,10,11,12,13,14,15,16]

def test30 : PaidTree.Plan ledger 17 :=
  (.endCut face26)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 17 → Fin 32 := ![22,17,1,2,3,4,23,6,7,9,10,11,12,13,14,15,16]

def test31 : PaidTree.Plan ledger 17 :=
  (.endCut face27)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 17 → Fin 32 := ![22,17,1,23,3,4,5,6,7,9,10,11,12,13,14,15,16]

def test32 : PaidTree.Plan ledger 17 :=
  (.fork r6 3 8 (.endCut face28) (.fork r9 2 3 (.fork r8 3 10 (.fork r7 3 0 (.endCut face28) (.endCut face29)) (.fork r7 10 0 (.endCut face53) (.endCut face29))) (.endCut face28)))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 17 → Fin 32 := ![22,17,23,2,3,4,5,6,7,9,10,11,12,13,14,15,16]

def test33 : PaidTree.Plan ledger 17 :=
  (.fork r6 2 8 (.endCut face31) (.fork r10 2 0 (.endCut face31) (.endCut face32)))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 17 → Fin 32 := ![22,23,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16]

def test34 : PaidTree.Plan ledger 17 :=
  (.fork r10 1 0 (.endCut face33) (.endCut face34))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 17 → Fin 32 := ![22,17,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16]

theorem node35 : Proves ledger selector35 := by
  refine divide (g := {7,6,3,2,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 23) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node31 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node32 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node33 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node34 (by decide +kernel)

def selector36 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16]

def test36 : PaidTree.Plan ledger 17 :=
  (.fork r4 9 1 (.fork r1 8 1 (.proved selector23 node23) (.proved selector29 node29)) (.proved selector35 node35))

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 17 → Fin 32 := ![22,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test37 : PaidTree.Plan ledger 17 :=
  (.endCut face35)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 17 → Fin 32 := ![29,0,1,2,3,4,5,6,7,8,9,11,30,12,13,14,16]

def test38 : PaidTree.Plan ledger 17 :=
  (.fork r2 1 10 (.fork r0 1 11 (.fork r11 9 11 (.endCut face52) (.endCut face38)) (.endCut face38)) (.fork r1 8 1 (.endCut face39) (.fork r0 10 11 (.endCut face40) (.endCut face38))))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 17 → Fin 32 := ![29,22,0,1,3,4,5,6,7,8,9,11,30,12,13,14,16]

def test39 : PaidTree.Plan ledger 17 :=
  (.fork r2 2 10 (.fork r3 9 1 (.endCut face53) (.endCut face42)) (.fork r11 9 11 (.fork r1 8 2 (.endCut face57) (.endCut face53)) (.endCut face44)))

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 17 → Fin 32 := ![29,22,0,1,2,3,4,6,7,8,9,11,30,12,13,14,16]

def test40 : PaidTree.Plan ledger 17 :=
  (.fork r4 10 2 (.fork r11 9 11 (.endCut face45) (.endCut face46)) (.fork r11 9 11 (.endCut face54) (.endCut face48)))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 17 → Fin 32 := ![29,22,0,1,2,3,4,5,7,8,9,11,30,12,13,14,16]

def test41 : PaidTree.Plan ledger 17 :=
  (.fork r2 2 10 (.fork r3 9 1 (.endCut face55) (.endCut face50)) (.endCut face51))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 17 → Fin 32 := ![29,22,23,1,2,3,4,5,6,7,9,11,30,12,13,14,16]

def test42 : PaidTree.Plan ledger 17 :=
  (.endCut face52)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 17 → Fin 32 := ![29,22,17,1,23,3,4,5,6,7,9,11,30,12,13,14,16]

def test43 : PaidTree.Plan ledger 17 :=
  (.endCut face53)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 17 → Fin 32 := ![29,22,17,1,2,3,4,23,6,7,9,11,30,12,13,14,16]

def test44 : PaidTree.Plan ledger 17 :=
  (.endCut face54)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 17 → Fin 32 := ![29,22,17,1,2,3,4,5,23,7,9,11,30,12,13,14,16]

def test45 : PaidTree.Plan ledger 17 :=
  (.endCut face55)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 17 → Fin 32 := ![29,22,17,23,2,3,4,5,6,7,9,11,30,12,13,14,16]

def test46 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 17 → Fin 32 := ![29,22,17,1,2,3,4,5,6,7,9,11,30,12,13,14,16]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {2,4,7,8,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node42 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node43 (by decide +kernel)
  · exact take_child (i := 7) (t := 23) node44 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node45 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node46 (by decide +kernel)

def selector48 : Fin 17 → Fin 32 := ![29,22,18,1,2,3,4,5,6,7,19,11,30,12,13,14,16]

def test48 : PaidTree.Plan ledger 17 :=
  (.endCut face58)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 17 → Fin 32 := ![29,22,18,1,19,3,4,5,6,7,17,11,30,12,13,14,16]

def test49 : PaidTree.Plan ledger 17 :=
  (.endCut face53)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 17 → Fin 32 := ![29,22,18,1,2,3,4,19,6,7,17,11,30,12,13,14,16]

def test50 : PaidTree.Plan ledger 17 :=
  (.endCut face54)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 17 → Fin 32 := ![29,22,18,1,2,3,4,5,19,7,17,11,30,12,13,14,16]

def test51 : PaidTree.Plan ledger 17 :=
  (.endCut face55)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 17 → Fin 32 := ![29,22,18,19,2,3,4,5,6,7,17,11,30,12,13,14,16]

def test52 : PaidTree.Plan ledger 17 :=
  (.endCut face56)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 17 → Fin 32 := ![29,22,18,1,2,3,4,5,6,19,17,11,30,12,13,14,16]

def test53 : PaidTree.Plan ledger 17 :=
  (.endCut face57)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 17 → Fin 32 := ![29,22,18,1,2,3,4,5,6,7,17,11,30,12,13,14,16]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {10,4,7,8,3,9}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 19) node48 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node49 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node50 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node51 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node52 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node53 (by decide +kernel)

def selector55 : Fin 17 → Fin 32 := ![29,22,0,1,2,3,4,5,6,7,9,11,30,12,13,14,16]

def test55 : PaidTree.Plan ledger 17 :=
  (.fork r2 2 10 (.proved selector47 node47) (.fork r1 9 2 (.endCut face57) (.proved selector54 node54)))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 17 → Fin 32 := ![29,22,0,1,2,3,4,5,6,7,8,11,30,12,13,14,16]

def test56 : PaidTree.Plan ledger 17 :=
  (.fork r11 10 11 (.fork r1 9 2 (.endCut face57) (.endCut face58)) (.endCut face59))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1688
