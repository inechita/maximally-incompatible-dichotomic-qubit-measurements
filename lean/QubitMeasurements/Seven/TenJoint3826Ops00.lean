import QubitMeasurements.Seven.TenJoint3826Cut00
import QubitMeasurements.Seven.TenJoint3826Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 16 → Fin 35 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test0 : PaidTree.Plan ledger 16 :=
  (.fork r1 3 5 (.fork r0 1 2 (.endCut face6) (.endCut face11)) (.endCut face2))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 16 → Fin 35 := ![18,0,2,19,4,5,6,7,8,9,10,11,12,13,14,15]

def test1 : PaidTree.Plan ledger 16 :=
  (.endCut face3)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 16 → Fin 35 := ![18,0,2,16,4,5,6,19,8,9,10,11,12,13,14,15]

def test2 : PaidTree.Plan ledger 16 :=
  (.endCut face4)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 16 → Fin 35 := ![18,0,2,16,4,5,6,7,8,19,10,11,12,13,14,15]

def test3 : PaidTree.Plan ledger 16 :=
  (.endCut face5)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 16 → Fin 35 := ![19,0,2,16,4,5,6,7,8,9,10,11,12,13,14,15]

def test4 : PaidTree.Plan ledger 16 :=
  (.endCut face6)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 16 → Fin 35 := ![18,0,2,16,4,5,19,7,8,9,10,11,12,13,14,15]

def test5 : PaidTree.Plan ledger 16 :=
  (.endCut face7)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 16 → Fin 35 := ![18,0,2,16,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {3,7,9,0,6}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node1 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node2 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node3 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node4 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node5 (by decide +kernel)

def selector7 : Fin 16 → Fin 35 := ![18,0,2,17,4,20,6,7,8,9,10,11,12,13,14,15]

def test7 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 16 → Fin 35 := ![18,0,2,17,4,16,6,20,8,9,10,11,12,13,14,15]

def test8 : PaidTree.Plan ledger 16 :=
  (.endCut face10)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 16 → Fin 35 := ![18,0,2,17,4,16,6,7,8,20,10,11,12,13,14,15]

def test9 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 16 → Fin 35 := ![20,0,2,17,4,16,6,7,8,9,10,11,12,13,14,15]

def test10 : PaidTree.Plan ledger 16 :=
  (.endCut face6)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 16 → Fin 35 := ![18,0,2,17,4,16,20,7,8,9,10,11,12,13,14,15]

def test11 : PaidTree.Plan ledger 16 :=
  (.endCut face7)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 16 → Fin 35 := ![18,20,2,17,4,16,6,7,8,9,10,11,12,13,14,15]

def test12 : PaidTree.Plan ledger 16 :=
  (.endCut face8)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 16 → Fin 35 := ![18,0,2,17,4,16,6,7,8,9,10,11,12,13,14,15]

theorem node13 : Proves ledger selector13 := by
  refine divide (g := {5,7,9,0,6,1}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node8 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node9 (by decide +kernel)
  · exact take_child (i := 0) (t := 20) node10 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node11 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node12 (by decide +kernel)

def selector14 : Fin 16 → Fin 35 := ![18,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test14 : PaidTree.Plan ledger 16 :=
  (.fork r1 3 5 (.proved selector6 node6) (.fork r2 1 3 (.endCut face8) (.proved selector13 node13)))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 16 → Fin 35 := ![18,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test15 : PaidTree.Plan ledger 16 :=
  (.fork r1 3 5 (.endCut face11) (.fork r2 1 3 (.endCut face52) (.endCut face11)))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 16 → Fin 35 := ![18,0,21,2,17,4,6,7,8,9,10,11,12,13,14,15]

def test16 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 16 → Fin 35 := ![18,0,1,21,17,4,6,7,8,9,10,11,12,13,14,15]

def test17 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 16 → Fin 35 := ![18,0,1,2,17,4,6,7,8,21,10,11,12,13,14,15]

def test18 : PaidTree.Plan ledger 16 :=
  (.endCut face15)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 16 → Fin 35 := ![18,0,1,2,17,4,6,7,21,9,10,11,12,13,14,15]

def test19 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 16 → Fin 35 := ![18,0,1,2,17,4,6,7,8,9,10,11,12,13,14,15]

theorem node20 : Proves ledger selector20 := by
  refine divide (g := {2,3,9,8}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node16 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node17 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node18 (by decide +kernel)
  · exact take_child (i := 8) (t := 21) node19 (by decide +kernel)

def selector21 : Fin 16 → Fin 35 := ![18,17,22,2,3,4,6,7,8,9,10,11,12,13,14,15]

def test21 : PaidTree.Plan ledger 16 :=
  (.endCut face8)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 16 → Fin 35 := ![18,17,1,22,3,4,6,7,8,9,10,11,12,13,14,15]

def test22 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 16 → Fin 35 := ![18,17,1,2,3,4,6,7,22,9,10,11,12,13,14,15]

def test23 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 16 → Fin 35 := ![18,17,1,2,3,4,6,7,8,9,10,11,12,13,14,15]

theorem node24 : Proves ledger selector24 := by
  refine divide (g := {2,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node21 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node22 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node23 (by decide +kernel)

def selector25 : Fin 16 → Fin 35 := ![18,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15]

def test25 : PaidTree.Plan ledger 16 :=
  (.fork r3 4 1 (.proved selector20 node20) (.proved selector24 node24))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 16 → Fin 35 := ![18,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test26 : PaidTree.Plan ledger 16 :=
  (.fork r1 4 6 (.fork r0 2 3 (.endCut face10) (.endCut face11)) (.endCut face20))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 16 → Fin 35 := ![18,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15]

def test27 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 16 → Fin 35 := ![0,26,2,17,23,16,6,7,8,9,10,11,24,13,14,15]

def test28 : PaidTree.Plan ledger 16 :=
  (.endCut face22)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 16 → Fin 35 := ![0,1,26,17,23,16,6,7,8,9,10,11,24,13,14,15]

def test29 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 16 → Fin 35 := ![0,1,2,17,23,16,6,7,8,26,10,11,24,13,14,15]

def test30 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 16 → Fin 35 := ![0,1,2,17,23,16,6,7,8,9,10,11,24,13,14,15]

theorem node31 : Proves ledger selector31 := by
  refine divide (g := {1,2,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 26) node28 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node29 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node30 (by decide +kernel)

def selector32 : Fin 16 → Fin 35 := ![0,1,2,3,23,5,6,7,8,9,10,11,24,13,14,15]

def test32 : PaidTree.Plan ledger 16 :=
  (.fork r1 3 5 (.fork r0 1 2 (.endCut face22) (.endCut face23)) (.fork r3 3 0 (.proved selector31 node31) (.fork r4 1 10 (.endCut face29) (.endCut face26))))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 16 → Fin 35 := ![18,17,2,3,23,16,30,7,8,9,10,11,24,13,14,15]

def test33 : PaidTree.Plan ledger 16 :=
  (.endCut face27)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 16 → Fin 35 := ![18,17,2,3,23,30,6,7,8,9,10,11,24,13,14,15]

def test34 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 16 → Fin 35 := ![30,17,2,3,23,16,6,7,8,9,10,11,24,13,14,15]

def test35 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 16 → Fin 35 := ![18,17,2,3,23,16,6,30,8,9,10,11,24,13,14,15]

def test36 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 16 → Fin 35 := ![18,17,2,3,23,16,6,7,8,9,10,11,24,13,14,15]

theorem node37 : Proves ledger selector37 := by
  refine divide (g := {6,5,0,7}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 30) node33 (by decide +kernel)
  · exact take_child (i := 5) (t := 30) node34 (by decide +kernel)
  · exact take_child (i := 0) (t := 30) node35 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node36 (by decide +kernel)

def selector38 : Fin 16 → Fin 35 := ![18,0,2,17,23,19,6,7,8,9,10,11,24,13,14,15]

def test38 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 16 → Fin 35 := ![18,0,2,17,23,16,6,7,8,19,10,11,24,13,14,15]

def test39 : PaidTree.Plan ledger 16 :=
  (.endCut face32)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 16 → Fin 35 := ![19,0,2,17,23,16,6,7,8,9,10,11,24,13,14,15]

def test40 : PaidTree.Plan ledger 16 :=
  (.endCut face33)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 16 → Fin 35 := ![18,0,2,17,23,16,19,7,8,9,10,11,24,13,14,15]

def test41 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 16 → Fin 35 := ![18,0,2,17,23,16,6,19,8,9,10,11,24,13,14,15]

def test42 : PaidTree.Plan ledger 16 :=
  (.fork r5 7 1 (.endCut face37) (.endCut face30))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 16 → Fin 35 := ![18,0,2,17,23,16,6,7,8,9,10,11,24,13,14,15]

theorem node43 : Proves ledger selector43 := by
  refine divide (g := {5,9,0,6,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node38 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node39 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node40 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node41 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node42 (by decide +kernel)

def selector44 : Fin 16 → Fin 35 := ![18,0,2,16,23,5,6,7,8,27,10,11,24,13,14,15]

def test44 : PaidTree.Plan ledger 16 :=
  (.endCut face36)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 16 → Fin 35 := ![27,0,2,16,23,5,6,7,8,9,10,11,24,13,14,15]

def test45 : PaidTree.Plan ledger 16 :=
  (.endCut face22)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 16 → Fin 35 := ![18,0,2,16,23,5,6,27,8,9,10,11,24,13,14,15]

def test46 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 16 → Fin 35 := ![18,0,2,27,23,5,6,7,8,9,10,11,24,13,14,15]

def test47 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 16 → Fin 35 := ![18,0,2,16,23,5,27,7,8,9,10,11,24,13,14,15]

def test48 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 16 → Fin 35 := ![18,0,27,16,23,5,6,7,8,31,10,11,24,13,14,15]

def test49 : PaidTree.Plan ledger 16 :=
  (.endCut face36)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 16 → Fin 35 := ![18,0,27,31,23,5,6,7,8,9,10,11,24,13,14,15]

def test50 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 16 → Fin 35 := ![31,0,27,16,23,5,6,7,8,9,10,11,24,13,14,15]

def test51 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 16 → Fin 35 := ![18,0,27,16,23,5,6,31,8,9,10,11,24,13,14,15]

def test52 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 16 → Fin 35 := ![18,0,27,16,23,5,31,7,8,9,10,11,24,13,14,15]

def test53 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 16 → Fin 35 := ![18,0,27,16,31,5,6,7,8,9,10,11,24,13,14,15]

def test54 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 16 → Fin 35 := ![18,31,27,16,23,5,6,7,8,9,10,11,24,13,14,15]

def test55 : PaidTree.Plan ledger 16 :=
  (.fork r8 2 10 (.fork r6 4 10 (.endCut face11) (.endCut face43)) (.fork r7 3 4 (.endCut face44) (.endCut face45)))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 16 → Fin 35 := ![18,0,27,16,23,5,6,7,8,9,10,11,24,13,14,15]

theorem node56 : Proves ledger selector56 := by
  refine divide (g := {9,3,0,7,6,4,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node49 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node50 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node51 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node52 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node53 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node54 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node55 (by decide +kernel)

def selector57 : Fin 16 → Fin 35 := ![18,0,2,16,23,5,6,7,8,9,10,11,24,13,14,15]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {9,0,7,3,6,2}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 27) node44 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node45 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node46 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node47 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node48 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node56 (by decide +kernel)

def selector58 : Fin 16 → Fin 35 := ![18,0,2,3,23,5,6,7,8,9,10,11,24,13,14,15]

def test58 : PaidTree.Plan ledger 16 :=
  (.fork r9 5 3 (.fork r2 1 3 (.proved selector37 node37) (.proved selector43 node43)) (.proved selector57 node57))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 16 → Fin 35 := ![18,0,1,16,23,5,6,7,8,31,10,11,24,13,14,15]

def test59 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 16 → Fin 35 := ![18,0,1,31,23,5,6,7,8,9,10,11,24,13,14,15]

def test60 : PaidTree.Plan ledger 16 :=
  (.endCut face47)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 16 → Fin 35 := ![31,0,1,16,23,5,6,7,8,9,10,11,24,13,14,15]

def test61 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 16 → Fin 35 := ![18,0,1,16,23,5,31,7,8,9,10,11,24,13,14,15]

def test62 : PaidTree.Plan ledger 16 :=
  (.endCut face49)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 16 → Fin 35 := ![18,0,1,16,23,5,6,31,8,9,10,11,24,13,14,15]

def test63 : PaidTree.Plan ledger 16 :=
  (.endCut face50)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 16 → Fin 35 := ![18,0,1,16,31,5,6,7,8,9,10,11,24,13,14,15]

def test64 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 16 → Fin 35 := ![18,31,1,16,23,5,6,7,8,9,10,11,24,13,14,15]

def test65 : PaidTree.Plan ledger 16 :=
  (.fork r6 4 10 (.endCut face11) (.endCut face51))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 16 → Fin 35 := ![18,0,1,16,23,5,6,7,8,9,10,11,24,13,14,15]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {9,3,0,6,7,4,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node59 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node60 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node61 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node62 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node63 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node64 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node65 (by decide +kernel)

def selector67 : Fin 16 → Fin 35 := ![18,0,1,17,29,16,6,7,8,34,10,11,24,13,14,15]

def test67 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 16 → Fin 35 := ![34,0,1,17,29,16,6,7,8,9,10,11,24,13,14,15]

def test68 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 16 → Fin 35 := ![18,0,1,17,29,16,6,34,8,9,10,11,24,13,14,15]

def test69 : PaidTree.Plan ledger 16 :=
  (.endCut face50)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 16 → Fin 35 := ![18,0,1,17,29,16,34,7,8,9,10,11,24,13,14,15]

def test70 : PaidTree.Plan ledger 16 :=
  (.endCut face49)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 16 → Fin 35 := ![18,0,1,17,34,16,6,7,8,9,10,11,24,13,14,15]

def test71 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 16 → Fin 35 := ![18,0,1,17,29,34,6,7,8,9,10,11,24,13,14,15]

def test72 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 10 (.endCut face11) (.endCut face55))

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 16 → Fin 35 := ![18,34,1,17,29,16,6,7,8,9,10,11,24,13,14,15]

def test73 : PaidTree.Plan ledger 16 :=
  (.endCut face62)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 16 → Fin 35 := ![18,0,1,17,29,16,6,7,8,9,10,11,24,13,14,15]

theorem node74 : Proves ledger selector74 := by
  refine divide (g := {9,0,7,6,4,5,1}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 34) node67 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node68 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node69 (by decide +kernel)
  · exact take_child (i := 6) (t := 34) node70 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 34) node72 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node73 (by decide +kernel)

def selector75 : Fin 16 → Fin 35 := ![18,0,1,3,23,5,6,7,8,9,10,11,24,13,14,15]

def test75 : PaidTree.Plan ledger 16 :=
  (.fork r1 3 5 (.proved selector66 node66) (.fork r2 1 3 (.fork r6 4 10 (.endCut face52) (.endCut face53)) (.fork r7 5 4 (.fork r10 5 10 (.endCut face54) (.endCut face55)) (.proved selector74 node74))))

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 16 → Fin 35 := ![18,0,26,2,17,23,6,7,8,9,10,11,24,13,14,15]

def test76 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 16 → Fin 35 := ![18,0,1,26,17,23,6,7,8,9,10,11,24,13,14,15]

def test77 : PaidTree.Plan ledger 16 :=
  (.endCut face54)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 16 → Fin 35 := ![18,0,1,2,17,23,6,7,8,26,10,11,24,13,14,15]

def test78 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 16 → Fin 35 := ![18,0,1,2,17,23,6,7,8,9,10,11,24,13,14,15]

theorem node79 : Proves ledger selector79 := by
  refine divide (g := {2,3,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node76 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node77 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node78 (by decide +kernel)

def selector80 : Fin 16 → Fin 35 := ![18,0,1,2,3,23,6,7,8,9,10,11,24,13,14,15]

def test80 : PaidTree.Plan ledger 16 :=
  (.fork r3 4 1 (.proved selector79 node79) (.fork r4 2 10 (.endCut face28) (.endCut face64)))

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 16 → Fin 35 := ![18,0,1,2,3,23,5,6,8,9,10,11,24,13,14,15]

def test81 : PaidTree.Plan ledger 16 :=
  (.fork r1 4 6 (.fork r11 3 2 (.endCut face50) (.endCut face37)) (.endCut face65))

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 16 → Fin 35 := ![18,0,1,2,3,23,5,6,7,8,10,11,24,13,14,15]

def test82 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
