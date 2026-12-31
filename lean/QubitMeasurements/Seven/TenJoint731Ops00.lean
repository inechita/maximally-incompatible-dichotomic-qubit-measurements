import QubitMeasurements.Seven.TenJoint731Cut00
import QubitMeasurements.Seven.TenJoint731Cut01
import QubitMeasurements.Seven.TenJoint731Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 18 → Fin 52 := ![0,1,2,3,4,5,6,7,8,20,10,11,12,13,14,15,16,17]

def test0 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 18 → Fin 52 := ![0,1,2,3,4,5,6,20,8,18,10,11,12,13,14,15,16,17]

def test1 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 18 → Fin 52 := ![0,1,2,3,4,20,6,7,8,18,10,11,12,13,14,15,16,17]

def test2 : PaidTree.Plan ledger 18 :=
  (.endCut face2)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 18 → Fin 52 := ![0,1,2,20,4,5,6,7,8,18,10,11,12,13,14,15,16,17]

def test3 : PaidTree.Plan ledger 18 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 18 → Fin 52 := ![0,1,2,3,4,5,6,7,8,18,10,11,12,13,14,15,16,17]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {9,7,5,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 20) node0 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node1 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node2 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node3 (by decide +kernel)

def selector5 : Fin 18 → Fin 52 := ![19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test5 : PaidTree.Plan ledger 18 :=
  (.endCut face4)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 18 → Fin 52 := ![18,1,2,3,4,19,6,7,8,9,10,11,12,13,14,15,16,17]

def test6 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 18 → Fin 52 := ![18,1,2,3,4,5,6,19,8,9,10,11,12,13,14,15,16,17]

def test7 : PaidTree.Plan ledger 18 :=
  (.endCut face6)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 18 → Fin 52 := ![18,1,19,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test8 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 18 → Fin 52 := ![18,1,2,19,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test9 : PaidTree.Plan ledger 18 :=
  (.endCut face8)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 18 → Fin 52 := ![18,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {0,5,7,2,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node5 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node6 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node7 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node8 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node9 (by decide +kernel)

def selector11 : Fin 18 → Fin 52 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test11 : PaidTree.Plan ledger 18 :=
  (.fork r0 9 0 (.proved selector4 node4) (.proved selector10 node10))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 18 → Fin 52 := ![21,18,1,3,4,5,6,7,8,9,22,11,12,13,14,15,16,17]

def test12 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 18 → Fin 52 := ![22,18,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test13 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 18 → Fin 52 := ![21,18,1,3,4,22,6,7,8,9,10,11,12,13,14,15,16,17]

def test14 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 18 → Fin 52 := ![21,18,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {10,0,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node12 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node13 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node14 (by decide +kernel)

def selector16 : Fin 18 → Fin 52 := ![21,0,1,3,4,5,6,7,8,18,22,11,12,13,14,15,16,17]

def test16 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 18 → Fin 52 := ![22,0,1,3,4,5,6,7,8,18,10,11,12,13,14,15,16,17]

def test17 : PaidTree.Plan ledger 18 :=
  (.endCut face12)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 18 → Fin 52 := ![21,0,1,3,4,22,6,7,8,18,10,11,12,13,14,15,16,17]

def test18 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 18 → Fin 52 := ![21,0,1,3,4,5,6,7,8,18,10,11,12,13,14,15,16,17]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {10,0,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node16 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node17 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node18 (by decide +kernel)

def selector20 : Fin 18 → Fin 52 := ![21,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test20 : PaidTree.Plan ledger 18 :=
  (.fork r1 1 9 (.proved selector15 node15) (.proved selector19 node19))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 18 → Fin 52 := ![20,0,1,2,3,5,6,7,8,26,10,11,12,13,14,15,16,17]

def test21 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 18 → Fin 52 := ![18,0,1,2,3,20,6,7,8,26,10,11,12,13,14,15,16,17]

def test22 : PaidTree.Plan ledger 18 :=
  (.endCut face2)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 18 → Fin 52 := ![18,0,1,2,3,5,6,20,8,26,10,11,12,13,14,15,16,17]

def test23 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 18 → Fin 52 := ![18,0,1,2,20,5,6,7,8,26,10,11,12,13,14,15,16,17]

def test24 : PaidTree.Plan ledger 18 :=
  (.endCut face3)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 18 → Fin 52 := ![18,0,1,2,3,5,6,7,8,26,10,11,12,13,14,15,16,17]

theorem node25 : Proves ledger selector25 := by
  refine divide (g := {0,5,7,4}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node21 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node22 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node23 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node24 (by decide +kernel)

def selector26 : Fin 18 → Fin 52 := ![18,0,1,2,3,5,6,7,8,22,10,11,12,13,14,15,16,17]

def test26 : PaidTree.Plan ledger 18 :=
  (.fork r2 4 9 (.endCut face3) (.proved selector25 node25))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 18 → Fin 52 := ![19,26,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test27 : PaidTree.Plan ledger 18 :=
  (.endCut face4)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 18 → Fin 52 := ![18,26,1,2,3,19,6,7,8,9,10,11,12,13,14,15,16,17]

def test28 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 18 → Fin 52 := ![18,26,1,2,3,5,6,19,8,9,10,11,12,13,14,15,16,17]

def test29 : PaidTree.Plan ledger 18 :=
  (.endCut face6)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 18 → Fin 52 := ![18,26,1,19,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test30 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 18 → Fin 52 := ![18,26,1,2,19,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test31 : PaidTree.Plan ledger 18 :=
  (.endCut face8)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 18 → Fin 52 := ![18,26,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {0,5,7,3,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node27 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node28 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node29 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node30 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node31 (by decide +kernel)

def selector33 : Fin 18 → Fin 52 := ![18,22,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test33 : PaidTree.Plan ledger 18 :=
  (.fork r2 4 1 (.endCut face8) (.proved selector32 node32))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 18 → Fin 52 := ![18,0,1,2,3,22,6,7,8,24,10,11,12,13,14,15,16,17]

def test34 : PaidTree.Plan ledger 18 :=
  (.fork r3 5 4 (.endCut face2) (.endCut face3))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 18 → Fin 52 := ![18,24,1,2,3,22,6,7,8,9,10,11,12,13,14,15,16,17]

def test35 : PaidTree.Plan ledger 18 :=
  (.fork r3 5 4 (.endCut face5) (.endCut face8))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 18 → Fin 52 := ![18,0,1,2,3,22,6,24,8,29,10,11,12,13,14,15,16,17]

def test36 : PaidTree.Plan ledger 18 :=
  (.endCut face22)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 18 → Fin 52 := ![18,29,1,2,3,22,6,24,8,9,10,11,12,13,14,15,16,17]

def test37 : PaidTree.Plan ledger 18 :=
  (.endCut face23)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 18 → Fin 52 := ![18,0,1,2,29,22,6,24,8,9,10,11,12,13,14,15,16,17]

def test38 : PaidTree.Plan ledger 18 :=
  (.endCut face98)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 18 → Fin 52 := ![18,0,1,2,3,29,6,24,8,9,10,11,12,13,14,15,16,17]

def test39 : PaidTree.Plan ledger 18 :=
  (.endCut face99)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 18 → Fin 52 := ![18,0,1,2,3,22,6,24,8,9,10,11,12,13,14,15,16,17]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {9,1,4,5}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 29) node36 (by decide +kernel)
  · exact take_child (i := 1) (t := 29) node37 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node38 (by decide +kernel)
  · exact take_child (i := 5) (t := 29) node39 (by decide +kernel)

def selector41 : Fin 18 → Fin 52 := ![18,0,1,2,3,22,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node41 : Proves ledger selector41 := by
  refine divide (g := {9,1,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 24) node34 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node35 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node40 (by decide +kernel)

def selector42 : Fin 18 → Fin 52 := ![18,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node42 : Proves ledger selector42 := by
  refine divide (g := {9,1,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 22) node26 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node33 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node41 (by decide +kernel)

def selector43 : Fin 18 → Fin 52 := ![21,0,1,2,31,5,6,7,8,24,18,11,12,13,14,15,16,17]

def test43 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 18 → Fin 52 := ![21,0,1,31,3,5,6,7,8,24,18,11,12,13,14,15,16,17]

def test44 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 18 → Fin 52 := ![21,0,1,2,19,5,6,7,8,24,31,11,12,13,14,15,16,17]

def test45 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 18 → Fin 52 := ![21,0,1,19,3,5,6,7,8,24,31,11,12,13,14,15,16,17]

def test46 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,7,8,19,31,11,12,13,14,15,16,17]

def test47 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 18 → Fin 52 := ![21,0,1,2,3,19,6,7,8,24,31,11,12,13,14,15,16,17]

def test48 : PaidTree.Plan ledger 18 :=
  (.endCut face29)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,7,8,24,31,11,12,13,14,15,16,17]

theorem node49 : Proves ledger selector49 := by
  refine divide (g := {4,3,9,5}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node45 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node46 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node47 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node48 (by decide +kernel)

def selector50 : Fin 18 → Fin 52 := ![21,0,1,2,3,31,6,7,8,24,18,11,12,13,14,15,16,17]

def test50 : PaidTree.Plan ledger 18 :=
  (.endCut face29)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,7,8,24,18,11,12,13,14,15,16,17]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {4,3,10,5}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 31) node43 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node44 (by decide +kernel)
  · exact take_child (i := 10) (t := 31) node49 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node50 (by decide +kernel)

def selector52 : Fin 18 → Fin 52 := ![21,27,1,2,3,5,6,19,8,9,18,11,12,13,14,15,16,17]

def test52 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 18 → Fin 52 := ![21,27,1,19,3,5,6,7,8,9,18,11,12,13,14,15,16,17]

def test53 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 18 → Fin 52 := ![21,27,1,2,3,5,6,7,8,9,19,11,12,13,14,15,16,17]

def test54 : PaidTree.Plan ledger 18 :=
  (.fork r5 10 1 (.endCut face32) (.fork r4 10 11 (.endCut face32) (.endCut face60)))

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 18 → Fin 52 := ![21,27,1,2,3,19,6,7,8,9,18,11,12,13,14,15,16,17]

def test55 : PaidTree.Plan ledger 18 :=
  (.fork r4 5 11 (.endCut face34) (.fork r5 5 1 (.endCut face34) (.endCut face35)))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 18 → Fin 52 := ![21,27,1,2,19,5,6,7,8,9,18,11,12,13,14,15,16,17]

def test56 : PaidTree.Plan ledger 18 :=
  (.fork r4 4 11 (.endCut face36) (.fork r6 4 2 (.endCut face36) (.fork r5 4 1 (.endCut face36) (.endCut face57))))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 18 → Fin 52 := ![21,27,1,2,3,5,6,7,8,9,18,11,12,13,14,15,16,17]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {7,3,10,5,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node52 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node53 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node54 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node55 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node56 (by decide +kernel)

def selector58 : Fin 18 → Fin 52 := ![21,24,1,2,19,5,6,7,8,34,30,27,12,13,14,15,16,17]

def test58 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 18 → Fin 52 := ![21,24,1,2,3,19,6,7,8,34,30,27,12,13,14,15,16,17]

def test59 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 18 → Fin 52 := ![21,24,1,19,3,5,6,7,8,34,30,27,12,13,14,15,16,17]

def test60 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 18 → Fin 52 := ![21,19,1,2,32,5,6,7,8,34,30,27,12,13,14,15,16,17]

def test61 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 18 → Fin 52 := ![21,19,1,32,3,5,6,7,8,34,30,27,12,13,14,15,16,17]

def test62 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,32,8,34,30,27,12,13,14,15,16,17]

def test63 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,7,8,34,32,27,12,13,14,15,16,17]

def test64 : PaidTree.Plan ledger 18 :=
  (.endCut face42)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 18 → Fin 52 := ![21,19,1,2,3,32,6,7,8,34,30,27,12,13,14,15,16,17]

def test65 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,7,8,34,30,27,12,13,14,15,16,17]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {4,3,7,10,5}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 32) node61 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node62 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node63 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node64 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node65 (by decide +kernel)

def selector67 : Fin 18 → Fin 52 := ![21,24,1,2,3,5,6,7,8,34,30,27,12,13,14,15,16,17]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {4,5,3,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node58 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node59 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node60 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node66 (by decide +kernel)

def selector68 : Fin 18 → Fin 52 := ![30,24,1,19,3,5,6,7,8,34,18,27,12,13,14,15,16,17]

def test68 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 18 → Fin 52 := ![30,24,1,2,3,19,6,7,8,34,18,27,12,13,14,15,16,17]

def test69 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 18 → Fin 52 := ![30,24,1,2,19,5,6,7,8,34,18,27,12,13,14,15,16,17]

def test70 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 18 → Fin 52 := ![30,24,1,37,3,5,6,19,8,34,18,27,12,13,14,15,16,17]

def test71 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 18 → Fin 52 := ![30,24,1,2,3,37,6,19,8,34,18,27,12,13,14,15,16,17]

def test72 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 18 → Fin 52 := ![30,24,1,2,37,5,6,19,8,34,18,27,12,13,14,15,16,17]

def test73 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 18 → Fin 52 := ![30,37,1,2,3,5,6,19,8,34,18,27,12,13,14,15,16,17]

def test74 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,19,8,37,18,27,12,13,14,15,16,17]

def test75 : PaidTree.Plan ledger 18 :=
  (.endCut face47)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,19,8,34,18,27,12,13,14,15,16,17]

theorem node76 : Proves ledger selector76 := by
  refine divide (g := {3,5,4,1,9}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 37) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node72 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node73 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node74 (by decide +kernel)
  · exact take_child (i := 9) (t := 37) node75 (by decide +kernel)

def selector77 : Fin 18 → Fin 52 := ![30,24,1,39,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test77 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 18 → Fin 52 := ![30,24,1,2,3,39,6,7,8,34,19,27,12,13,14,15,16,17]

def test78 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 18 → Fin 52 := ![30,24,1,2,39,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test79 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 18 → Fin 52 := ![30,39,1,35,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test80 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 18 → Fin 52 := ![30,39,1,2,35,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test81 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 18 → Fin 52 := ![30,39,1,2,3,5,6,35,8,34,19,27,12,13,14,15,16,17]

def test82 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 18 → Fin 52 := ![30,39,1,2,3,35,6,7,8,34,19,27,12,13,14,15,16,17]

def test83 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 18 → Fin 52 := ![35,39,1,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test84 : PaidTree.Plan ledger 18 :=
  (.endCut face42)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 18 → Fin 52 := ![30,39,1,2,3,5,6,7,8,35,19,27,12,13,14,15,16,17]

def test85 : PaidTree.Plan ledger 18 :=
  (.endCut face47)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 18 → Fin 52 := ![30,39,1,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {3,4,7,5,0,9}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 35) node80 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node81 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node82 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 35) node84 (by decide +kernel)
  · exact take_child (i := 9) (t := 35) node85 (by decide +kernel)

def selector87 : Fin 18 → Fin 52 := ![39,24,1,2,3,25,6,7,8,34,19,27,12,13,14,15,16,17]

def test87 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 18 → Fin 52 := ![39,25,1,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test88 : PaidTree.Plan ledger 18 :=
  (.endCut face42)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 18 → Fin 52 := ![39,24,1,25,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test89 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 18 → Fin 52 := ![39,24,1,2,25,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test90 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 18 → Fin 52 := ![39,24,25,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test91 : PaidTree.Plan ledger 18 :=
  (.endCut face54)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 18 → Fin 52 := ![39,24,1,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

theorem node92 : Proves ledger selector92 := by
  refine divide (g := {5,1,3,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node87 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node88 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node89 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node90 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node91 (by decide +kernel)

def selector93 : Fin 18 → Fin 52 := ![30,24,39,35,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test93 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 18 → Fin 52 := ![30,24,39,2,35,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test94 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 18 → Fin 52 := ![30,24,39,2,3,35,6,7,8,34,19,27,12,13,14,15,16,17]

def test95 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 18 → Fin 52 := ![30,24,39,2,38,5,6,35,8,34,19,27,12,13,14,15,16,17]

def test96 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 18 → Fin 52 := ![30,24,39,38,3,5,6,35,8,34,19,27,12,13,14,15,16,17]

def test97 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 18 → Fin 52 := ![30,24,39,2,3,38,6,35,8,34,19,27,12,13,14,15,16,17]

def test98 : PaidTree.Plan ledger 18 :=
  (.endCut face39)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 18 → Fin 52 := ![30,38,39,2,3,5,6,35,8,34,19,27,12,13,14,15,16,17]

def test99 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 18 → Fin 52 := ![38,24,39,2,3,5,6,35,8,34,19,27,12,13,14,15,16,17]

def test100 : PaidTree.Plan ledger 18 :=
  (.endCut face54)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 18 → Fin 52 := ![30,24,39,2,3,5,6,35,8,38,19,27,12,13,14,15,16,17]

def test101 : PaidTree.Plan ledger 18 :=
  (.endCut face47)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 18 → Fin 52 := ![30,24,39,2,3,5,6,35,8,34,19,27,12,13,14,15,16,17]

theorem node102 : Proves ledger selector102 := by
  refine divide (g := {4,3,5,1,0,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 38) node96 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node97 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node98 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node99 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node100 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node101 (by decide +kernel)

def selector103 : Fin 18 → Fin 52 := ![35,24,39,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

def test103 : PaidTree.Plan ledger 18 :=
  (.endCut face54)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 18 → Fin 52 := ![30,24,39,2,3,5,6,7,8,35,19,27,12,13,14,15,16,17]

def test104 : PaidTree.Plan ledger 18 :=
  (.endCut face47)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 18 → Fin 52 := ![30,24,39,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

theorem node105 : Proves ledger selector105 := by
  refine divide (g := {3,4,5,7,0,9}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 35) node93 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node94 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node95 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node102 (by decide +kernel)
  · exact take_child (i := 0) (t := 35) node103 (by decide +kernel)
  · exact take_child (i := 9) (t := 35) node104 (by decide +kernel)

def selector106 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,7,8,34,19,27,12,13,14,15,16,17]

theorem node106 : Proves ledger selector106 := by
  refine divide (g := {3,5,4,1,0,2}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 39) node77 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node78 (by decide +kernel)
  · exact take_child (i := 4) (t := 39) node79 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node86 (by decide +kernel)
  · exact take_child (i := 0) (t := 39) node92 (by decide +kernel)
  · exact take_child (i := 2) (t := 39) node105 (by decide +kernel)

def selector107 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,7,8,34,18,27,12,13,14,15,16,17]

theorem node107 : Proves ledger selector107 := by
  refine divide (g := {3,5,4,7,10}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node68 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node69 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node70 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node76 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node106 (by decide +kernel)

def selector108 : Fin 18 → Fin 52 := ![21,24,1,19,3,5,6,7,8,9,30,34,12,13,14,15,16,17]

def test108 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 18 → Fin 52 := ![21,24,1,2,3,19,6,7,8,9,30,34,12,13,14,15,16,17]

def test109 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 18 → Fin 52 := ![21,24,1,2,19,5,6,7,8,9,30,34,12,13,14,15,16,17]

def test110 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 18 → Fin 52 := ![21,19,1,35,3,5,6,7,8,9,30,34,12,13,14,15,16,17]

def test111 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,35,8,9,30,34,12,13,14,15,16,17]

def test112 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 18 → Fin 52 := ![21,19,1,2,35,5,6,7,8,9,30,34,12,13,14,15,16,17]

def test113 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 18 → Fin 52 := ![21,19,1,2,3,35,6,7,8,9,30,34,12,13,14,15,16,17]

def test114 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,7,8,9,35,34,12,13,14,15,16,17]

def test115 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,7,8,9,30,35,12,13,14,15,16,17]

def test116 : PaidTree.Plan ledger 18 :=
  (.endCut face61)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 18 → Fin 52 := ![21,19,1,2,3,5,6,7,8,9,30,34,12,13,14,15,16,17]

theorem node117 : Proves ledger selector117 := by
  refine divide (g := {3,7,4,5,10,11}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 35) node111 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node112 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node113 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node114 (by decide +kernel)
  · exact take_child (i := 10) (t := 35) node115 (by decide +kernel)
  · exact take_child (i := 11) (t := 35) node116 (by decide +kernel)

def selector118 : Fin 18 → Fin 52 := ![21,24,1,2,3,5,6,7,8,9,30,34,12,13,14,15,16,17]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {3,5,4,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node108 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node109 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node110 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node117 (by decide +kernel)

def selector119 : Fin 18 → Fin 52 := ![40,24,1,2,3,19,6,7,8,9,18,34,12,13,14,15,16,17]

def test119 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 18 → Fin 52 := ![40,24,1,19,3,5,6,7,8,9,18,34,12,13,14,15,16,17]

def test120 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 18 → Fin 52 := ![40,24,1,2,3,25,6,19,8,9,18,34,12,13,14,15,16,17]

def test121 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 18 → Fin 52 := ![40,25,1,2,3,5,6,19,8,9,18,34,12,13,14,15,16,17]

def test122 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 18 → Fin 52 := ![40,24,1,25,3,5,6,19,8,9,18,34,12,13,14,15,16,17]

def test123 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 18 → Fin 52 := ![40,24,1,2,25,5,6,19,8,9,18,34,12,13,14,15,16,17]

def test124 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 18 → Fin 52 := ![40,24,25,2,3,5,6,19,8,9,18,34,12,13,14,15,16,17]

def test125 : PaidTree.Plan ledger 18 :=
  (.fork r8 1 12 (.endCut face30) (.endCut face69))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 18 → Fin 52 := ![40,24,1,2,3,5,6,19,8,9,18,34,12,13,14,15,16,17]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {5,1,3,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node121 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node122 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node123 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node124 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node125 (by decide +kernel)

def selector127 : Fin 18 → Fin 52 := ![40,24,1,2,19,5,6,7,8,9,18,34,12,13,14,15,16,17]

def test127 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 18 → Fin 52 := ![40,24,1,2,3,25,6,7,8,9,19,34,12,13,14,15,16,17]

def test128 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 18 → Fin 52 := ![40,24,1,25,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test129 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 18 → Fin 52 := ![40,25,1,2,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test130 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 18 → Fin 52 := ![40,24,1,2,25,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test131 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 18 → Fin 52 := ![40,24,25,41,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test132 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 18 → Fin 52 := ![40,24,25,2,3,41,6,7,8,9,19,34,12,13,14,15,16,17]

def test133 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 18 → Fin 52 := ![40,24,25,2,41,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test134 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 18 → Fin 52 := ![40,24,25,2,3,5,6,41,8,9,19,34,12,13,14,15,16,17]

def test135 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 18 → Fin 52 := ![40,41,25,2,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

def test136 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 18 → Fin 52 := ![40,24,25,2,3,5,6,7,8,9,19,41,12,13,14,15,16,17]

def test137 : PaidTree.Plan ledger 18 :=
  (.endCut face71)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 18 → Fin 52 := ![40,24,25,2,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

theorem node138 : Proves ledger selector138 := by
  refine divide (g := {3,5,4,7,1,11}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 41) node132 (by decide +kernel)
  · exact take_child (i := 5) (t := 41) node133 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node134 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node135 (by decide +kernel)
  · exact take_child (i := 1) (t := 41) node136 (by decide +kernel)
  · exact take_child (i := 11) (t := 41) node137 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
