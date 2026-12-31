import QubitMeasurements.Seven.TenJoint534Cut00
import QubitMeasurements.Seven.TenJoint534Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 30 := ![15,1,2,17,4,5,6,7,8,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 30 := ![17,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 30 := ![15,1,2,3,4,5,6,17,8,9,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.endCut face2)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 30 := ![15,17,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test3 : PaidTree.Plan ledger 15 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 15 → Fin 30 := ![15,1,17,3,4,5,6,7,8,9,10,11,12,13,14]

def test4 : PaidTree.Plan ledger 15 :=
  (.endCut face4)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 15 → Fin 30 := ![15,1,2,3,4,5,6,7,17,9,10,11,12,13,14]

def test5 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 15 → Fin 30 := ![15,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {3,0,7,1,2,8}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node0 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node1 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node2 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node3 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node4 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node5 (by decide +kernel)

def selector7 : Fin 15 → Fin 30 := ![16,1,2,18,4,5,6,7,8,9,15,11,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 30 := ![16,1,2,3,4,5,6,18,8,9,15,11,12,13,14]

def test8 : PaidTree.Plan ledger 15 :=
  (.endCut face2)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 15 → Fin 30 := ![16,1,2,3,4,5,6,7,8,9,18,11,12,13,14]

def test9 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 30 := ![16,18,2,3,4,5,6,7,8,9,15,11,12,13,14]

def test10 : PaidTree.Plan ledger 15 :=
  (.endCut face3)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 30 := ![16,1,18,3,4,5,6,7,8,9,15,11,12,13,14]

def test11 : PaidTree.Plan ledger 15 :=
  (.endCut face4)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 30 := ![16,1,2,3,4,5,6,7,8,9,15,18,12,13,14]

def test12 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 15 → Fin 30 := ![16,1,2,3,4,5,6,7,18,9,15,11,12,13,14]

def test13 : PaidTree.Plan ledger 15 :=
  (.endCut face6)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 30 := ![16,1,2,3,4,5,6,7,8,9,15,11,12,13,14]

theorem node14 : Proves ledger selector14 := by
  refine divide (g := {3,7,10,1,2,11,8}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 18) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 18) node8 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node9 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node10 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node11 (by decide +kernel)
  · exact take_child (i := 11) (t := 18) node12 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node13 (by decide +kernel)

def selector15 : Fin 15 → Fin 30 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test15 : PaidTree.Plan ledger 15 :=
  (.fork r1 0 10 (.proved selector6 node6) (.fork r0 8 0 (.endCut face6) (.proved selector14 node14)))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 15 → Fin 30 := ![19,0,1,3,4,5,6,7,8,9,10,11,12,13,14]

def test16 : PaidTree.Plan ledger 15 :=
  (.fork r1 1 10 (.fork r2 0 9 (.endCut face4) (.endCut face9)) (.endCut face10))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 15 → Fin 30 := ![19,0,1,2,4,5,6,7,8,9,10,11,12,13,14]

def test17 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,8,9,10,11,12,13,14]

def test18 : PaidTree.Plan ledger 15 :=
  (.fork r1 1 10 (.fork r3 9 0 (.endCut face12) (.endCut face2)) (.endCut face13))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,24,8,15,11,12,13,14]

def test19 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,8,24,11,12,13,14]

def test20 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 30 := ![19,0,24,2,3,4,5,6,7,8,15,11,12,13,14]

def test21 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 30 := ![19,0,1,2,24,4,5,6,7,8,15,11,12,13,14]

def test22 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 15 → Fin 30 := ![19,0,1,24,3,4,5,6,7,8,15,11,12,13,14]

def test23 : PaidTree.Plan ledger 15 :=
  (.endCut face10)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,16,25,24,12,13,14]

def test24 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 15 → Fin 30 := ![19,0,1,25,3,4,5,6,7,16,15,24,12,13,14]

def test25 : PaidTree.Plan ledger 15 :=
  (.endCut face20)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 15 → Fin 30 := ![19,0,25,2,3,4,5,6,7,16,15,24,12,13,14]

def test26 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,16,15,24,12,13,14]

theorem node27 : Proves ledger selector27 := by
  refine divide (g := {10,3,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 25) node24 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node25 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node26 (by decide +kernel)

def selector28 : Fin 15 → Fin 30 := ![19,16,1,2,3,4,5,6,7,8,22,24,12,13,14]

def test28 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 15 → Fin 30 := ![19,16,1,22,3,4,5,6,7,8,15,24,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 30 := ![19,16,1,2,22,4,5,6,7,8,15,24,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 30 := ![19,16,1,2,3,4,5,6,22,8,15,24,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 30 := ![19,16,22,2,3,4,5,6,7,8,15,24,12,13,14]

def test32 : PaidTree.Plan ledger 15 :=
  (.endCut face37)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 15 → Fin 30 := ![22,16,1,2,3,4,5,6,7,8,15,24,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 30 := ![19,16,1,2,3,4,5,6,7,8,15,24,12,13,14]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {10,3,4,8,2,0}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node28 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node29 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node30 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node31 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node32 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node33 (by decide +kernel)

def selector35 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,8,15,24,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.fork r0 9 1 (.proved selector27 node27) (.proved selector34 node34))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 15 → Fin 30 := ![24,16,1,2,18,4,5,6,7,8,15,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 30 := ![24,16,1,2,3,4,5,6,18,8,15,11,12,13,14]

def test37 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 15 → Fin 30 := ![24,16,1,2,3,4,5,6,7,8,18,11,12,13,14]

def test38 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 15 → Fin 30 := ![24,16,18,2,3,4,5,6,7,8,15,11,12,13,14]

def test39 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 15 → Fin 30 := ![24,16,1,18,3,4,5,6,7,8,15,11,12,13,14]

def test40 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 15 → Fin 30 := ![24,16,1,2,3,4,5,6,7,8,15,18,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 30 := ![24,16,1,2,3,4,5,6,7,18,15,11,12,13,14]

def test42 : PaidTree.Plan ledger 15 :=
  (.endCut face6)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 15 → Fin 30 := ![24,16,1,2,3,4,5,6,7,8,15,11,12,13,14]

theorem node43 : Proves ledger selector43 := by
  refine divide (g := {4,8,10,2,3,11,9}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 18) node36 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node37 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node38 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node39 (by decide +kernel)
  · exact take_child (i := 3) (t := 18) node40 (by decide +kernel)
  · exact take_child (i := 11) (t := 18) node41 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node42 (by decide +kernel)

def selector44 : Fin 15 → Fin 30 := ![24,0,1,2,3,4,5,6,7,8,15,11,12,13,14]

def test44 : PaidTree.Plan ledger 15 :=
  (.fork r0 9 1 (.endCut face6) (.proved selector43 node43))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 15 → Fin 30 := ![19,0,1,2,3,24,5,6,7,16,20,11,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.endCut face26)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 15 → Fin 30 := ![19,0,20,2,3,24,5,6,7,16,15,11,12,13,14]

def test46 : PaidTree.Plan ledger 15 :=
  (.endCut face27)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 15 → Fin 30 := ![19,0,1,2,3,24,5,6,20,16,15,11,12,13,14]

def test47 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 15 → Fin 30 := ![19,0,1,2,20,24,5,6,7,16,15,11,12,13,14]

def test48 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 15 → Fin 30 := ![19,0,1,20,3,24,5,6,7,16,15,11,12,13,14]

def test49 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 15 → Fin 30 := ![19,0,1,2,3,24,5,6,7,16,15,11,12,13,14]

theorem node50 : Proves ledger selector50 := by
  refine divide (g := {10,2,8,4,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 20) node45 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node46 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node47 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node48 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node49 (by decide +kernel)

def selector51 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,8,18,11,12,13,14]

def test51 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 15 → Fin 30 := ![19,16,1,2,18,24,5,6,7,8,15,11,12,13,14]

def test52 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,18,8,15,11,12,13,14]

def test53 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 15 → Fin 30 := ![19,16,18,2,3,24,5,6,7,8,15,11,12,13,14]

def test54 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 15 → Fin 30 := ![19,16,1,18,3,24,5,6,7,8,15,11,12,13,14]

def test55 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,8,17,18,12,13,14]

def test56 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 15 → Fin 30 := ![19,16,1,17,3,24,5,6,7,8,15,18,12,13,14]

def test57 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 15 → Fin 30 := ![19,16,1,2,17,24,5,6,7,8,15,18,12,13,14]

def test58 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,17,8,15,18,12,13,14]

def test59 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 15 → Fin 30 := ![19,16,17,2,3,24,5,6,7,8,15,18,12,13,14]

def test60 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,17,15,18,12,13,14]

def test61 : PaidTree.Plan ledger 15 :=
  (.endCut face31)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,8,15,18,12,13,14]

theorem node62 : Proves ledger selector62 := by
  refine divide (g := {10,3,4,8,2,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 17) node56 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node57 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node58 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node59 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node60 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node61 (by decide +kernel)

def selector63 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,18,20,11,12,13,14]

def test63 : PaidTree.Plan ledger 15 :=
  (.endCut face26)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 15 → Fin 30 := ![19,16,20,2,3,24,5,6,7,18,15,11,12,13,14]

def test64 : PaidTree.Plan ledger 15 :=
  (.endCut face27)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,20,18,15,11,12,13,14]

def test65 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 15 → Fin 30 := ![19,16,1,2,20,24,5,6,7,18,15,11,12,13,14]

def test66 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 15 → Fin 30 := ![19,16,1,20,3,24,5,6,7,18,15,11,12,13,14]

def test67 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,18,15,11,12,13,14]

theorem node68 : Proves ledger selector68 := by
  refine divide (g := {10,2,8,4,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 20) node63 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node64 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node65 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node66 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node67 (by decide +kernel)

def selector69 : Fin 15 → Fin 30 := ![19,16,1,2,3,24,5,6,7,8,15,11,12,13,14]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {10,4,8,2,3,11,9}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 18) node51 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node52 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node53 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node54 (by decide +kernel)
  · exact take_child (i := 3) (t := 18) node55 (by decide +kernel)
  · exact take_child (i := 11) (t := 18) node62 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node68 (by decide +kernel)

def selector70 : Fin 15 → Fin 30 := ![19,0,1,2,3,24,5,6,7,8,15,11,12,13,14]

def test70 : PaidTree.Plan ledger 15 :=
  (.fork r0 9 1 (.proved selector50 node50) (.proved selector69 node69))

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,8,15,11,12,13,14]

theorem node71 : Proves ledger selector71 := by
  refine divide (g := {8,10,2,4,3,11,0,5}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 24) node19 (by decide +kernel)
  · exact take_child (i := 10) (t := 24) node20 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node21 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node22 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node23 (by decide +kernel)
  · exact take_child (i := 11) (t := 24) node35 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node44 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node70 (by decide +kernel)

def selector72 : Fin 15 → Fin 30 := ![19,15,1,2,3,4,5,6,24,8,10,11,12,13,14]

def test72 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 15 → Fin 30 := ![19,15,1,2,24,4,5,6,7,8,10,11,12,13,14]

def test73 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 15 → Fin 30 := ![19,24,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test74 : PaidTree.Plan ledger 15 :=
  (.endCut face34)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 15 → Fin 30 := ![19,15,24,2,3,4,5,6,7,8,10,11,12,13,14]

def test75 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 15 → Fin 30 := ![19,15,1,24,3,4,5,6,7,8,10,11,12,13,14]

def test76 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 15 → Fin 30 := ![19,22,1,2,3,4,5,6,7,8,10,24,12,13,14]

def test77 : PaidTree.Plan ledger 15 :=
  (.endCut face34)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 15 → Fin 30 := ![19,15,1,22,3,4,5,6,7,8,10,24,12,13,14]

def test78 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 15 → Fin 30 := ![19,15,1,2,22,4,5,6,7,8,10,24,12,13,14]

def test79 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 15 → Fin 30 := ![19,15,1,2,3,4,5,6,22,8,10,24,12,13,14]

def test80 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 15 → Fin 30 := ![19,15,22,2,3,4,5,6,7,8,10,24,12,13,14]

def test81 : PaidTree.Plan ledger 15 :=
  (.endCut face37)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 15 → Fin 30 := ![22,15,1,2,3,4,5,6,7,8,10,24,12,13,14]

def test82 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 15 → Fin 30 := ![19,15,1,2,3,4,5,6,7,8,10,24,12,13,14]

theorem node83 : Proves ledger selector83 := by
  refine divide (g := {1,3,4,8,2,0}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 22) node77 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node78 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node79 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node80 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node81 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node82 (by decide +kernel)

def selector84 : Fin 15 → Fin 30 := ![24,15,1,2,17,4,5,6,7,8,10,11,12,13,14]

def test84 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 15 → Fin 30 := ![24,17,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test85 : PaidTree.Plan ledger 15 :=
  (.endCut face34)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 15 → Fin 30 := ![24,15,1,2,3,4,5,6,17,8,10,11,12,13,14]

def test86 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 15 → Fin 30 := ![24,15,17,2,3,4,5,6,7,8,10,11,12,13,14]

def test87 : PaidTree.Plan ledger 15 :=
  (.endCut face35)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 15 → Fin 30 := ![24,15,1,17,3,4,5,6,7,8,10,11,12,13,14]

def test88 : PaidTree.Plan ledger 15 :=
  (.endCut face9)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 15 → Fin 30 := ![24,15,1,2,3,4,5,6,7,17,10,11,12,13,14]

def test89 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 15 → Fin 30 := ![24,15,1,2,3,4,5,6,7,8,10,11,12,13,14]

theorem node90 : Proves ledger selector90 := by
  refine divide (g := {4,1,8,2,3,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node84 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node85 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node86 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node87 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node88 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node89 (by decide +kernel)

def selector91 : Fin 15 → Fin 30 := ![19,15,1,2,20,24,5,6,7,8,10,11,12,13,14]

def test91 : PaidTree.Plan ledger 15 :=
  (.fork r4 11 4 (.endCut face40) (.endCut face41))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 15 → Fin 30 := ![19,15,1,2,3,24,5,6,20,8,10,11,12,13,14]

def test92 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 0 (.endCut face12) (.endCut face42))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 15 → Fin 30 := ![19,20,1,2,3,24,5,6,7,8,10,11,12,13,14]

def test93 : PaidTree.Plan ledger 15 :=
  (.fork r7 1 10 (.endCut face43) (.fork r6 0 10 (.endCut face44) (.endCut face45)))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 15 → Fin 30 := ![19,15,1,20,3,24,5,6,7,8,10,11,12,13,14]

def test94 : PaidTree.Plan ledger 15 :=
  (.fork r5 3 0 (.endCut face9) (.fork r8 11 0 (.endCut face46) (.endCut face47)))

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 15 → Fin 30 := ![19,15,20,2,3,24,5,6,7,8,10,11,12,13,14]

def test95 : PaidTree.Plan ledger 15 :=
  (.fork r9 2 9 (.endCut face35) (.fork r5 2 0 (.endCut face48) (.endCut face49)))

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 15 → Fin 30 := ![19,15,1,2,3,24,5,6,7,8,10,11,12,13,14]

theorem node96 : Proves ledger selector96 := by
  refine divide (g := {4,8,1,3,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 20) node91 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node93 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node94 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node95 (by decide +kernel)

def selector97 : Fin 15 → Fin 30 := ![19,15,1,2,3,4,5,6,7,8,10,11,12,13,14]

theorem node97 : Proves ledger selector97 := by
  refine divide (g := {8,4,1,2,3,11,0,5}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 24) node72 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node73 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node74 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node75 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node76 (by decide +kernel)
  · exact take_child (i := 11) (t := 24) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node90 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node96 (by decide +kernel)

def selector98 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test98 : PaidTree.Plan ledger 15 :=
  (.fork r10 10 1 (.proved selector71 node71) (.proved selector97 node97))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 15 → Fin 30 := ![19,0,1,2,3,4,5,6,7,8,9,11,12,13,14]

def test99 : PaidTree.Plan ledger 15 :=
  (.endCut face15)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 15 → Fin 30 := ![28,0,1,2,3,4,5,6,7,8,9,10,29,12,13]

def test100 : PaidTree.Plan ledger 15 :=
  (.fork r1 1 11 (.endCut face38) (.fork r0 9 1 (.endCut face50) (.endCut face38)))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 15 → Fin 30 := ![28,19,0,1,3,4,5,6,7,8,9,10,29,12,13]

def test101 : PaidTree.Plan ledger 15 :=
  (.fork r1 2 11 (.fork r2 1 10 (.endCut face38) (.endCut face22)) (.endCut face51))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 15 → Fin 30 := ![28,19,0,1,2,4,5,6,7,8,9,10,29,12,13]

def test102 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 15 → Fin 30 := ![28,19,0,1,2,3,4,5,6,8,9,10,29,12,13]

def test103 : PaidTree.Plan ledger 15 :=
  (.fork r10 11 2 (.endCut face52) (.fork r2 1 10 (.endCut face38) (.endCut face53)))

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 15 → Fin 30 := ![28,19,22,1,2,3,4,5,6,7,8,10,29,12,13]

def test104 : PaidTree.Plan ledger 15 :=
  (.endCut face54)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 15 → Fin 30 := ![28,19,15,1,22,3,4,5,6,7,8,10,29,12,13]

def test105 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 15 → Fin 30 := ![28,19,15,1,2,22,4,5,6,7,8,10,29,12,13]

def test106 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 15 → Fin 30 := ![28,19,15,1,2,3,4,5,6,22,8,10,29,12,13]

def test107 : PaidTree.Plan ledger 15 :=
  (.endCut face53)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 15 → Fin 30 := ![28,19,15,22,2,3,4,5,6,7,8,10,29,12,13]

def test108 : PaidTree.Plan ledger 15 :=
  (.endCut face37)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 15 → Fin 30 := ![28,22,15,1,2,3,4,5,6,7,8,10,29,12,13]

def test109 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 15 → Fin 30 := ![28,19,15,1,2,3,4,5,6,7,8,10,29,12,13]

theorem node110 : Proves ledger selector110 := by
  refine divide (g := {2,4,5,9,3,1}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node104 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node105 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node106 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node107 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node108 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node109 (by decide +kernel)

def selector111 : Fin 15 → Fin 30 := ![28,19,0,1,2,3,4,5,6,7,16,25,29,12,13]

def test111 : PaidTree.Plan ledger 15 :=
  (.endCut face56)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 15 → Fin 30 := ![28,19,0,1,25,3,4,5,6,7,16,15,29,12,13]

def test112 : PaidTree.Plan ledger 15 :=
  (.endCut face20)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 15 → Fin 30 := ![28,19,0,25,2,3,4,5,6,7,16,15,29,12,13]

def test113 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 15 → Fin 30 := ![28,19,0,1,2,3,4,5,6,7,16,15,29,12,13]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {11,4,3}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node111 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node112 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node113 (by decide +kernel)

def selector115 : Fin 15 → Fin 30 := ![28,19,16,1,2,3,4,5,6,7,8,22,29,12,13]

def test115 : PaidTree.Plan ledger 15 :=
  (.endCut face58)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 15 → Fin 30 := ![28,19,16,1,22,3,4,5,6,7,8,15,29,12,13]

def test116 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 15 → Fin 30 := ![28,19,16,1,2,22,4,5,6,7,8,15,29,12,13]

def test117 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 15 → Fin 30 := ![28,19,16,1,2,3,4,5,6,22,8,15,29,12,13]

def test118 : PaidTree.Plan ledger 15 :=
  (.endCut face53)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 15 → Fin 30 := ![28,19,16,22,2,3,4,5,6,7,8,15,29,12,13]

def test119 : PaidTree.Plan ledger 15 :=
  (.endCut face37)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 15 → Fin 30 := ![28,22,16,1,2,3,4,5,6,7,8,15,29,12,13]

def test120 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 15 → Fin 30 := ![28,19,16,1,2,3,4,5,6,7,8,15,29,12,13]

theorem node121 : Proves ledger selector121 := by
  refine divide (g := {11,4,5,9,3,1}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 22) node115 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node116 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node117 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node118 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node119 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node120 (by decide +kernel)

def selector122 : Fin 15 → Fin 30 := ![28,19,0,1,2,3,4,5,6,7,8,10,29,12,13]

def test122 : PaidTree.Plan ledger 15 :=
  (.fork r1 2 11 (.proved selector110 node110) (.fork r0 10 2 (.proved selector114 node114) (.proved selector121 node121)))

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 15 → Fin 30 := ![28,19,0,1,2,3,4,5,6,7,8,9,29,12,13]

def test123 : PaidTree.Plan ledger 15 :=
  (.endCut face58)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
