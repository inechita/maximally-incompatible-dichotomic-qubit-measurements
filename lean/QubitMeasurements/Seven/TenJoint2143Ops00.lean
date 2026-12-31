import QubitMeasurements.Seven.TenJoint2143Cut00
import QubitMeasurements.Seven.TenJoint2143Cut01
import QubitMeasurements.Seven.TenJoint2143Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 14 → Fin 59 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test0 : PaidTree.Plan ledger 14 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 14 → Fin 59 := ![14,0,19,3,4,5,6,7,8,9,10,11,12,13]

def test1 : PaidTree.Plan ledger 14 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,7,8,19,10,11,12,13]

def test2 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face30) (.endCut face30))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,19,7,8,9,10,11,12,13]

def test3 : PaidTree.Plan ledger 14 :=
  (.endCut face49)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 14 → Fin 59 := ![14,0,21,3,4,5,6,19,8,9,10,11,12,13]

def test4 : PaidTree.Plan ledger 14 :=
  (.endCut face1)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 14 → Fin 59 := ![14,0,15,3,4,21,6,19,8,9,10,11,12,13]

def test5 : PaidTree.Plan ledger 14 :=
  (.endCut face54)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,19,8,21,10,11,12,13]

def test6 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,19,21,9,10,11,12,13]

def test7 : PaidTree.Plan ledger 14 :=
  (.endCut face12)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,21,19,8,9,10,11,12,13]

def test8 : PaidTree.Plan ledger 14 :=
  (.endCut face49)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 14 → Fin 59 := ![14,0,15,21,4,5,6,19,8,9,10,11,12,13]

def test9 : PaidTree.Plan ledger 14 :=
  (.endCut face47)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,19,8,9,10,11,12,13]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {2,5,9,8,6,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node4 (by decide +kernel)
  · exact take_child (i := 5) (t := 21) node5 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node6 (by decide +kernel)
  · exact take_child (i := 8) (t := 21) node7 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node8 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node9 (by decide +kernel)

def selector11 : Fin 14 → Fin 59 := ![14,0,15,3,4,19,6,7,8,9,10,11,12,13]

def test11 : PaidTree.Plan ledger 14 :=
  (.fork r1 12 8 (.endCut face8) (.endCut face8))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 14 → Fin 59 := ![14,0,17,3,4,5,6,7,19,9,10,11,12,13]

def test12 : PaidTree.Plan ledger 14 :=
  (.endCut face9)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,17,7,19,9,10,11,12,13]

def test13 : PaidTree.Plan ledger 14 :=
  (.endCut face10)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,7,19,17,10,11,12,13]

def test14 : PaidTree.Plan ledger 14 :=
  (.endCut face11)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,17,19,9,10,11,12,13]

def test15 : PaidTree.Plan ledger 14 :=
  (.endCut face12)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 14 → Fin 59 := ![14,0,15,3,4,17,6,7,19,9,10,11,12,13]

def test16 : PaidTree.Plan ledger 14 :=
  (.endCut face13)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,7,19,9,10,11,12,13]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {2,6,9,7,5}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node12 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node13 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node14 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node15 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node16 (by decide +kernel)

def selector18 : Fin 14 → Fin 59 := ![14,0,23,19,4,5,6,7,8,9,10,11,12,13]

def test18 : PaidTree.Plan ledger 14 :=
  (.endCut face1)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 14 → Fin 59 := ![14,0,15,19,4,5,6,7,8,23,10,11,12,13]

def test19 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 14 → Fin 59 := ![14,0,15,19,4,5,6,23,8,9,10,11,12,13]

def test20 : PaidTree.Plan ledger 14 :=
  (.endCut face47)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 14 → Fin 59 := ![14,0,15,19,23,5,6,7,8,9,10,11,12,13]

def test21 : PaidTree.Plan ledger 14 :=
  (.endCut face15)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 14 → Fin 59 := ![14,0,15,19,4,5,6,7,8,9,10,11,12,13]

theorem node22 : Proves ledger selector22 := by
  refine divide (g := {2,9,7,4}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node18 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node19 (by decide +kernel)
  · exact take_child (i := 7) (t := 23) node20 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node21 (by decide +kernel)

def selector23 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,18,7,8,9,10,11,12,13]

def test23 : PaidTree.Plan ledger 14 :=
  (.endCut face49)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 14 → Fin 59 := ![14,0,18,3,19,5,6,7,8,9,10,11,12,13]

def test24 : PaidTree.Plan ledger 14 :=
  (.endCut face1)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,6,7,8,18,10,11,12,13]

def test25 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,6,18,8,9,10,11,12,13]

def test26 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face16) (.endCut face17))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 14 → Fin 59 := ![14,0,15,3,19,18,6,7,8,9,10,11,12,13]

def test27 : PaidTree.Plan ledger 14 :=
  (.endCut face18)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,24,7,18,9,10,11,12,13]

def test28 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 14 → Fin 59 := ![14,0,24,3,19,5,6,7,18,9,10,11,12,13]

def test29 : PaidTree.Plan ledger 14 :=
  (.endCut face20)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 14 → Fin 59 := ![14,0,15,3,19,24,6,7,18,9,10,11,12,13]

def test30 : PaidTree.Plan ledger 14 :=
  (.endCut face21)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,6,7,18,9,10,11,12,13]

theorem node31 : Proves ledger selector31 := by
  refine divide (g := {6,2,5}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node28 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node29 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node30 (by decide +kernel)

def selector32 : Fin 14 → Fin 59 := ![14,0,15,3,19,5,6,7,8,9,10,11,12,13]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {6,2,9,7,5,8}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node23 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node24 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node25 (by decide +kernel)
  · exact take_child (i := 7) (t := 18) node26 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node27 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node31 (by decide +kernel)

def selector33 : Fin 14 → Fin 59 := ![14,0,15,3,4,5,6,7,8,9,10,11,12,13]

theorem node33 : Proves ledger selector33 := by
  refine divide (g := {2,9,6,7,5,8,3,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 19) node1 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node2 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node3 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node10 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node11 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node17 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node22 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node32 (by decide +kernel)

def selector34 : Fin 14 → Fin 59 := ![25,0,1,3,4,5,6,7,8,9,10,11,12,13]

def test34 : PaidTree.Plan ledger 14 :=
  (.fork r2 2 0 (.endCut face22) (.endCut face0))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 14 → Fin 59 := ![15,0,1,3,16,26,6,7,8,27,10,11,12,13]

def test35 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 14 → Fin 59 := ![15,0,1,3,16,5,26,7,8,27,10,11,12,13]

def test36 : PaidTree.Plan ledger 14 :=
  (.endCut face34)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 14 → Fin 59 := ![15,0,1,3,16,5,6,26,8,27,10,11,12,13]

def test37 : PaidTree.Plan ledger 14 :=
  (.endCut face53)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 14 → Fin 59 := ![15,0,1,26,16,5,6,7,8,27,10,11,12,13]

def test38 : PaidTree.Plan ledger 14 :=
  (.endCut face119)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 14 → Fin 59 := ![15,0,1,3,16,5,6,7,8,26,10,11,12,13]

def test39 : PaidTree.Plan ledger 14 :=
  (.endCut face28)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 14 → Fin 59 := ![15,0,1,3,16,5,6,7,8,27,10,11,12,13]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {5,6,7,3,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 26) node35 (by decide +kernel)
  · exact take_child (i := 6) (t := 26) node36 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node37 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node38 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node39 (by decide +kernel)

def selector41 : Fin 14 → Fin 59 := ![15,0,1,3,4,5,6,7,8,25,10,11,12,13]

def test41 : PaidTree.Plan ledger 14 :=
  (.fork r4 4 2 (.fork r3 9 2 (.proved selector40 node40) (.endCut face29)) (.endCut face30))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 14 → Fin 59 := ![24,0,27,3,25,5,6,7,8,28,10,11,12,13]

def test42 : PaidTree.Plan ledger 14 :=
  (.endCut face29)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 14 → Fin 59 := ![28,0,27,3,25,5,6,7,8,9,10,11,12,13]

def test43 : PaidTree.Plan ledger 14 :=
  (.endCut face22)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 14 → Fin 59 := ![24,0,27,28,25,5,6,7,8,9,10,11,12,13]

def test44 : PaidTree.Plan ledger 14 :=
  (.endCut face32)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 14 → Fin 59 := ![24,0,27,3,25,5,6,7,8,9,10,11,12,13]

theorem node45 : Proves ledger selector45 := by
  refine divide (g := {9,0,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 28) node42 (by decide +kernel)
  · exact take_child (i := 0) (t := 28) node43 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node44 (by decide +kernel)

def selector46 : Fin 14 → Fin 59 := ![24,0,1,3,25,5,6,7,8,9,10,11,12,13]

def test46 : PaidTree.Plan ledger 14 :=
  (.fork r3 4 2 (.endCut face31) (.proved selector45 node45))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,24,29,8,9,10,11,12,13]

def test47 : PaidTree.Plan ledger 14 :=
  (.endCut face53)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,29,7,8,9,10,11,12,13]

def test48 : PaidTree.Plan ledger 14 :=
  (.endCut face34)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,24,7,8,29,10,11,12,13]

def test49 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 14 → Fin 59 := ![15,0,1,29,25,5,24,7,8,9,10,11,12,13]

def test50 : PaidTree.Plan ledger 14 :=
  (.endCut face119)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 14 → Fin 59 := ![29,0,1,21,25,5,24,7,8,9,10,11,12,13]

def test51 : PaidTree.Plan ledger 14 :=
  (.endCut face119)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 14 → Fin 59 := ![29,0,1,3,25,5,21,7,8,9,10,11,12,13]

def test52 : PaidTree.Plan ledger 14 :=
  (.endCut face34)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 14 → Fin 59 := ![29,0,1,3,25,5,24,7,8,21,10,11,12,13]

def test53 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 14 → Fin 59 := ![29,0,1,3,25,5,24,7,21,9,10,11,12,13]

def test54 : PaidTree.Plan ledger 14 :=
  (.endCut face96)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 14 → Fin 59 := ![29,0,1,3,25,5,24,7,8,9,10,11,12,13]

theorem node55 : Proves ledger selector55 := by
  refine divide (g := {3,6,9,8}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 21) node51 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node52 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node53 (by decide +kernel)
  · exact take_child (i := 8) (t := 21) node54 (by decide +kernel)

def selector56 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,24,7,29,9,10,11,12,13]

def test56 : PaidTree.Plan ledger 14 :=
  (.endCut face96)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,24,7,8,9,10,11,12,13]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {7,6,9,3,0,8}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 29) node47 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node48 (by decide +kernel)
  · exact take_child (i := 9) (t := 29) node49 (by decide +kernel)
  · exact take_child (i := 3) (t := 29) node50 (by decide +kernel)
  · exact take_child (i := 0) (t := 29) node55 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node56 (by decide +kernel)

def selector58 : Fin 14 → Fin 59 := ![15,0,1,3,25,30,6,7,8,9,10,11,12,13]

def test58 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 14 → Fin 59 := ![15,0,1,3,25,24,6,30,8,9,10,11,12,13]

def test59 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 14 → Fin 59 := ![15,0,1,3,25,24,6,7,30,9,10,11,12,13]

def test60 : PaidTree.Plan ledger 14 :=
  (.endCut face41)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 14 → Fin 59 := ![15,0,1,3,25,24,6,7,8,9,10,11,12,13]

theorem node61 : Proves ledger selector61 := by
  refine divide (g := {5,7,8}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node58 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node59 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node60 (by decide +kernel)

def selector62 : Fin 14 → Fin 59 := ![15,0,1,3,25,5,6,7,8,9,10,11,12,13]

theorem node62 : Proves ledger selector62 := by
  refine divide (g := {0,6,5}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 24) node46 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node57 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node61 (by decide +kernel)

def selector63 : Fin 14 → Fin 59 := ![15,0,1,3,4,5,6,7,8,9,10,11,12,13]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {0,9,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 25) node34 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node41 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node62 (by decide +kernel)

def selector64 : Fin 14 → Fin 59 := ![14,0,1,3,4,5,6,7,8,9,10,11,12,13]

def test64 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.proved selector33 node33) (.proved selector63 node63))

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 14 → Fin 59 := ![14,0,25,2,4,5,6,7,8,9,10,11,12,13]

def test65 : PaidTree.Plan ledger 14 :=
  (.endCut face42)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 14 → Fin 59 := ![14,0,15,2,4,5,6,7,8,25,10,11,12,13]

def test66 : PaidTree.Plan ledger 14 :=
  (.endCut face46)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 14 → Fin 59 := ![14,0,15,2,25,5,6,7,8,9,10,11,12,13]

def test67 : PaidTree.Plan ledger 14 :=
  (.endCut face15)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 14 → Fin 59 := ![14,0,15,2,4,5,6,7,8,9,10,11,12,13]

theorem node68 : Proves ledger selector68 := by
  refine divide (g := {2,9,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 25) node65 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node66 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node67 (by decide +kernel)

def selector69 : Fin 14 → Fin 59 := ![31,0,16,2,4,5,6,7,8,9,10,11,12,13]

def test69 : PaidTree.Plan ledger 14 :=
  (.endCut face0)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 14 → Fin 59 := ![15,0,16,2,4,5,6,7,8,31,10,11,12,13]

def test70 : PaidTree.Plan ledger 14 :=
  (.endCut face46)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 14 → Fin 59 := ![15,0,16,2,4,5,6,31,8,9,10,11,12,13]

def test71 : PaidTree.Plan ledger 14 :=
  (.endCut face47)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 14 → Fin 59 := ![15,0,16,2,31,5,6,7,8,9,10,11,12,13]

def test72 : PaidTree.Plan ledger 14 :=
  (.endCut face119)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 14 → Fin 59 := ![15,0,16,2,4,5,31,7,8,9,10,11,12,13]

def test73 : PaidTree.Plan ledger 14 :=
  (.endCut face48)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 14 → Fin 59 := ![15,0,16,2,4,5,6,7,8,9,10,11,12,13]

theorem node74 : Proves ledger selector74 := by
  refine divide (g := {0,9,7,4,6}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 31) node69 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node70 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node71 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node72 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node73 (by decide +kernel)

def selector75 : Fin 14 → Fin 59 := ![14,0,1,2,4,5,6,7,8,9,10,11,12,13]

def test75 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.proved selector68 node68) (.fork r4 4 2 (.endCut face119) (.proved selector74 node74)))

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 14 → Fin 59 := ![14,0,1,2,3,4,5,7,8,9,10,11,12,13]

def test76 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face48) (.endCut face49)) (.fork r4 5 2 (.fork r7 12 4 (.fork r6 4 3 (.endCut face119) (.endCut face34)) (.endCut face119)) (.fork r6 4 3 (.endCut face48) (.endCut face49))))

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 14 → Fin 59 := ![33,0,16,16,3,4,5,6,8,9,10,11,12,13]

def test77 : PaidTree.Plan ledger 14 :=
  (.endCut face0)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 14 → Fin 59 := ![15,0,16,16,3,4,33,6,8,9,10,11,12,13]

def test78 : PaidTree.Plan ledger 14 :=
  (.endCut face54)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 14 → Fin 59 := ![15,0,16,16,3,4,5,6,33,9,10,11,12,13]

def test79 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 14 → Fin 59 := ![15,0,16,16,3,4,5,6,8,33,10,11,12,13]

def test80 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 14 → Fin 59 := ![15,0,16,16,33,4,5,6,8,9,10,11,12,13]

def test81 : PaidTree.Plan ledger 14 :=
  (.endCut face47)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 14 → Fin 59 := ![15,0,16,16,3,4,5,6,8,9,10,11,12,13]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {0,6,8,9,4}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node77 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node78 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node79 (by decide +kernel)
  · exact take_child (i := 9) (t := 33) node80 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node81 (by decide +kernel)

def selector83 : Fin 14 → Fin 59 := ![14,0,1,2,3,4,5,6,8,9,10,11,12,13]

def test83 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face47) (.fork r0 11 8 (.endCut face51) (.endCut face12))) (.fork r6 4 3 (.fork r4 5 2 (.endCut face119) (.endCut face47)) (.fork r4 5 2 (.endCut face53) (.proved selector82 node82))))

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 14 → Fin 59 := ![14,0,1,2,3,4,5,6,7,8,10,11,12,13]

def test84 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face46) (.endCut face30)) (.fork r4 5 2 (.fork r6 4 3 (.endCut face119) (.endCut face28)) (.endCut face58)))

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 14 → Fin 59 := ![34,1,2,3,4,5,6,7,8,9,35,11,12,13]

def test85 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 14 → Fin 59 := ![14,34,41,3,4,5,6,7,8,9,35,11,12,13]

def test86 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,7,8,41,35,11,12,13]

def test87 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,41,8,9,35,11,12,13]

def test88 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face128) (.fork r8 13 11 (.endCut face128) (.endCut face128)))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,41,7,8,9,35,11,12,13]

def test89 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face124) (.endCut face124))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 14 → Fin 59 := ![14,34,15,3,4,41,6,7,8,9,35,11,12,13]

def test90 : PaidTree.Plan ledger 14 :=
  (.fork r9 12 2 (.endCut face66) (.endCut face60))

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,7,8,37,35,11,12,13]

def test91 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,37,8,9,35,11,12,13]

def test92 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face128) (.endCut face128))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 14 → Fin 59 := ![14,34,37,3,41,5,6,7,8,9,35,11,12,13]

def test93 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,37,7,8,9,35,11,12,13]

def test94 : PaidTree.Plan ledger 14 :=
  (.fork r0 11 8 (.endCut face124) (.endCut face124))

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 14 → Fin 59 := ![14,34,15,3,41,37,6,7,8,9,35,11,12,13]

def test95 : PaidTree.Plan ledger 14 :=
  (.endCut face66)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 14 → Fin 59 := ![14,34,15,37,41,5,6,7,8,9,35,11,12,13]

def test96 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,7,37,17,35,11,12,13]

def test97 : PaidTree.Plan ledger 14 :=
  (.fork r10 9 3 (.endCut face90) (.endCut face78))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,17,37,9,35,11,12,13]

def test98 : PaidTree.Plan ledger 14 :=
  (.fork r11 7 2 (.endCut face70) (.endCut face71))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 14 → Fin 59 := ![14,34,17,3,41,5,6,7,37,9,35,11,12,13]

def test99 : PaidTree.Plan ledger 14 :=
  (.fork r12 3 2 (.endCut face72) (.endCut face60))

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 14 → Fin 59 := ![14,34,15,3,41,17,6,7,37,9,35,11,12,13]

def test100 : PaidTree.Plan ledger 14 :=
  (.fork r10 5 3 (.endCut face76) (.endCut face74))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,17,7,37,9,35,11,12,13]

def test101 : PaidTree.Plan ledger 14 :=
  (.fork r10 6 3 (.endCut face67) (.endCut face75))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,7,37,9,35,11,12,13]

theorem node102 : Proves ledger selector102 := by
  refine divide (g := {9,7,2,5,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node97 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node98 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node99 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node100 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node101 (by decide +kernel)

def selector103 : Fin 14 → Fin 59 := ![14,34,15,3,41,5,6,7,8,9,35,11,12,13]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {9,7,2,6,5,3,8}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node91 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node92 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node93 (by decide +kernel)
  · exact take_child (i := 6) (t := 37) node94 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node95 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node96 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node102 (by decide +kernel)

def selector104 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,7,41,36,35,11,12,13]

def test104 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 14 → Fin 59 := ![14,34,36,3,4,5,6,7,41,9,35,11,12,13]

def test105 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 14 → Fin 59 := ![14,34,15,3,4,36,6,7,41,9,35,11,12,13]

def test106 : PaidTree.Plan ledger 14 :=
  (.endCut face76)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,36,41,9,35,11,12,13]

def test107 : PaidTree.Plan ledger 14 :=
  (.endCut face128)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,36,7,41,9,35,11,12,13]

def test108 : PaidTree.Plan ledger 14 :=
  (.endCut face124)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 14 → Fin 59 := ![14,34,15,3,36,5,6,17,41,9,35,11,12,13]

def test109 : PaidTree.Plan ledger 14 :=
  (.fork r10 7 3 (.endCut face70) (.endCut face77))

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 14 → Fin 59 := ![14,34,15,3,36,5,17,7,41,9,35,11,12,13]

def test110 : PaidTree.Plan ledger 14 :=
  (.fork r10 6 3 (.endCut face67) (.endCut face75))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 14 → Fin 59 := ![14,34,15,3,36,5,6,7,41,17,35,11,12,13]

def test111 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 14 → Fin 59 := ![14,34,17,3,36,5,6,7,41,9,35,11,12,13]

def test112 : PaidTree.Plan ledger 14 :=
  (.fork r14 2 1 (.endCut face79) (.fork r13 3 1 (.endCut face72) (.endCut face80)))

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 14 → Fin 59 := ![14,34,15,3,36,17,6,7,41,9,35,11,12,13]

def test113 : PaidTree.Plan ledger 14 :=
  (.fork r10 5 3 (.endCut face76) (.endCut face74))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 14 → Fin 59 := ![14,34,15,3,36,5,6,7,41,9,35,11,12,13]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {7,6,9,2,5}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 17) node109 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node110 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node111 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node112 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node113 (by decide +kernel)

def selector115 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,7,41,9,35,11,12,13]

theorem node115 : Proves ledger selector115 := by
  refine divide (g := {9,2,5,7,6,4}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 36) node104 (by decide +kernel)
  · exact take_child (i := 2) (t := 36) node105 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node106 (by decide +kernel)
  · exact take_child (i := 7) (t := 36) node107 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node108 (by decide +kernel)
  · exact take_child (i := 4) (t := 36) node114 (by decide +kernel)

def selector116 : Fin 14 → Fin 59 := ![14,34,15,3,4,5,6,7,8,9,35,11,12,13]

theorem node116 : Proves ledger selector116 := by
  refine divide (g := {2,9,7,6,5,4,8}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 41) node86 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node87 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node88 (by decide +kernel)
  · exact take_child (i := 6) (t := 41) node89 (by decide +kernel)
  · exact take_child (i := 5) (t := 41) node90 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node103 (by decide +kernel)
  · exact take_child (i := 8) (t := 41) node115 (by decide +kernel)

def selector117 : Fin 14 → Fin 59 := ![42,34,1,3,16,5,6,7,8,9,35,11,12,13]

def test117 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 14 → Fin 59 := ![15,34,1,3,16,42,6,7,8,9,35,11,12,13]

def test118 : PaidTree.Plan ledger 14 :=
  (.endCut face93)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 14 → Fin 59 := ![15,34,1,3,16,5,6,7,8,42,35,11,12,13]

def test119 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 14 → Fin 59 := ![15,34,1,3,16,5,6,42,8,9,35,11,12,13]

def test120 : PaidTree.Plan ledger 14 :=
  (.endCut face84)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 14 → Fin 59 := ![15,34,1,3,16,5,42,7,8,9,35,11,12,13]

def test121 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 14 → Fin 59 := ![15,34,1,3,42,18,6,7,8,9,35,11,12,13]

def test122 : PaidTree.Plan ledger 14 :=
  (.endCut face93)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 14 → Fin 59 := ![18,34,1,3,42,5,6,7,8,9,35,11,12,13]

def test123 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,6,7,8,18,35,11,12,13]

def test124 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,18,7,8,9,35,11,12,13]

def test125 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,6,18,8,9,35,11,12,13]

def test126 : PaidTree.Plan ledger 14 :=
  (.endCut face84)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 14 → Fin 59 := ![43,34,1,3,42,5,6,7,18,9,35,11,12,13]

def test127 : PaidTree.Plan ledger 14 :=
  (.endCut face86)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 14 → Fin 59 := ![15,34,1,3,42,43,6,7,18,9,35,11,12,13]

def test128 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,6,43,18,9,35,11,12,13]

def test129 : PaidTree.Plan ledger 14 :=
  (.fork r15 7 3 (.endCut face84) (.endCut face88))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,43,7,18,9,35,11,12,13]

def test130 : PaidTree.Plan ledger 14 :=
  (.endCut face89)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
