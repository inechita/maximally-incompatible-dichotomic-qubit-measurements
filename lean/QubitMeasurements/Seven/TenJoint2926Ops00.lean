import QubitMeasurements.Seven.TenJoint2926Cut00
import QubitMeasurements.Seven.TenJoint2926Cut01
import QubitMeasurements.Seven.TenJoint2926Cut02
import QubitMeasurements.Seven.TenJoint2926Cut03
import QubitMeasurements.Seven.TenJoint2926Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 16 → Fin 121 := ![0,1,26,17,4,16,6,7,8,9,24,11,12,13,14,23]

def test0 : PaidTree.Plan ledger 16 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 16 → Fin 121 := ![0,26,2,17,4,16,6,7,8,9,24,11,12,13,14,23]

def test1 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 16 → Fin 121 := ![26,1,2,17,4,16,6,7,8,9,24,11,12,13,14,23]

def test2 : PaidTree.Plan ledger 16 :=
  (.fork r0 11 1 (.endCut face2) (.endCut face1))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 16 → Fin 121 := ![0,1,2,17,4,16,6,7,8,9,24,11,12,13,14,23]

theorem node3 : Proves ledger selector3 := by
  refine divide (g := {2,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node0 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node1 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node2 (by decide +kernel)

def selector4 : Fin 16 → Fin 121 := ![0,18,2,24,4,16,6,7,8,9,10,11,12,13,14,23]

def test4 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 16 → Fin 121 := ![0,1,2,24,4,16,18,7,8,9,10,11,12,13,14,23]

def test5 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 16 → Fin 121 := ![0,1,26,24,4,18,6,7,8,9,10,11,12,13,14,23]

def test6 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 16 → Fin 121 := ![0,26,2,24,4,18,6,7,8,9,10,11,12,13,14,23]

def test7 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 16 → Fin 121 := ![26,1,2,24,4,18,6,7,8,9,10,11,12,13,14,23]

def test8 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 16 → Fin 121 := ![0,1,2,24,4,18,6,7,8,9,10,11,12,13,14,23]

theorem node9 : Proves ledger selector9 := by
  refine divide (g := {2,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node6 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node7 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node8 (by decide +kernel)

def selector10 : Fin 16 → Fin 121 := ![0,1,26,24,4,16,6,7,8,18,10,11,12,13,14,23]

def test10 : PaidTree.Plan ledger 16 :=
  (.endCut face15)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 16 → Fin 121 := ![0,26,2,24,4,16,6,7,8,18,10,11,12,13,14,23]

def test11 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 16 → Fin 121 := ![26,1,2,24,4,16,6,7,8,18,10,11,12,13,14,23]

def test12 : PaidTree.Plan ledger 16 :=
  (.fork r1 5 2 (.endCut face7) (.endCut face15))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 16 → Fin 121 := ![0,1,2,24,4,16,6,7,8,18,10,11,12,13,14,23]

theorem node13 : Proves ledger selector13 := by
  refine divide (g := {2,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node10 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node11 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node12 (by decide +kernel)

def selector14 : Fin 16 → Fin 121 := ![0,1,26,24,4,16,6,7,8,9,18,11,12,13,14,23]

def test14 : PaidTree.Plan ledger 16 :=
  (.endCut face0)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 16 → Fin 121 := ![0,26,2,24,4,16,6,7,8,9,18,11,12,13,14,23]

def test15 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 16 → Fin 121 := ![26,1,2,24,4,16,6,7,8,9,18,11,12,13,14,23]

def test16 : PaidTree.Plan ledger 16 :=
  (.fork r0 11 1 (.endCut face2) (.endCut face1))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 16 → Fin 121 := ![0,1,2,24,4,16,6,7,8,9,18,11,12,13,14,23]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {2,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 26) node14 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node15 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node16 (by decide +kernel)

def selector18 : Fin 16 → Fin 121 := ![18,1,2,24,4,16,6,7,8,9,10,11,12,13,14,23]

def test18 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 16 → Fin 121 := ![0,1,2,24,4,16,6,7,8,9,10,11,12,13,14,23]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {1,6,5,9,10,0}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 18) node4 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node5 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node9 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node13 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node17 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node18 (by decide +kernel)

def selector20 : Fin 16 → Fin 121 := ![0,1,2,17,4,16,6,7,8,9,10,11,12,13,14,15]

def test20 : PaidTree.Plan ledger 16 :=
  (.fork r3 15 4 (.fork r2 10 3 (.proved selector3 node3) (.proved selector19 node19)) (.endCut face10))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 16 → Fin 121 := ![0,1,2,3,17,16,6,7,8,9,10,11,12,13,14,15]

def test21 : PaidTree.Plan ledger 16 :=
  (.endCut face10)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 16 → Fin 121 := ![0,1,2,3,22,16,6,7,8,17,10,11,12,13,14,15]

def test22 : PaidTree.Plan ledger 16 :=
  (.endCut face10)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 16 → Fin 121 := ![0,1,2,22,4,16,6,7,8,17,10,11,12,13,14,15]

def test23 : PaidTree.Plan ledger 16 :=
  (.fork r5 9 4 (.fork r4 9 2 (.endCut face11) (.endCut face15)) (.fork r2 10 9 (.endCut face13) (.fork r4 4 2 (.endCut face14) (.endCut face15))))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 16 → Fin 121 := ![0,1,2,20,4,16,22,7,8,17,10,11,12,13,14,15]

def test24 : PaidTree.Plan ledger 16 :=
  (.endCut face16)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 16 → Fin 121 := ![0,1,2,3,20,16,22,7,8,17,10,11,12,13,14,15]

def test25 : PaidTree.Plan ledger 16 :=
  (.endCut face10)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 16 → Fin 121 := ![0,1,20,3,4,16,22,7,8,17,10,11,12,13,14,15]

def test26 : PaidTree.Plan ledger 16 :=
  (.endCut face17)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 16 → Fin 121 := ![0,1,2,3,4,16,22,7,8,17,10,11,12,13,14,15]

theorem node27 : Proves ledger selector27 := by
  refine divide (g := {3,4,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 20) node24 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node25 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node26 (by decide +kernel)

def selector28 : Fin 16 → Fin 121 := ![0,1,2,3,4,16,6,7,8,17,10,11,12,13,14,15]

theorem node28 : Proves ledger selector28 := by
  refine divide (g := {4,3,6}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 22) node22 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node23 (by decide +kernel)
  · exact take_child (i := 6) (t := 22) node27 (by decide +kernel)

def selector29 : Fin 16 → Fin 121 := ![0,1,2,3,4,16,6,7,8,9,10,11,12,13,14,15]

theorem node29 : Proves ledger selector29 := by
  refine divide (g := {3,4,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node20 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node21 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node28 (by decide +kernel)

def selector30 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,6,7,8,29,10,11,12,13,14,15]

def test30 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 16 → Fin 121 := ![0,1,16,18,21,5,29,7,8,9,10,11,12,13,14,15]

def test31 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,29,7,8,18,10,11,12,13,14,15]

def test32 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 16 → Fin 121 := ![0,18,16,22,21,5,29,7,8,9,10,11,12,13,14,15]

def test33 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 16 → Fin 121 := ![18,1,16,22,21,5,29,7,8,9,10,11,12,13,14,15]

def test34 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,29,7,8,9,18,11,12,13,14,15]

def test35 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,29,7,8,9,10,11,12,13,14,15]

theorem node36 : Proves ledger selector36 := by
  refine divide (g := {3,9,1,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 18) node31 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node32 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node33 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node34 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node35 (by decide +kernel)

def selector37 : Fin 16 → Fin 121 := ![0,29,16,22,21,5,6,7,8,9,10,11,12,13,14,15]

def test37 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 16 → Fin 121 := ![29,1,16,22,21,5,6,7,8,9,10,11,12,13,14,15]

def test38 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 16 → Fin 121 := ![0,1,29,18,21,5,6,7,8,9,10,11,12,13,14,15]

def test39 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 16 → Fin 121 := ![0,18,29,22,21,5,6,7,8,9,10,11,12,13,14,15]

def test40 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 16 → Fin 121 := ![0,1,29,22,21,5,6,7,8,18,10,11,12,13,14,15]

def test41 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 16 → Fin 121 := ![18,1,29,22,21,5,6,7,8,9,10,11,12,13,14,15]

def test42 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 16 → Fin 121 := ![0,1,29,22,21,5,6,7,8,9,18,11,12,13,14,15]

def test43 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 16 → Fin 121 := ![0,1,29,22,21,5,6,7,8,9,10,11,12,13,14,15]

theorem node44 : Proves ledger selector44 := by
  refine divide (g := {3,1,9,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 18) node39 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node40 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node41 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node42 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node43 (by decide +kernel)

def selector45 : Fin 16 → Fin 121 := ![0,1,16,22,29,5,6,7,8,9,10,11,12,13,14,15]

def test45 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 16 → Fin 121 := ![0,1,16,29,21,5,18,7,8,9,10,11,12,13,14,15]

def test46 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 16 → Fin 121 := ![0,1,16,29,21,5,6,7,8,18,10,11,12,13,14,15]

def test47 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 16 → Fin 121 := ![0,18,16,29,21,5,6,7,8,9,10,11,12,13,14,15]

def test48 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 16 → Fin 121 := ![0,1,18,29,21,5,6,7,8,9,10,11,12,13,14,15]

def test49 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 16 → Fin 121 := ![0,1,16,29,21,5,6,7,8,9,18,11,12,13,14,15]

def test50 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 16 → Fin 121 := ![18,1,16,29,21,5,6,7,8,9,10,11,12,13,14,15]

def test51 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 16 → Fin 121 := ![0,1,16,29,21,5,6,7,8,9,10,11,12,13,14,15]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {6,9,1,2,10,0}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node46 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node47 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node48 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node49 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node50 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node51 (by decide +kernel)

def selector53 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,6,7,8,9,29,11,12,13,14,15]

def test53 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 16 → Fin 121 := ![0,1,16,22,21,5,6,7,8,9,10,11,12,13,14,15]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {9,6,1,0,2,4,3,10}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 29) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node36 (by decide +kernel)
  · exact take_child (i := 1) (t := 29) node37 (by decide +kernel)
  · exact take_child (i := 0) (t := 29) node38 (by decide +kernel)
  · exact take_child (i := 2) (t := 29) node44 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node45 (by decide +kernel)
  · exact take_child (i := 3) (t := 29) node52 (by decide +kernel)
  · exact take_child (i := 10) (t := 29) node53 (by decide +kernel)

def selector55 : Fin 16 → Fin 121 := ![0,1,21,22,4,5,6,7,8,18,10,11,12,13,14,15]

def test55 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 16 → Fin 121 := ![0,1,21,18,4,5,6,7,8,9,10,11,12,13,14,15]

def test56 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 16 → Fin 121 := ![0,18,21,22,4,5,6,7,8,9,10,11,12,13,14,15]

def test57 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 16 → Fin 121 := ![18,1,21,22,4,5,6,7,8,9,10,11,12,13,14,15]

def test58 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 16 → Fin 121 := ![0,1,21,22,4,5,6,7,8,9,18,11,12,13,14,15]

def test59 : PaidTree.Plan ledger 16 :=
  (.fork r6 4 3 (.endCut face154) (.endCut face154))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 16 → Fin 121 := ![0,1,21,22,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {9,3,1,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 18) node55 (by decide +kernel)
  · exact take_child (i := 3) (t := 18) node56 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node57 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node58 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node59 (by decide +kernel)

def selector61 : Fin 16 → Fin 121 := ![0,1,16,22,4,5,6,7,8,9,10,11,12,13,14,15]

def test61 : PaidTree.Plan ledger 16 :=
  (.fork r7 4 2 (.proved selector54 node54) (.proved selector60 node60))

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 16 → Fin 121 := ![0,1,16,3,22,5,6,7,8,9,10,11,12,13,14,15]

def test62 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 16 → Fin 121 := ![0,1,16,3,17,5,22,7,8,9,10,11,12,13,14,15]

def test63 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 16 → Fin 121 := ![0,1,16,17,4,5,18,7,8,9,10,11,12,13,14,15]

def test64 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 16 → Fin 121 := ![0,1,16,17,4,5,22,7,8,18,10,11,12,13,14,15]

def test65 : PaidTree.Plan ledger 16 :=
  (.endCut face17)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 16 → Fin 121 := ![0,18,16,17,4,5,22,7,8,9,10,11,12,13,14,15]

def test66 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 16 → Fin 121 := ![18,1,16,17,4,5,22,7,8,9,10,11,12,13,14,15]

def test67 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 16 → Fin 121 := ![0,1,16,17,4,5,22,7,8,9,18,11,12,13,14,15]

def test68 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 16 → Fin 121 := ![0,1,16,17,4,5,22,7,8,9,10,11,12,13,14,15]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {6,9,1,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node64 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node65 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node66 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node67 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node68 (by decide +kernel)

def selector70 : Fin 16 → Fin 121 := ![0,1,16,3,4,5,22,7,8,17,10,11,12,13,14,15]

def test70 : PaidTree.Plan ledger 16 :=
  (.endCut face17)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 16 → Fin 121 := ![0,1,16,3,4,5,22,7,8,9,10,11,12,13,14,15]

theorem node71 : Proves ledger selector71 := by
  refine divide (g := {4,3,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node63 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node69 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node70 (by decide +kernel)

def selector72 : Fin 16 → Fin 121 := ![0,1,16,3,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {3,4,6}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 22) node61 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node62 (by decide +kernel)
  · exact take_child (i := 6) (t := 22) node71 (by decide +kernel)

def selector73 : Fin 16 → Fin 121 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test73 : PaidTree.Plan ledger 16 :=
  (.fork r8 5 2 (.proved selector29 node29) (.proved selector72 node72))

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 16 → Fin 121 := ![0,1,30,2,4,33,6,7,8,9,10,11,12,13,14,15]

def test74 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,33,7,8,9,10,11,12,13,14,15]

def test75 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 16 → Fin 121 := ![33,1,30,2,4,16,6,7,8,9,10,11,12,13,14,15]

def test76 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 16 → Fin 121 := ![0,1,33,2,4,18,6,7,8,9,10,11,12,13,14,15]

def test77 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 16 → Fin 121 := ![0,1,33,2,4,16,18,7,8,9,10,11,12,13,14,15]

def test78 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 16 → Fin 121 := ![0,18,33,2,4,16,6,7,8,9,10,11,12,13,14,15]

def test79 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 16 → Fin 121 := ![0,1,33,2,4,16,6,7,8,18,10,11,12,13,14,15]

def test80 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 16 → Fin 121 := ![0,1,33,2,4,16,6,7,8,9,18,11,12,13,14,15]

def test81 : PaidTree.Plan ledger 16 :=
  (.fork r7 4 5 (.endCut face41) (.endCut face268))

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 16 → Fin 121 := ![18,1,33,2,4,16,6,7,8,9,10,11,12,13,14,15]

def test82 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 16 → Fin 121 := ![0,1,33,2,4,16,6,7,8,9,10,11,12,13,14,15]

theorem node83 : Proves ledger selector83 := by
  refine divide (g := {5,6,1,9,10,0}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node77 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node78 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node79 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node80 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node81 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node82 (by decide +kernel)

def selector84 : Fin 16 → Fin 121 := ![0,33,30,2,4,16,6,7,8,9,10,11,12,13,14,15]

def test84 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 16 → Fin 121 := ![0,1,30,2,4,32,6,33,8,9,10,11,12,13,14,15]

def test85 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,32,33,8,9,10,11,12,13,14,15]

def test86 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 16 → Fin 121 := ![0,32,30,2,4,16,6,33,8,9,10,11,12,13,14,15]

def test87 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,33,8,32,10,11,12,13,14,15]

def test88 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 16 → Fin 121 := ![32,1,30,2,4,16,6,33,8,9,10,11,12,13,14,15]

def test89 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 16 → Fin 121 := ![0,1,30,2,4,31,6,33,8,9,32,11,12,13,14,15]

def test90 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,33,8,31,32,11,12,13,14,15]

def test91 : PaidTree.Plan ledger 16 :=
  (.fork r9 9 3 (.endCut face183) (.endCut face183))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,31,33,8,9,32,11,12,13,14,15]

def test92 : PaidTree.Plan ledger 16 :=
  (.fork r9 6 3 (.endCut face30) (.endCut face88))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 16 → Fin 121 := ![0,31,30,2,4,16,6,33,8,9,32,11,12,13,14,15]

def test93 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 16 → Fin 121 := ![31,1,30,2,4,16,6,33,8,9,32,11,12,13,14,15]

def test94 : PaidTree.Plan ledger 16 :=
  (.fork r11 3 0 (.fork r10 5 4 (.endCut face91) (.endCut face91)) (.endCut face91))

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 16 → Fin 121 := ![0,1,31,2,4,16,6,33,8,9,32,11,12,13,14,15]

def test95 : PaidTree.Plan ledger 16 :=
  (.fork r10 5 4 (.endCut face268) (.endCut face41))

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,33,8,9,32,11,12,13,14,15]

theorem node96 : Proves ledger selector96 := by
  refine divide (g := {5,9,6,1,0,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node90 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node91 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node93 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node94 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node95 (by decide +kernel)

def selector97 : Fin 16 → Fin 121 := ![0,1,32,2,4,18,6,33,8,9,10,11,12,13,14,15]

def test97 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 16 → Fin 121 := ![0,1,32,2,4,16,18,33,8,9,10,11,12,13,14,15]

def test98 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 16 → Fin 121 := ![0,18,32,2,4,16,6,33,8,9,10,11,12,13,14,15]

def test99 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 16 → Fin 121 := ![0,1,32,2,4,16,6,33,8,18,10,11,12,13,14,15]

def test100 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 16 → Fin 121 := ![0,1,32,2,4,16,6,33,8,9,18,11,12,13,14,15]

def test101 : PaidTree.Plan ledger 16 :=
  (.fork r10 5 4 (.endCut face268) (.endCut face41))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 16 → Fin 121 := ![18,1,32,2,4,16,6,33,8,9,10,11,12,13,14,15]

def test102 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 16 → Fin 121 := ![0,1,32,2,4,16,6,33,8,9,10,11,12,13,14,15]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {5,6,1,9,10,0}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node97 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node98 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node99 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node100 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node101 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node102 (by decide +kernel)

def selector104 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,33,8,9,10,11,12,13,14,15]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {5,6,1,9,0,10,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node85 (by decide +kernel)
  · exact take_child (i := 6) (t := 32) node86 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node87 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node88 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node89 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node96 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node103 (by decide +kernel)

def selector105 : Fin 16 → Fin 121 := ![0,1,30,2,4,34,6,7,8,9,33,11,12,13,14,15]

def test105 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 16 → Fin 121 := ![0,1,30,26,4,16,6,7,8,34,33,11,12,13,14,15]

def test106 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 16 → Fin 121 := ![0,26,30,2,4,16,6,7,8,34,33,11,12,13,14,15]

def test107 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 16 → Fin 121 := ![26,1,30,2,4,16,6,7,8,34,33,11,12,13,14,15]

def test108 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,7,8,34,33,11,12,13,14,15]

theorem node109 : Proves ledger selector109 := by
  refine divide (g := {3,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 26) node106 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node107 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node108 (by decide +kernel)

def selector110 : Fin 16 → Fin 121 := ![34,1,30,2,4,16,6,7,8,9,33,11,12,13,14,15]

def test110 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 16 → Fin 121 := ![0,1,34,2,4,16,6,7,8,9,33,11,12,13,14,15]

def test111 : PaidTree.Plan ledger 16 :=
  (.fork r7 4 5 (.endCut face41) (.endCut face268))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,34,7,8,9,33,11,12,13,14,15]

def test112 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 16 → Fin 121 := ![0,1,30,2,4,31,6,34,8,9,33,11,12,13,14,15]

def test113 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,34,8,31,33,11,12,13,14,15]

def test114 : PaidTree.Plan ledger 16 :=
  (.fork r9 9 3 (.endCut face183) (.endCut face183))

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,31,34,8,9,33,11,12,13,14,15]

def test115 : PaidTree.Plan ledger 16 :=
  (.fork r9 6 3 (.endCut face30) (.endCut face88))

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 16 → Fin 121 := ![0,31,30,2,4,16,6,34,8,9,33,11,12,13,14,15]

def test116 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 16 → Fin 121 := ![31,1,30,2,4,16,6,34,8,9,33,11,12,13,14,15]

def test117 : PaidTree.Plan ledger 16 :=
  (.fork r11 3 0 (.fork r10 5 4 (.endCut face91) (.endCut face91)) (.endCut face91))

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 16 → Fin 121 := ![0,1,31,2,4,16,6,34,8,9,33,11,12,13,14,15]

def test118 : PaidTree.Plan ledger 16 :=
  (.fork r10 5 4 (.endCut face268) (.endCut face41))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,34,8,9,33,11,12,13,14,15]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {5,9,6,1,0,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node113 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node114 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node115 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node116 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node117 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node118 (by decide +kernel)

def selector120 : Fin 16 → Fin 121 := ![0,34,30,2,4,16,6,7,8,9,33,11,12,13,14,15]

def test120 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,7,8,9,33,11,12,13,14,15]

theorem node121 : Proves ledger selector121 := by
  refine divide (g := {5,9,0,2,6,7,1}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 34) node105 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node109 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node110 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node111 (by decide +kernel)
  · exact take_child (i := 6) (t := 34) node112 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node119 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node120 (by decide +kernel)

def selector122 : Fin 16 → Fin 121 := ![0,1,30,2,4,16,6,7,8,9,10,11,12,13,14,15]

theorem node122 : Proves ledger selector122 := by
  refine divide (g := {5,6,0,2,1,7,10}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 33) node74 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node75 (by decide +kernel)
  · exact take_child (i := 0) (t := 33) node76 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node83 (by decide +kernel)
  · exact take_child (i := 1) (t := 33) node84 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node104 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node121 (by decide +kernel)

def selector123 : Fin 16 → Fin 121 := ![0,1,30,36,4,5,6,7,8,9,10,11,12,13,14,15]

def test123 : PaidTree.Plan ledger 16 :=
  (.endCut face45)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 16 → Fin 121 := ![0,1,30,16,4,5,6,7,8,36,10,11,12,13,14,15]

def test124 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 16 → Fin 121 := ![0,36,30,16,4,5,6,7,8,9,10,11,12,13,14,15]

def test125 : PaidTree.Plan ledger 16 :=
  (.fork r18 1 0 (.fork r17 7 1 (.fork r15 10 7 (.fork r12 7 6 (.endCut face47) (.endCut face248)) (.fork r14 10 1 (.endCut face47) (.fork r13 5 3 (.endCut face153) (.endCut face153)))) (.fork r16 6 1 (.endCut face248) (.endCut face52))) (.endCut face53))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 16 → Fin 121 := ![0,1,36,16,21,5,46,7,8,9,42,11,12,13,14,15]

def test126 : PaidTree.Plan ledger 16 :=
  (.endCut face60)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 16 → Fin 121 := ![46,1,36,16,21,5,6,7,8,9,42,11,12,13,14,15]

def test127 : PaidTree.Plan ledger 16 :=
  (.fork r19 10 0 (.endCut face55) (.endCut face22))

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 16 → Fin 121 := ![0,1,36,16,21,5,6,7,8,46,42,11,12,13,14,15]

def test128 : PaidTree.Plan ledger 16 :=
  (.endCut face57)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 16 → Fin 121 := ![0,46,36,16,21,5,6,7,8,9,42,11,12,13,14,15]

def test129 : PaidTree.Plan ledger 16 :=
  (.fork r13 5 3 (.fork r21 10 6 (.fork r20 10 0 (.endCut face58) (.endCut face59)) (.endCut face60)) (.endCut face61))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 16 → Fin 121 := ![0,1,36,46,21,5,6,7,8,9,42,11,12,13,14,15]

def test130 : PaidTree.Plan ledger 16 :=
  (.endCut face62)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
