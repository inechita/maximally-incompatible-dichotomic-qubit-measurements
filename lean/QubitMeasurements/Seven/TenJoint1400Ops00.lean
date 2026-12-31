import QubitMeasurements.Seven.TenJoint1400Cut00
import QubitMeasurements.Seven.TenJoint1400Cut01
import QubitMeasurements.Seven.TenJoint1400Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 14 → Fin 50 := ![0,14,2,3,4,24,15,7,8,9,10,11,12,13]

def test0 : PaidTree.Plan ledger 14 :=
  (.fork r1 0 13 (.fork r0 1 13 (.endCut face61) (.endCut face2)) (.endCut face2))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 14 → Fin 50 := ![0,14,2,24,4,5,15,7,8,9,10,11,12,13]

def test1 : PaidTree.Plan ledger 14 :=
  (.fork r1 0 13 (.fork r0 1 13 (.endCut face3) (.endCut face78)) (.endCut face5))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 14 → Fin 50 := ![20,24,2,3,4,28,15,7,8,9,10,22,12,13]

def test2 : PaidTree.Plan ledger 14 :=
  (.endCut face61)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 14 → Fin 50 := ![20,24,2,28,4,5,15,7,8,9,10,22,12,13]

def test3 : PaidTree.Plan ledger 14 :=
  (.endCut face3)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 14 → Fin 50 := ![20,24,28,3,4,5,15,7,8,9,10,22,12,13]

def test4 : PaidTree.Plan ledger 14 :=
  (.endCut face56)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 14 → Fin 50 := ![20,24,2,3,4,5,15,7,8,9,10,22,12,13]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {5,3,2}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 28) node2 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node3 (by decide +kernel)
  · exact take_child (i := 2) (t := 28) node4 (by decide +kernel)

def selector6 : Fin 14 → Fin 50 := ![0,24,2,3,4,5,15,7,8,9,10,11,12,13]

def test6 : PaidTree.Plan ledger 14 :=
  (.fork r1 0 13 (.fork r2 13 11 (.endCut face6) (.proved selector5 node5)) (.fork r3 13 11 (.endCut face10) (.endCut face30)))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 14 → Fin 50 := ![20,14,2,3,4,23,15,7,24,9,10,11,12,22]

def test7 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 14 → Fin 50 := ![20,14,2,23,4,5,15,7,24,9,10,11,12,22]

def test8 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 14 → Fin 50 := ![20,23,2,3,4,5,15,7,24,9,10,11,12,22]

def test9 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 14 → Fin 50 := ![20,14,2,3,4,5,15,7,24,9,10,11,12,22]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {5,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node7 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node8 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node9 (by decide +kernel)

def selector11 : Fin 14 → Fin 50 := ![20,14,2,3,4,28,15,7,24,9,10,22,12,13]

def test11 : PaidTree.Plan ledger 14 :=
  (.endCut face12)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 14 → Fin 50 := ![20,14,28,3,4,23,15,7,24,9,10,22,12,13]

def test12 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 14 → Fin 50 := ![20,14,28,23,4,5,15,7,24,9,10,22,12,13]

def test13 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 14 → Fin 50 := ![20,23,28,3,4,5,15,7,24,9,10,22,12,13]

def test14 : PaidTree.Plan ledger 14 :=
  (.endCut face56)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 14 → Fin 50 := ![20,14,28,3,4,5,15,7,24,9,10,22,12,13]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {5,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node12 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node13 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node14 (by decide +kernel)

def selector16 : Fin 14 → Fin 50 := ![20,14,2,28,4,5,15,7,24,9,10,22,12,13]

def test16 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.endCut face3) (.endCut face78))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 14 → Fin 50 := ![20,14,2,3,4,5,15,7,24,9,10,22,12,13]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {5,2,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 28) node11 (by decide +kernel)
  · exact take_child (i := 2) (t := 28) node15 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node16 (by decide +kernel)

def selector18 : Fin 14 → Fin 50 := ![0,14,2,3,4,5,15,7,24,9,10,11,12,13]

def test18 : PaidTree.Plan ledger 14 :=
  (.fork r1 0 13 (.fork r2 13 11 (.proved selector10 node10) (.proved selector17 node17)) (.fork r4 5 11 (.endCut face2) (.endCut face146)))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 14 → Fin 50 := ![0,14,2,3,4,5,15,7,8,9,10,11,12,13]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {5,3,1,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 24) node0 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node1 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node6 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node18 (by decide +kernel)

def selector20 : Fin 14 → Fin 50 := ![21,14,15,3,4,24,16,7,8,9,10,11,12,13]

def test20 : PaidTree.Plan ledger 14 :=
  (.endCut face52)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 14 → Fin 50 := ![21,16,15,3,4,24,6,7,8,9,10,11,12,13]

def test21 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 14 → Fin 50 := ![21,14,15,3,4,24,6,7,16,9,10,11,12,13]

def test22 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 14 → Fin 50 := ![21,14,15,3,4,24,6,7,8,9,10,11,12,13]

theorem node23 : Proves ledger selector23 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node20 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node21 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node22 (by decide +kernel)

def selector24 : Fin 14 → Fin 50 := ![0,14,15,3,4,24,6,7,8,9,10,11,12,13]

def test24 : PaidTree.Plan ledger 14 :=
  (.fork r5 0 11 (.proved selector23 node23) (.endCut face20))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 14 → Fin 50 := ![21,14,15,24,4,18,16,7,8,9,10,11,12,13]

def test25 : PaidTree.Plan ledger 14 :=
  (.endCut face79)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 14 → Fin 50 := ![21,16,15,24,4,18,6,7,8,9,10,11,12,13]

def test26 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 14 → Fin 50 := ![21,14,15,24,4,18,6,7,16,9,10,11,12,13]

def test27 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 14 → Fin 50 := ![21,14,15,24,4,18,6,7,8,9,10,11,12,13]

theorem node28 : Proves ledger selector28 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node25 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node26 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node27 (by decide +kernel)

def selector29 : Fin 14 → Fin 50 := ![0,14,15,24,4,18,16,7,8,9,10,21,12,13]

def test29 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 14 → Fin 50 := ![0,16,15,24,4,18,6,7,8,9,10,21,12,13]

def test30 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 14 → Fin 50 := ![0,14,15,24,4,18,6,7,16,9,10,21,12,13]

def test31 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 14 → Fin 50 := ![0,14,15,24,4,18,6,7,8,9,10,21,12,13]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node29 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node30 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node31 (by decide +kernel)

def selector33 : Fin 14 → Fin 50 := ![0,14,15,24,4,5,16,7,8,9,10,18,12,13]

def test33 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 14 → Fin 50 := ![0,16,15,24,4,5,6,7,8,9,10,18,12,13]

def test34 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 14 → Fin 50 := ![0,14,15,24,4,5,6,7,16,9,10,18,12,13]

def test35 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 14 → Fin 50 := ![0,14,15,24,4,5,6,7,8,9,10,18,12,13]

theorem node36 : Proves ledger selector36 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node33 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node34 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node35 (by decide +kernel)

def selector37 : Fin 14 → Fin 50 := ![0,14,15,24,4,5,6,7,8,9,10,11,12,13]

def test37 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r5 0 11 (.proved selector28 node28) (.proved selector32 node32)) (.proved selector36 node36))

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 14 → Fin 50 := ![0,24,15,3,4,5,6,7,8,9,10,11,12,13]

def test38 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r1 0 13 (.endCut face56) (.fork r6 0 11 (.endCut face72) (.endCut face30))) (.fork r4 5 11 (.endCut face29) (.fork r6 0 13 (.endCut face72) (.endCut face30))))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 14 → Fin 50 := ![0,14,15,3,4,25,6,7,24,9,10,22,12,13]

def test39 : PaidTree.Plan ledger 14 :=
  (.endCut face100)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 14 → Fin 50 := ![0,14,15,25,4,5,6,7,24,9,10,22,12,13]

def test40 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 14 → Fin 50 := ![25,14,15,3,4,23,6,7,24,9,10,22,12,13]

def test41 : PaidTree.Plan ledger 14 :=
  (.endCut face100)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 14 → Fin 50 := ![25,14,15,23,4,5,6,7,24,9,10,22,12,13]

def test42 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 14 → Fin 50 := ![25,23,15,3,4,5,6,7,24,9,10,22,12,13]

def test43 : PaidTree.Plan ledger 14 :=
  (.endCut face56)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 14 → Fin 50 := ![25,14,15,3,4,5,6,7,24,9,10,22,12,13]

theorem node44 : Proves ledger selector44 := by
  refine divide (g := {5,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node41 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node42 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node43 (by decide +kernel)

def selector45 : Fin 14 → Fin 50 := ![0,14,15,3,4,5,6,7,24,9,10,22,12,13]

theorem node45 : Proves ledger selector45 := by
  refine divide (g := {5,3,0}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node39 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node40 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node44 (by decide +kernel)

def selector46 : Fin 14 → Fin 50 := ![0,14,15,3,4,30,6,7,24,9,10,11,12,22]

def test46 : PaidTree.Plan ledger 14 :=
  (.fork r5 0 11 (.endCut face135) (.endCut face100))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 14 → Fin 50 := ![29,14,15,3,4,23,30,7,24,9,10,11,12,22]

def test47 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 14 → Fin 50 := ![29,14,15,23,4,5,30,7,24,9,10,11,12,22]

def test48 : PaidTree.Plan ledger 14 :=
  (.endCut face155)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 14 → Fin 50 := ![29,23,15,3,4,5,30,7,24,9,10,11,12,22]

def test49 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 14 → Fin 50 := ![29,14,15,3,4,5,30,7,24,9,10,11,12,22]

theorem node50 : Proves ledger selector50 := by
  refine divide (g := {5,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node47 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node48 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node49 (by decide +kernel)

def selector51 : Fin 14 → Fin 50 := ![0,14,15,3,4,5,30,7,24,9,10,11,12,22]

def test51 : PaidTree.Plan ledger 14 :=
  (.fork r6 0 13 (.proved selector50 node50) (.endCut face35))

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 14 → Fin 50 := ![0,14,15,30,4,5,6,7,24,9,10,11,12,22]

def test52 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r5 0 11 (.endCut face135) (.endCut face26)) (.endCut face26))

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 14 → Fin 50 := ![0,14,15,3,4,5,6,7,24,9,10,11,12,22]

theorem node53 : Proves ledger selector53 := by
  refine divide (g := {5,6,3}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node46 (by decide +kernel)
  · exact take_child (i := 6) (t := 30) node51 (by decide +kernel)
  · exact take_child (i := 3) (t := 30) node52 (by decide +kernel)

def selector54 : Fin 14 → Fin 50 := ![0,14,15,3,4,5,6,7,24,9,10,11,12,13]

def test54 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.proved selector45 node45) (.proved selector53 node53))

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 14 → Fin 50 := ![0,14,15,3,4,5,6,7,8,9,10,11,12,13]

theorem node55 : Proves ledger selector55 := by
  refine divide (g := {5,3,1,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 24) node24 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node38 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node54 (by decide +kernel)

def selector56 : Fin 14 → Fin 50 := ![14,1,2,3,4,24,15,7,8,9,10,11,12,13]

def test56 : PaidTree.Plan ledger 14 :=
  (.fork r0 0 13 (.endCut face37) (.endCut face38))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 14 → Fin 50 := ![14,1,2,24,4,5,15,7,8,9,10,11,12,13]

def test57 : PaidTree.Plan ledger 14 :=
  (.fork r0 0 13 (.fork r9 5 13 (.endCut face37) (.endCut face76)) (.endCut face78))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 14 → Fin 50 := ![24,1,2,31,4,5,15,7,8,9,10,11,12,13]

def test58 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.endCut face37) (.endCut face76))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 14 → Fin 50 := ![24,1,2,3,4,31,15,7,8,9,10,11,12,13]

def test59 : PaidTree.Plan ledger 14 :=
  (.endCut face37)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 14 → Fin 50 := ![24,1,2,3,4,28,15,7,31,9,27,22,12,13]

def test60 : PaidTree.Plan ledger 14 :=
  (.endCut face37)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 14 → Fin 50 := ![24,1,28,3,4,5,15,7,31,9,27,22,12,13]

def test61 : PaidTree.Plan ledger 14 :=
  (.endCut face44)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 14 → Fin 50 := ![24,1,2,28,4,5,15,7,31,9,27,22,12,13]

def test62 : PaidTree.Plan ledger 14 :=
  (.endCut face45)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 14 → Fin 50 := ![24,1,2,3,4,5,15,7,31,9,27,22,12,13]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {5,2,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 28) node60 (by decide +kernel)
  · exact take_child (i := 2) (t := 28) node61 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node62 (by decide +kernel)

def selector64 : Fin 14 → Fin 50 := ![24,1,2,3,4,32,15,7,31,9,10,11,12,27]

def test64 : PaidTree.Plan ledger 14 :=
  (.endCut face37)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 14 → Fin 50 := ![24,1,2,32,4,5,15,7,31,9,10,11,12,27]

def test65 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 14 → Fin 50 := ![24,32,2,3,4,5,15,7,31,9,10,11,12,27]

def test66 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 14 → Fin 50 := ![24,1,2,3,4,5,15,7,31,9,10,11,12,27]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {5,3,1}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node64 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node65 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node66 (by decide +kernel)

def selector68 : Fin 14 → Fin 50 := ![24,1,2,3,4,5,15,7,31,9,10,11,12,13]

def test68 : PaidTree.Plan ledger 14 :=
  (.fork r10 10 13 (.fork r2 13 11 (.endCut face43) (.proved selector63 node63)) (.proved selector67 node67))

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 14 → Fin 50 := ![24,1,2,3,4,5,15,7,8,9,10,11,12,13]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {3,5,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node58 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node59 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node68 (by decide +kernel)

def selector70 : Fin 14 → Fin 50 := ![14,1,2,3,4,32,15,7,24,9,10,11,12,22]

def test70 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 14 → Fin 50 := ![14,1,2,32,4,5,15,7,24,9,10,11,12,22]

def test71 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 14 → Fin 50 := ![14,32,2,3,4,23,15,7,24,9,10,11,12,22]

def test72 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 14 → Fin 50 := ![14,32,2,23,4,5,15,7,24,9,10,11,12,22]

def test73 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 14 → Fin 50 := ![23,32,2,3,4,5,15,7,24,9,10,11,12,22]

def test74 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 14 → Fin 50 := ![14,32,2,3,4,5,15,7,24,9,10,11,12,22]

theorem node75 : Proves ledger selector75 := by
  refine divide (g := {5,3,0}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node72 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node73 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node74 (by decide +kernel)

def selector76 : Fin 14 → Fin 50 := ![14,1,2,3,4,5,15,7,24,9,10,11,12,22]

theorem node76 : Proves ledger selector76 := by
  refine divide (g := {5,3,1}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node70 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node71 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node75 (by decide +kernel)

def selector77 : Fin 14 → Fin 50 := ![14,1,2,3,4,28,15,7,24,9,10,22,12,13]

def test77 : PaidTree.Plan ledger 14 :=
  (.endCut face12)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 14 → Fin 50 := ![14,1,28,3,4,5,15,7,24,9,10,22,12,13]

def test78 : PaidTree.Plan ledger 14 :=
  (.fork r11 5 10 (.endCut face133) (.endCut face134))

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 14 → Fin 50 := ![14,1,2,28,4,5,15,7,24,9,10,22,12,13]

def test79 : PaidTree.Plan ledger 14 :=
  (.fork r0 0 13 (.fork r9 5 13 (.endCut face37) (.endCut face76)) (.endCut face78))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 14 → Fin 50 := ![14,1,2,3,4,5,15,7,24,9,10,22,12,13]

theorem node80 : Proves ledger selector80 := by
  refine divide (g := {5,2,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 28) node77 (by decide +kernel)
  · exact take_child (i := 2) (t := 28) node78 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node79 (by decide +kernel)

def selector81 : Fin 14 → Fin 50 := ![14,1,2,3,4,5,15,7,24,9,10,11,12,13]

def test81 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.proved selector76 node76) (.proved selector80 node80))

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 14 → Fin 50 := ![14,1,2,3,4,5,15,7,8,9,10,11,12,13]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {5,3,0,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 24) node56 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node57 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node69 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node81 (by decide +kernel)

def selector83 : Fin 14 → Fin 50 := ![14,1,15,3,4,24,16,7,8,9,10,11,12,13]

def test83 : PaidTree.Plan ledger 14 :=
  (.endCut face52)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 14 → Fin 50 := ![16,1,15,3,4,24,6,7,8,9,10,11,12,13]

def test84 : PaidTree.Plan ledger 14 :=
  (.endCut face53)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 14 → Fin 50 := ![14,1,15,3,4,24,6,7,16,9,10,11,12,13]

def test85 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 14 → Fin 50 := ![14,1,15,3,4,24,6,7,8,9,10,11,12,13]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {6,0,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node84 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node85 (by decide +kernel)

def selector87 : Fin 14 → Fin 50 := ![14,1,15,24,4,5,16,7,8,9,10,11,12,13]

def test87 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.endCut face78) (.endCut face54))

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 14 → Fin 50 := ![16,1,15,24,4,5,6,7,8,9,10,11,12,13]

def test88 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face53) (.endCut face87))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 14 → Fin 50 := ![14,1,15,24,4,5,6,7,16,9,10,11,12,13]

def test89 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face135) (.endCut face85))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 14 → Fin 50 := ![14,1,15,24,4,5,6,7,8,9,10,11,12,13]

theorem node90 : Proves ledger selector90 := by
  refine divide (g := {6,0,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node87 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node88 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node89 (by decide +kernel)

def selector91 : Fin 14 → Fin 50 := ![24,1,15,3,4,32,6,7,8,9,10,11,12,13]

def test91 : PaidTree.Plan ledger 14 :=
  (.endCut face53)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 14 → Fin 50 := ![24,1,15,32,4,5,6,7,8,9,10,11,12,13]

def test92 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face53) (.endCut face87))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 14 → Fin 50 := ![24,32,15,3,4,30,6,7,8,9,10,11,12,22]

def test93 : PaidTree.Plan ledger 14 :=
  (.endCut face53)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 14 → Fin 50 := ![24,32,15,3,4,5,30,7,8,9,10,11,12,22]

def test94 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 14 → Fin 50 := ![24,32,15,30,4,5,6,7,8,9,10,11,12,22]

def test95 : PaidTree.Plan ledger 14 :=
  (.endCut face58)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 14 → Fin 50 := ![24,32,15,3,4,5,6,7,8,9,10,11,12,22]

theorem node96 : Proves ledger selector96 := by
  refine divide (g := {5,6,3}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node93 (by decide +kernel)
  · exact take_child (i := 6) (t := 30) node94 (by decide +kernel)
  · exact take_child (i := 3) (t := 30) node95 (by decide +kernel)

def selector97 : Fin 14 → Fin 50 := ![24,32,15,3,4,5,6,7,8,9,10,11,12,13]

def test97 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.endCut face56) (.proved selector96 node96))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 14 → Fin 50 := ![24,1,15,3,4,5,6,7,8,9,10,11,12,13]

theorem node98 : Proves ledger selector98 := by
  refine divide (g := {5,3,1}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node91 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node97 (by decide +kernel)

def selector99 : Fin 14 → Fin 50 := ![14,1,15,3,4,30,6,7,24,9,10,11,12,22]

def test99 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 14 → Fin 50 := ![14,1,15,30,4,5,6,7,24,9,10,11,12,22]

def test100 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face135) (.endCut face85))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 14 → Fin 50 := ![14,1,15,3,4,23,30,7,24,9,26,11,12,22]

def test101 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 14 → Fin 50 := ![14,1,15,23,4,5,30,7,24,9,26,11,12,22]

def test102 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 14 → Fin 50 := ![23,1,15,3,4,5,30,7,24,9,26,11,12,22]

def test103 : PaidTree.Plan ledger 14 :=
  (.endCut face43)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 14 → Fin 50 := ![14,1,15,3,4,5,30,7,24,9,26,11,12,22]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {5,3,0}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node101 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node102 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node103 (by decide +kernel)

def selector105 : Fin 14 → Fin 50 := ![14,1,15,3,4,5,30,7,24,9,10,11,12,22]

def test105 : PaidTree.Plan ledger 14 :=
  (.fork r11 5 10 (.endCut face135) (.proved selector104 node104))

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 14 → Fin 50 := ![14,1,15,3,4,5,6,7,24,9,10,11,12,22]

theorem node106 : Proves ledger selector106 := by
  refine divide (g := {5,3,6}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node99 (by decide +kernel)
  · exact take_child (i := 3) (t := 30) node100 (by decide +kernel)
  · exact take_child (i := 6) (t := 30) node105 (by decide +kernel)

def selector107 : Fin 14 → Fin 50 := ![14,1,15,3,4,5,6,7,24,9,10,11,12,13]

def test107 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r11 5 10 (.endCut face133) (.endCut face134)) (.proved selector106 node106))

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 14 → Fin 50 := ![14,1,15,3,4,5,6,7,8,9,10,11,12,13]

theorem node108 : Proves ledger selector108 := by
  refine divide (g := {5,3,0,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 24) node86 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node90 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node98 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node107 (by decide +kernel)

def selector109 : Fin 14 → Fin 50 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test109 : PaidTree.Plan ledger 14 :=
  (.fork r12 1 0 (.fork r8 6 2 (.proved selector19 node19) (.proved selector55 node55)) (.fork r8 6 2 (.proved selector82 node82) (.proved selector108 node108)))

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 14 → Fin 50 := ![33,20,2,3,4,15,38,7,8,9,10,11,12,13]

def test110 : PaidTree.Plan ledger 14 :=
  (.endCut face61)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 14 → Fin 50 := ![33,20,38,3,4,15,6,7,8,9,10,11,12,13]

def test111 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 14 → Fin 50 := ![38,20,2,3,4,15,6,7,8,9,10,11,12,13]

def test112 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.fork r13 6 11 (.endCut face61) (.endCut face72)) (.fork r14 2 13 (.endCut face62) (.endCut face72)))

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 14 → Fin 50 := ![33,20,2,3,4,15,6,7,8,9,10,11,12,13]

theorem node113 : Proves ledger selector113 := by
  refine divide (g := {6,2,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node110 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node111 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node112 (by decide +kernel)

def selector114 : Fin 14 → Fin 50 := ![33,21,2,3,4,15,37,7,8,9,10,11,12,20]

def test114 : PaidTree.Plan ledger 14 :=
  (.endCut face61)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 14 → Fin 50 := ![33,21,37,3,4,15,6,7,8,9,10,11,12,20]

def test115 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 14 → Fin 50 := ![33,21,2,3,4,15,6,37,8,9,10,11,12,20]

def test116 : PaidTree.Plan ledger 14 :=
  (.fork r13 6 11 (.endCut face61) (.endCut face124))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 14 → Fin 50 := ![33,21,2,3,4,15,6,7,8,9,10,11,12,20]

theorem node117 : Proves ledger selector117 := by
  refine divide (g := {6,2,7}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 37) node114 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node115 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node116 (by decide +kernel)

def selector118 : Fin 14 → Fin 50 := ![33,0,2,3,4,15,38,7,8,9,10,21,12,20]

def test118 : PaidTree.Plan ledger 14 :=
  (.endCut face65)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 14 → Fin 50 := ![33,0,38,3,4,15,6,7,8,9,10,21,12,20]

def test119 : PaidTree.Plan ledger 14 :=
  (.endCut face66)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 14 → Fin 50 := ![38,0,2,3,4,15,6,7,8,9,10,21,12,20]

def test120 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 14 → Fin 50 := ![33,0,2,3,4,15,6,7,8,9,10,21,12,20]

theorem node121 : Proves ledger selector121 := by
  refine divide (g := {6,2,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node118 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node119 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node120 (by decide +kernel)

def selector122 : Fin 14 → Fin 50 := ![33,20,2,15,4,5,38,7,8,9,10,11,12,13]

def test122 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.endCut face61) (.endCut face76))

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 14 → Fin 50 := ![33,20,38,15,4,5,6,7,8,9,10,11,12,13]

def test123 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face62) (.endCut face87))

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 14 → Fin 50 := ![38,20,2,15,4,5,36,7,8,9,10,11,12,13]

def test124 : PaidTree.Plan ledger 14 :=
  (.endCut face3)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 14 → Fin 50 := ![38,20,36,15,4,5,6,7,8,9,10,11,12,13]

def test125 : PaidTree.Plan ledger 14 :=
  (.endCut face58)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 14 → Fin 50 := ![38,20,2,15,4,36,6,7,8,9,10,11,12,13]

def test126 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.fork r13 6 11 (.endCut face78) (.endCut face72)) (.fork r14 2 13 (.endCut face87) (.endCut face72)))

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 14 → Fin 50 := ![38,20,2,15,4,5,6,7,8,9,10,11,12,13]

theorem node127 : Proves ledger selector127 := by
  refine divide (g := {6,2,5}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 36) node124 (by decide +kernel)
  · exact take_child (i := 2) (t := 36) node125 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node126 (by decide +kernel)

def selector128 : Fin 14 → Fin 50 := ![33,20,2,15,4,5,6,7,8,9,10,11,12,13]

theorem node128 : Proves ledger selector128 := by
  refine divide (g := {6,2,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node122 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node123 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node127 (by decide +kernel)

def selector129 : Fin 14 → Fin 50 := ![33,21,2,15,4,5,38,7,8,9,10,11,12,20]

def test129 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 14 → Fin 50 := ![33,21,38,15,4,5,6,7,8,9,10,11,12,20]

def test130 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face62) (.endCut face74))

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 14 → Fin 50 := ![38,21,2,15,4,5,6,7,8,9,10,11,12,20]

def test131 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r13 6 11 (.endCut face78) (.endCut face72)) (.endCut face72))

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 14 → Fin 50 := ![33,21,2,15,4,5,6,7,8,9,10,11,12,20]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {6,2,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node129 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node130 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node131 (by decide +kernel)

def selector133 : Fin 14 → Fin 50 := ![33,0,2,15,4,5,38,7,8,9,10,21,12,20]

def test133 : PaidTree.Plan ledger 14 :=
  (.endCut face5)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 14 → Fin 50 := ![33,0,38,15,4,5,6,7,8,9,10,21,12,20]

def test134 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 14 → Fin 50 := ![38,0,2,15,4,5,6,7,8,9,10,21,12,20]

def test135 : PaidTree.Plan ledger 14 :=
  (.endCut face30)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 14 → Fin 50 := ![33,0,2,15,4,5,6,7,8,9,10,21,12,20]

theorem node136 : Proves ledger selector136 := by
  refine divide (g := {6,2,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node133 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node134 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node135 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
