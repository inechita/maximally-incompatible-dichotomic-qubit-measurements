import QubitMeasurements.Seven.TenJoint153Cut00
import QubitMeasurements.Seven.TenJoint153Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 16 → Fin 108 := ![0,18,2,19,4,5,6,7,8,21,10,11,12,13,14,15]

def test0 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 16 → Fin 108 := ![0,19,2,3,4,5,6,7,8,21,10,11,12,13,14,15]

def test1 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 16 → Fin 108 := ![0,18,2,3,19,5,6,7,8,21,10,11,12,13,14,15]

def test2 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 16 → Fin 108 := ![0,18,19,3,4,5,6,7,8,21,10,11,12,13,14,15]

def test3 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 16 → Fin 108 := ![0,18,2,3,4,5,6,7,8,21,10,11,12,13,14,15]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {3,1,4,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node0 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node1 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node2 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node3 (by decide +kernel)

def selector5 : Fin 16 → Fin 108 := ![21,25,2,3,4,5,6,7,8,24,10,11,12,13,14,15]

def test5 : PaidTree.Plan ledger 16 :=
  (.endCut face4)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 16 → Fin 108 := ![21,18,2,3,25,5,6,7,8,24,10,11,12,13,14,15]

def test6 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 16 → Fin 108 := ![21,18,2,25,4,5,6,7,8,24,10,11,12,13,14,15]

def test7 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 16 → Fin 108 := ![21,18,25,3,4,5,6,7,8,24,10,11,12,13,14,15]

def test8 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 16 → Fin 108 := ![21,18,2,26,4,5,6,7,25,24,10,11,12,13,14,15]

def test9 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 16 → Fin 108 := ![21,18,2,3,26,5,6,7,25,24,10,11,12,13,14,15]

def test10 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 16 → Fin 108 := ![21,26,2,3,4,5,6,7,25,24,10,11,12,13,14,15]

def test11 : PaidTree.Plan ledger 16 :=
  (.endCut face4)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 16 → Fin 108 := ![21,18,2,3,4,26,6,7,25,24,10,11,12,13,14,15]

def test12 : PaidTree.Plan ledger 16 :=
  (.endCut face5)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 16 → Fin 108 := ![21,18,26,3,4,5,6,7,25,24,10,11,12,13,14,15]

def test13 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,26,7,25,24,10,11,12,13,14,15]

def test14 : PaidTree.Plan ledger 16 :=
  (.fork r0 14 8 (.endCut face76) (.endCut face76))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,6,7,25,24,10,11,12,13,14,15]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {3,4,1,5,2,6}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 26) node9 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node10 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node11 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node12 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node13 (by decide +kernel)
  · exact take_child (i := 6) (t := 26) node14 (by decide +kernel)

def selector16 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,25,7,8,24,10,11,12,13,14,15]

def test16 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,6,7,8,24,10,11,12,13,14,15]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {1,4,3,2,8,6}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 25) node5 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node6 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node7 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node8 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node15 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node16 (by decide +kernel)

def selector18 : Fin 16 → Fin 108 := ![21,18,2,20,4,5,6,7,24,16,10,11,12,13,14,15]

def test18 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 16 → Fin 108 := ![21,18,2,3,20,5,6,7,24,16,10,11,12,13,14,15]

def test19 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 16 → Fin 108 := ![21,18,2,3,4,20,6,7,24,16,10,11,12,13,14,15]

def test20 : PaidTree.Plan ledger 16 :=
  (.endCut face5)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 16 → Fin 108 := ![21,18,20,3,4,5,6,7,24,16,10,11,12,13,14,15]

def test21 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,20,7,24,16,10,11,12,13,14,15]

def test22 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 16 → Fin 108 := ![21,18,2,28,4,5,6,7,24,20,10,11,12,13,14,15]

def test23 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 16 → Fin 108 := ![21,18,2,3,28,5,6,7,24,20,10,11,12,13,14,15]

def test24 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 16 → Fin 108 := ![21,28,2,3,4,5,6,7,24,20,10,11,12,13,14,15]

def test25 : PaidTree.Plan ledger 16 :=
  (.endCut face4)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,6,7,28,20,10,11,12,13,14,15]

def test26 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,28,7,24,20,10,11,12,13,14,15]

def test27 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,6,7,24,20,10,11,12,13,14,15]

theorem node28 : Proves ledger selector28 := by
  refine divide (g := {3,4,1,8,6}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 28) node23 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node24 (by decide +kernel)
  · exact take_child (i := 1) (t := 28) node25 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node26 (by decide +kernel)
  · exact take_child (i := 6) (t := 28) node27 (by decide +kernel)

def selector29 : Fin 16 → Fin 108 := ![21,18,2,3,4,5,6,7,24,16,10,11,12,13,14,15]

theorem node29 : Proves ledger selector29 := by
  refine divide (g := {3,4,5,2,6,9}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 20) node18 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node19 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node20 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node21 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node22 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node28 (by decide +kernel)

def selector30 : Fin 16 → Fin 108 := ![0,18,2,3,4,5,6,7,8,16,10,11,12,13,14,15]

def test30 : PaidTree.Plan ledger 16 :=
  (.fork r2 9 0 (.proved selector4 node4) (.fork r1 9 8 (.proved selector17 node17) (.proved selector29 node29)))

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 16 → Fin 108 := ![0,1,2,30,4,5,6,7,18,16,10,11,12,13,14,15]

def test31 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,6,7,18,30,10,11,12,13,14,15]

def test32 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 16 → Fin 108 := ![0,1,2,3,4,30,6,7,18,16,10,11,12,13,14,15]

def test33 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,30,7,18,16,10,11,12,13,14,15]

def test34 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 16 → Fin 108 := ![0,1,2,3,30,5,6,7,18,16,10,11,12,13,14,15]

def test35 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,6,7,30,16,10,11,12,13,14,15]

def test36 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 16 → Fin 108 := ![0,1,30,3,4,5,6,7,18,16,10,11,12,13,14,15]

def test37 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,6,7,18,16,10,11,12,13,14,15]

theorem node38 : Proves ledger selector38 := by
  refine divide (g := {3,9,5,6,4,8,2}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 30) node31 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node32 (by decide +kernel)
  · exact take_child (i := 5) (t := 30) node33 (by decide +kernel)
  · exact take_child (i := 6) (t := 30) node34 (by decide +kernel)
  · exact take_child (i := 4) (t := 30) node35 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node36 (by decide +kernel)
  · exact take_child (i := 2) (t := 30) node37 (by decide +kernel)

def selector39 : Fin 16 → Fin 108 := ![0,23,2,3,4,25,6,7,8,16,10,11,12,13,14,15]

def test39 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 16 → Fin 108 := ![0,23,2,25,4,18,6,7,8,16,10,11,12,13,14,15]

def test40 : PaidTree.Plan ledger 16 :=
  (.endCut face15)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 16 → Fin 108 := ![0,23,2,3,25,18,6,7,8,16,10,11,12,13,14,15]

def test41 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 16 → Fin 108 := ![0,23,2,3,4,18,25,7,8,16,10,11,12,13,14,15]

def test42 : PaidTree.Plan ledger 16 :=
  (.fork r3 8 5 (.endCut face76) (.endCut face76))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 16 → Fin 108 := ![0,23,2,3,4,18,6,7,25,16,10,11,12,13,14,15]

def test43 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 16 → Fin 108 := ![0,23,25,3,4,18,6,7,8,16,10,11,12,13,14,15]

def test44 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector45 : Fin 16 → Fin 108 := ![0,23,2,3,4,18,6,7,8,16,10,11,12,13,14,15]

theorem node45 : Proves ledger selector45 := by
  refine divide (g := {5,3,4,6,8,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node39 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node40 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node41 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node42 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node43 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node44 (by decide +kernel)

def selector46 : Fin 16 → Fin 108 := ![0,1,2,3,4,18,6,7,23,16,10,11,12,13,14,15]

def test46 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 16 → Fin 108 := ![0,1,2,23,4,18,6,7,22,16,10,11,12,13,14,15]

def test47 : PaidTree.Plan ledger 16 :=
  (.endCut face13)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 16 → Fin 108 := ![0,22,2,23,4,18,6,7,8,16,10,11,12,13,14,15]

def test48 : PaidTree.Plan ledger 16 :=
  (.endCut face15)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 16 → Fin 108 := ![0,1,2,23,4,22,6,7,8,16,10,11,12,13,14,15]

def test49 : PaidTree.Plan ledger 16 :=
  (.endCut face17)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 16 → Fin 108 := ![0,1,2,23,4,18,6,7,8,16,10,11,12,13,14,15]

theorem node50 : Proves ledger selector50 := by
  refine divide (g := {8,1,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 22) node47 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node48 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node49 (by decide +kernel)

def selector51 : Fin 16 → Fin 108 := ![0,1,2,3,4,18,6,7,8,16,10,11,12,13,14,15]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {1,8,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 23) node45 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node46 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node50 (by decide +kernel)

def selector52 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,6,7,8,16,10,11,12,13,14,15]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {1,8,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 18) node30 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node38 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node51 (by decide +kernel)

def selector53 : Fin 16 → Fin 108 := ![16,1,2,3,4,5,6,7,23,9,10,11,12,13,14,15]

def test53 : PaidTree.Plan ledger 16 :=
  (.endCut face18)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 16 → Fin 108 := ![29,31,2,3,4,5,6,7,24,33,10,11,12,13,14,15]

def test54 : PaidTree.Plan ledger 16 :=
  (.endCut face20)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 16 → Fin 108 := ![16,31,2,3,4,29,6,7,24,33,10,11,12,13,14,15]

def test55 : PaidTree.Plan ledger 16 :=
  (.endCut face21)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 16 → Fin 108 := ![16,31,2,29,4,5,6,7,24,33,10,11,12,13,14,15]

def test56 : PaidTree.Plan ledger 16 :=
  (.endCut face22)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 16 → Fin 108 := ![16,31,2,3,4,5,29,7,24,33,10,11,12,13,14,15]

def test57 : PaidTree.Plan ledger 16 :=
  (.fork r5 6 2 (.fork r4 11 2 (.endCut face185) (.endCut face147)) (.endCut face19))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 16 → Fin 108 := ![16,31,2,3,4,5,6,7,24,33,10,11,12,13,14,15]

theorem node58 : Proves ledger selector58 := by
  refine divide (g := {0,5,3,6}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 29) node54 (by decide +kernel)
  · exact take_child (i := 5) (t := 29) node55 (by decide +kernel)
  · exact take_child (i := 3) (t := 29) node56 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node57 (by decide +kernel)

def selector59 : Fin 16 → Fin 108 := ![16,31,2,3,4,19,6,7,33,9,10,32,12,13,14,15]

def test59 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 16 → Fin 108 := ![16,31,2,3,19,5,6,7,33,9,10,32,12,13,14,15]

def test60 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 16 → Fin 108 := ![19,31,2,3,4,5,6,7,33,9,10,32,12,13,14,15]

def test61 : PaidTree.Plan ledger 16 :=
  (.endCut face152)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 16 → Fin 108 := ![16,31,2,19,4,5,6,7,33,9,10,32,12,13,14,15]

def test62 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 16 → Fin 108 := ![16,31,19,3,4,5,6,7,33,9,10,32,12,13,14,15]

def test63 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 16 → Fin 108 := ![16,31,2,3,4,5,6,7,33,9,10,32,12,13,14,15]

theorem node64 : Proves ledger selector64 := by
  refine divide (g := {5,4,0,3,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node59 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node60 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node61 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node62 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node63 (by decide +kernel)

def selector65 : Fin 16 → Fin 108 := ![16,23,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test65 : PaidTree.Plan ledger 16 :=
  (.fork r8 2 1 (.endCut face19) (.fork r7 8 0 (.fork r6 9 8 (.proved selector58 node58) (.fork r4 11 2 (.proved selector64 node64) (.endCut face19))) (.fork r6 9 0 (.endCut face177) (.endCut face189))))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 16 → Fin 108 := ![16,1,2,31,4,5,35,7,18,9,10,11,12,13,14,15]

def test66 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 16 → Fin 108 := ![16,18,2,31,4,5,35,7,8,9,10,11,12,13,14,15]

def test67 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 16 → Fin 108 := ![16,1,2,31,4,18,35,7,8,9,10,11,12,13,14,15]

def test68 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 16 → Fin 108 := ![16,1,2,31,4,5,35,7,8,9,10,11,12,13,14,15]

theorem node69 : Proves ledger selector69 := by
  refine divide (g := {8,1,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 18) node66 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node67 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node68 (by decide +kernel)

def selector70 : Fin 16 → Fin 108 := ![16,1,2,35,4,5,6,7,8,9,10,11,12,13,14,15]

def test70 : PaidTree.Plan ledger 16 :=
  (.fork r9 3 1 (.endCut face31) (.endCut face48))

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 16 → Fin 108 := ![16,1,2,31,35,5,6,7,8,9,10,11,12,13,14,15]

def test71 : PaidTree.Plan ledger 16 :=
  (.endCut face33)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 16 → Fin 108 := ![16,1,2,31,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {6,3,4}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 35) node69 (by decide +kernel)
  · exact take_child (i := 3) (t := 35) node70 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node71 (by decide +kernel)

def selector73 : Fin 16 → Fin 108 := ![16,1,31,23,4,5,6,7,18,9,10,11,12,13,14,15]

def test73 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 16 → Fin 108 := ![16,18,31,23,4,5,6,7,8,9,10,11,12,13,14,15]

def test74 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 16 → Fin 108 := ![16,1,31,23,4,18,6,7,8,9,10,11,12,13,14,15]

def test75 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 16 → Fin 108 := ![16,1,31,23,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node76 : Proves ledger selector76 := by
  refine divide (g := {8,1,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 18) node73 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node74 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node75 (by decide +kernel)

def selector77 : Fin 16 → Fin 108 := ![16,1,2,23,4,5,6,7,8,9,10,11,12,13,14,15]

def test77 : PaidTree.Plan ledger 16 :=
  (.fork r10 3 2 (.proved selector72 node72) (.proved selector76 node76))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 16 → Fin 108 := ![16,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node78 : Proves ledger selector78 := by
  refine divide (g := {8,1,3}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 23) node53 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node65 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node77 (by decide +kernel)

def selector79 : Fin 16 → Fin 108 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test79 : PaidTree.Plan ledger 16 :=
  (.fork r11 9 0 (.proved selector52 node52) (.proved selector78 node78))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 16 → Fin 108 := ![39,0,2,3,4,5,6,7,8,19,10,11,12,13,14,15]

def test80 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 16 → Fin 108 := ![39,0,2,19,4,5,6,7,8,16,10,11,12,13,14,15]

def test81 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 16 → Fin 108 := ![39,0,2,3,4,19,6,7,8,16,10,11,12,13,14,15]

def test82 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 16 → Fin 108 := ![39,0,2,3,19,5,6,7,8,16,10,11,12,13,14,15]

def test83 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 16 → Fin 108 := ![39,0,19,3,4,5,6,7,8,16,10,11,12,13,14,15]

def test84 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector85 : Fin 16 → Fin 108 := ![39,0,2,3,4,5,6,7,8,16,10,11,12,13,14,15]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {9,3,5,4,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node80 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node81 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node82 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node83 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node84 (by decide +kernel)

def selector86 : Fin 16 → Fin 108 := ![39,16,2,3,4,19,6,7,8,9,10,11,12,13,14,15]

def test86 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 16 → Fin 108 := ![39,16,2,3,19,5,6,7,8,9,10,11,12,13,14,15]

def test87 : PaidTree.Plan ledger 16 :=
  (.fork r12 4 0 (.endCut face130) (.endCut face42))

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 16 → Fin 108 := ![39,16,19,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test88 : PaidTree.Plan ledger 16 :=
  (.fork r12 2 0 (.endCut face43) (.fork r14 8 2 (.endCut face44) (.fork r13 2 1 (.endCut face45) (.endCut face46))))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 16 → Fin 108 := ![39,16,2,19,4,5,6,7,8,9,10,11,12,13,14,15]

def test89 : PaidTree.Plan ledger 16 :=
  (.fork r12 3 0 (.endCut face47) (.endCut face48))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 16 → Fin 108 := ![39,19,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test90 : PaidTree.Plan ledger 16 :=
  (.fork r14 8 1 (.fork r15 8 0 (.endCut face49) (.endCut face152)) (.endCut face50))

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 16 → Fin 108 := ![39,16,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node91 : Proves ledger selector91 := by
  refine divide (g := {5,4,2,3,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node86 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node87 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node88 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node89 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node90 (by decide +kernel)

def selector92 : Fin 16 → Fin 108 := ![39,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test92 : PaidTree.Plan ledger 16 :=
  (.fork r11 9 1 (.proved selector85 node85) (.proved selector91 node91))

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15]

def test93 : PaidTree.Plan ledger 16 :=
  (.endCut face51)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,7,16,31,10,11,12,13,14,15]

def test94 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 16 → Fin 108 := ![39,0,1,2,31,4,5,7,16,43,10,11,12,13,14,15]

def test95 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 16 → Fin 108 := ![39,0,1,2,31,43,5,7,16,9,10,11,12,13,14,15]

def test96 : PaidTree.Plan ledger 16 :=
  (.endCut face200)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 16 → Fin 108 := ![39,43,1,2,31,4,5,7,16,9,10,11,12,13,14,15]

def test97 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 16 → Fin 108 := ![39,0,1,2,31,4,5,7,16,9,10,11,12,13,14,15]

theorem node98 : Proves ledger selector98 := by
  refine divide (g := {9,5,1}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 43) node95 (by decide +kernel)
  · exact take_child (i := 5) (t := 43) node96 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node97 (by decide +kernel)

def selector99 : Fin 16 → Fin 108 := ![39,31,1,19,3,4,5,7,16,9,10,11,12,13,14,15]

def test99 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 16 → Fin 108 := ![39,31,1,2,3,4,5,7,19,9,10,11,12,13,14,15]

def test100 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 16 → Fin 108 := ![39,31,1,2,3,19,5,7,16,9,10,11,12,13,14,15]

def test101 : PaidTree.Plan ledger 16 :=
  (.endCut face190)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 16 → Fin 108 := ![39,31,1,2,3,4,19,7,16,9,10,11,12,13,14,15]

def test102 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 16 → Fin 108 := ![39,31,1,2,19,4,5,7,16,9,10,11,12,13,14,15]

def test103 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 16 → Fin 108 := ![39,31,1,2,3,4,5,7,16,9,10,11,12,13,14,15]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {3,8,5,6,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node99 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node100 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node101 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node102 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node103 (by decide +kernel)

def selector105 : Fin 16 → Fin 108 := ![39,0,1,31,3,4,5,7,16,43,10,11,12,13,14,15]

def test105 : PaidTree.Plan ledger 16 :=
  (.endCut face124)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 16 → Fin 108 := ![39,43,1,31,3,4,5,7,16,9,10,11,12,13,14,15]

def test106 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 16 → Fin 108 := ![39,0,1,31,3,43,5,7,16,49,10,11,12,13,14,15]

def test107 : PaidTree.Plan ledger 16 :=
  (.endCut face124)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 16 → Fin 108 := ![39,49,1,31,3,43,5,7,16,9,10,11,12,13,14,15]

def test108 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 16 → Fin 108 := ![39,0,1,49,3,43,5,7,16,9,10,11,12,13,14,15]

def test109 : PaidTree.Plan ledger 16 :=
  (.endCut face59)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 16 → Fin 108 := ![39,0,1,31,3,43,5,7,16,9,10,11,12,13,14,15]

theorem node110 : Proves ledger selector110 := by
  refine divide (g := {9,1,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 49) node107 (by decide +kernel)
  · exact take_child (i := 1) (t := 49) node108 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node109 (by decide +kernel)

def selector111 : Fin 16 → Fin 108 := ![39,0,1,31,3,4,5,7,16,9,10,11,12,13,14,15]

theorem node111 : Proves ledger selector111 := by
  refine divide (g := {9,1,5}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 43) node105 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node106 (by decide +kernel)
  · exact take_child (i := 5) (t := 43) node110 (by decide +kernel)

def selector112 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,7,16,9,10,11,12,13,14,15]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {9,4,1,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node94 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node98 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node104 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node111 (by decide +kernel)

def selector113 : Fin 16 → Fin 108 := ![39,0,16,2,40,4,5,7,8,18,10,11,12,13,14,15]

def test113 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 16 → Fin 108 := ![39,0,16,2,3,40,5,7,8,18,10,11,12,13,14,15]

def test114 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 16 → Fin 108 := ![39,0,16,40,3,4,5,7,8,18,10,11,12,13,14,15]

def test115 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 16 → Fin 108 := ![39,0,16,2,19,4,40,7,8,18,10,11,12,13,14,15]

def test116 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,40,7,8,19,10,11,12,13,14,15]

def test117 : PaidTree.Plan ledger 16 :=
  (.fork r16 9 8 (.endCut face37) (.endCut face37))

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 16 → Fin 108 := ![39,0,16,2,3,19,40,7,8,18,10,11,12,13,14,15]

def test118 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 16 → Fin 108 := ![39,0,16,19,3,4,40,7,8,18,10,11,12,13,14,15]

def test119 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,40,7,8,18,10,11,12,13,14,15]

theorem node120 : Proves ledger selector120 := by
  refine divide (g := {4,9,5,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node116 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node117 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node118 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node119 (by decide +kernel)

def selector121 : Fin 16 → Fin 108 := ![39,0,40,2,19,4,5,7,8,18,10,11,12,13,14,15]

def test121 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 16 → Fin 108 := ![39,0,40,2,3,4,5,7,8,19,10,11,12,13,14,15]

def test122 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 16 → Fin 108 := ![39,0,40,2,3,19,5,7,8,18,10,11,12,13,14,15]

def test123 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 16 → Fin 108 := ![39,0,40,19,3,4,5,7,8,18,10,11,12,13,14,15]

def test124 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 16 → Fin 108 := ![39,0,40,2,3,4,5,7,8,18,10,11,12,13,14,15]

theorem node125 : Proves ledger selector125 := by
  refine divide (g := {4,9,5,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node121 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node122 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node123 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node124 (by decide +kernel)

def selector126 : Fin 16 → Fin 108 := ![40,0,16,2,3,4,5,7,8,18,10,11,12,13,14,15]

def test126 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector127 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,5,7,8,18,10,11,12,13,14,15]

theorem node127 : Proves ledger selector127 := by
  refine divide (g := {4,5,3,6,2,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node113 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node114 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node115 (by decide +kernel)
  · exact take_child (i := 6) (t := 40) node120 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node125 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node126 (by decide +kernel)

def selector128 : Fin 16 → Fin 108 := ![39,51,16,2,3,4,40,7,8,33,10,11,12,13,14,15]

def test128 : PaidTree.Plan ledger 16 :=
  (.endCut face135)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 16 → Fin 108 := ![39,51,16,2,3,40,5,7,8,33,10,11,12,13,14,15]

def test129 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 16 → Fin 108 := ![39,51,16,2,40,4,5,7,8,33,10,11,12,13,14,15]

def test130 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 16 → Fin 108 := ![39,51,16,40,3,4,5,7,8,33,10,11,12,13,14,15]

def test131 : PaidTree.Plan ledger 16 :=
  (.endCut face43)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 16 → Fin 108 := ![39,51,40,2,3,4,5,7,8,33,10,11,12,13,14,15]

def test132 : PaidTree.Plan ledger 16 :=
  (.fork r18 5 1 (.endCut face130) (.fork r17 9 0 (.endCut face143) (.fork r4 11 3 (.endCut face73) (.endCut face147))))

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 16 → Fin 108 := ![40,57,16,2,3,4,52,7,62,33,10,11,12,13,14,15]

def test133 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 16 → Fin 108 := ![40,57,52,2,3,4,5,7,62,33,10,11,12,13,14,15]

def test134 : PaidTree.Plan ledger 16 :=
  (.endCut face73)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 16 → Fin 108 := ![40,57,16,2,3,52,5,7,62,33,10,11,12,13,14,15]

def test135 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 16 → Fin 108 := ![40,57,16,2,52,4,5,7,62,33,10,11,12,13,14,15]

def test136 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 16 → Fin 108 := ![40,57,16,52,3,4,5,7,62,33,10,11,12,13,14,15]

def test137 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 16 → Fin 108 := ![40,57,16,2,3,4,5,7,52,33,10,11,12,13,14,15]

def test138 : PaidTree.Plan ledger 16 :=
  (.fork r19 9 1 (.endCut face74) (.fork r4 11 3 (.endCut face75) (.endCut face147)))

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 16 → Fin 108 := ![40,57,16,2,3,4,5,7,62,33,10,11,12,13,14,15]

theorem node139 : Proves ledger selector139 := by
  refine divide (g := {6,2,5,4,3,8}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 52) node133 (by decide +kernel)
  · exact take_child (i := 2) (t := 52) node134 (by decide +kernel)
  · exact take_child (i := 5) (t := 52) node135 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node136 (by decide +kernel)
  · exact take_child (i := 3) (t := 52) node137 (by decide +kernel)
  · exact take_child (i := 8) (t := 52) node138 (by decide +kernel)

def selector140 : Fin 16 → Fin 108 := ![40,51,16,2,3,4,5,7,8,33,10,11,12,13,14,15]

def test140 : PaidTree.Plan ledger 16 :=
  (.fork r22 8 1 (.fork r18 5 1 (.endCut face158) (.proved selector139 node139)) (.fork r21 5 1 (.endCut face158) (.fork r20 9 1 (.endCut face76) (.fork r4 11 3 (.endCut face77) (.endCut face147)))))

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 16 → Fin 108 := ![39,51,16,2,3,4,5,7,8,33,10,11,12,13,14,15]

theorem node141 : Proves ledger selector141 := by
  refine divide (g := {6,5,4,3,2,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 40) node128 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node129 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node130 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node131 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node132 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node140 (by decide +kernel)

def selector142 : Fin 16 → Fin 108 := ![57,18,16,2,40,4,5,7,8,33,10,11,12,13,14,15]

def test142 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 16 → Fin 108 := ![40,18,16,2,3,45,5,7,8,33,10,11,12,13,14,15]

def test143 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 16 → Fin 108 := ![40,18,16,2,45,4,5,7,8,33,10,11,12,13,14,15]

def test144 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 16 → Fin 108 := ![40,18,16,2,3,4,45,7,8,33,10,11,12,13,14,15]

def test145 : PaidTree.Plan ledger 16 :=
  (.endCut face79)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 16 → Fin 108 := ![40,18,16,45,3,4,5,7,8,33,10,11,12,13,14,15]

def test146 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 16 → Fin 108 := ![40,18,16,2,3,4,5,7,8,45,10,11,12,13,14,15]

def test147 : PaidTree.Plan ledger 16 :=
  (.fork r23 11 9 (.endCut face77) (.endCut face76))

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 16 → Fin 108 := ![40,18,16,2,3,4,5,7,8,33,10,11,12,13,14,15]

theorem node148 : Proves ledger selector148 := by
  refine divide (g := {5,4,6,3,9}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 45) node143 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node144 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node145 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node146 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node147 (by decide +kernel)

def selector149 : Fin 16 → Fin 108 := ![57,18,16,40,3,4,5,7,8,33,10,11,12,13,14,15]

def test149 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 16 → Fin 108 := ![57,18,16,2,3,4,5,7,8,33,10,11,12,13,14,15]

theorem node150 : Proves ledger selector150 := by
  refine divide (g := {4,0,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node142 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node148 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node149 (by decide +kernel)

def selector151 : Fin 16 → Fin 108 := ![39,51,16,2,3,19,5,7,33,44,10,11,12,13,14,15]

def test151 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 16 → Fin 108 := ![39,51,16,2,3,4,19,7,33,44,10,11,12,13,14,15]

def test152 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 16 → Fin 108 := ![39,51,16,2,19,4,5,7,33,44,10,11,12,13,14,15]

def test153 : PaidTree.Plan ledger 16 :=
  (.endCut face90)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 16 → Fin 108 := ![39,51,16,19,3,4,5,7,33,44,10,11,12,13,14,15]

def test154 : PaidTree.Plan ledger 16 :=
  (.endCut face84)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 16 → Fin 108 := ![39,57,19,2,3,4,45,7,33,44,10,11,12,13,14,15]

def test155 : PaidTree.Plan ledger 16 :=
  (.endCut face85)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 16 → Fin 108 := ![39,57,19,2,3,45,5,7,33,44,10,11,12,13,14,15]

def test156 : PaidTree.Plan ledger 16 :=
  (.fork r25 5 1 (.endCut face81) (.endCut face119))

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 16 → Fin 108 := ![39,57,19,45,3,4,5,7,33,44,10,11,12,13,14,15]

def test157 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 16 → Fin 108 := ![39,57,19,2,3,4,5,7,45,44,10,11,12,13,14,15]

def test158 : PaidTree.Plan ledger 16 :=
  (.fork r26 8 0 (.endCut face96) (.fork r25 8 1 (.endCut face96) (.endCut face184)))

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 16 → Fin 108 := ![39,57,19,2,45,4,5,7,33,44,10,11,12,13,14,15]

def test159 : PaidTree.Plan ledger 16 :=
  (.endCut face90)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 16 → Fin 108 := ![39,57,19,2,3,4,5,7,33,44,10,11,12,13,14,15]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {6,5,3,8,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 45) node155 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node156 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node157 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node158 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node159 (by decide +kernel)

def selector161 : Fin 16 → Fin 108 := ![39,51,19,2,3,4,5,7,33,44,10,11,12,13,14,15]

def test161 : PaidTree.Plan ledger 16 :=
  (.fork r18 5 1 (.endCut face81) (.proved selector160 node160))

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 16 → Fin 108 := ![39,51,16,2,3,4,5,7,33,44,10,11,12,13,14,15]

theorem node162 : Proves ledger selector162 := by
  refine divide (g := {5,6,4,3,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node151 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node152 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node153 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node154 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node161 (by decide +kernel)

def selector163 : Fin 16 → Fin 108 := ![57,18,16,2,3,65,5,7,33,44,10,11,12,13,14,15]

def test163 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 16 → Fin 108 := ![57,18,16,19,3,4,65,7,33,44,10,11,12,13,14,15]

def test164 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector165 : Fin 16 → Fin 108 := ![57,18,16,2,3,19,65,7,33,44,10,11,12,13,14,15]

def test165 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 16 → Fin 108 := ![57,19,16,2,3,4,65,7,33,44,10,11,12,13,14,15]

def test166 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 16 → Fin 108 := ![57,18,16,2,19,4,65,7,33,44,10,11,12,13,14,15]

def test167 : PaidTree.Plan ledger 16 :=
  (.endCut face90)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 16 → Fin 108 := ![57,18,16,2,3,4,65,7,33,44,10,11,12,13,14,15]

theorem node168 : Proves ledger selector168 := by
  refine divide (g := {3,5,1,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node164 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node165 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node166 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node167 (by decide +kernel)

def selector169 : Fin 16 → Fin 108 := ![57,18,16,65,3,4,5,7,33,44,10,11,12,13,14,15]

def test169 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 16 → Fin 108 := ![65,18,16,2,3,4,5,7,33,44,10,11,12,13,14,15]

def test170 : PaidTree.Plan ledger 16 :=
  (.fork r27 11 0 (.endCut face185) (.fork r4 11 3 (.endCut face185) (.endCut face147)))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 16 → Fin 108 := ![57,18,16,2,65,4,5,7,33,44,10,11,12,13,14,15]

def test171 : PaidTree.Plan ledger 16 :=
  (.endCut face90)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 16 → Fin 108 := ![57,18,16,2,3,4,5,7,33,44,10,11,12,13,14,15]

theorem node172 : Proves ledger selector172 := by
  refine divide (g := {5,6,3,0,4}) (t := 65) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 65) node163 (by decide +kernel)
  · exact take_child (i := 6) (t := 65) node168 (by decide +kernel)
  · exact take_child (i := 3) (t := 65) node169 (by decide +kernel)
  · exact take_child (i := 0) (t := 65) node170 (by decide +kernel)
  · exact take_child (i := 4) (t := 65) node171 (by decide +kernel)

def selector173 : Fin 16 → Fin 108 := ![39,18,44,2,3,37,5,7,17,9,10,11,12,13,14,15]

def test173 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 16 → Fin 108 := ![39,18,44,2,37,4,5,7,17,9,10,11,12,13,14,15]

def test174 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 16 → Fin 108 := ![39,18,44,37,3,4,5,7,17,9,10,11,12,13,14,15]

def test175 : PaidTree.Plan ledger 16 :=
  (.fork r29 4 3 (.endCut face94) (.endCut face95))

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 16 → Fin 108 := ![39,18,44,19,3,4,5,7,41,9,10,11,12,13,14,15]

def test176 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 16 → Fin 108 := ![39,18,44,2,3,19,5,7,41,9,10,11,12,13,14,15]

def test177 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 16 → Fin 108 := ![39,19,44,2,3,4,5,7,41,9,10,11,12,13,14,15]

def test178 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 16 → Fin 108 := ![39,18,44,2,19,4,5,7,41,9,10,11,12,13,14,15]

def test179 : PaidTree.Plan ledger 16 :=
  (.endCut face132)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 16 → Fin 108 := ![39,18,44,2,3,4,5,7,41,9,10,11,12,13,14,15]

theorem node180 : Proves ledger selector180 := by
  refine divide (g := {3,5,1,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node176 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node177 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node178 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node179 (by decide +kernel)

def selector181 : Fin 16 → Fin 108 := ![39,18,44,2,3,4,5,7,37,9,10,11,12,13,14,15]

def test181 : PaidTree.Plan ledger 16 :=
  (.fork r15 8 0 (.proved selector180 node180) (.fork r31 11 8 (.endCut face98) (.fork r30 9 1 (.endCut face99) (.endCut face96))))

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 16 → Fin 108 := ![39,18,44,2,3,4,5,7,17,9,10,11,12,13,14,15]

theorem node182 : Proves ledger selector182 := by
  refine divide (g := {5,4,3,8}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node173 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node174 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node175 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node181 (by decide +kernel)

def selector183 : Fin 16 → Fin 108 := ![39,62,44,69,3,4,5,7,54,9,10,11,12,13,14,15]

def test183 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 16 → Fin 108 := ![39,62,44,2,69,4,5,7,54,9,10,11,12,13,14,15]

def test184 : PaidTree.Plan ledger 16 :=
  (.endCut face132)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 16 → Fin 108 := ![39,62,44,2,3,69,5,7,54,9,10,11,12,13,14,15]

def test185 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 16 → Fin 108 := ![39,62,69,2,3,4,5,7,54,9,10,11,12,13,14,15]

def test186 : PaidTree.Plan ledger 16 :=
  (.fork r32 2 1 (.endCut face50) (.endCut face102))

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 16 → Fin 108 := ![39,62,44,2,3,4,5,7,54,9,10,11,12,13,14,15]

theorem node187 : Proves ledger selector187 := by
  refine divide (g := {3,4,5,2}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 69) node183 (by decide +kernel)
  · exact take_child (i := 4) (t := 69) node184 (by decide +kernel)
  · exact take_child (i := 5) (t := 69) node185 (by decide +kernel)
  · exact take_child (i := 2) (t := 69) node186 (by decide +kernel)

def selector188 : Fin 16 → Fin 108 := ![54,62,44,2,3,4,58,7,33,9,10,11,12,13,14,15]

def test188 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 16 → Fin 108 := ![54,62,44,2,3,58,5,7,33,9,10,11,12,13,14,15]

def test189 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 16 → Fin 108 := ![54,62,44,2,58,4,5,7,33,9,10,11,12,13,14,15]

def test190 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 16 → Fin 108 := ![54,62,44,58,3,4,5,7,33,9,10,11,12,13,14,15]

def test191 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 16 → Fin 108 := ![54,62,58,2,3,4,5,7,33,9,10,11,12,13,14,15]

def test192 : PaidTree.Plan ledger 16 :=
  (.endCut face104)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 16 → Fin 108 := ![54,58,44,2,3,4,5,7,33,9,10,11,12,13,14,15]

def test193 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 3 (.fork r34 5 0 (.endCut face119) (.fork r33 11 3 (.endCut face105) (.endCut face147))) (.endCut face147))

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 16 → Fin 108 := ![54,62,44,2,3,4,5,7,33,9,10,11,12,13,14,15]

theorem node194 : Proves ledger selector194 := by
  refine divide (g := {6,5,4,3,2,1}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 58) node188 (by decide +kernel)
  · exact take_child (i := 5) (t := 58) node189 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node190 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node191 (by decide +kernel)
  · exact take_child (i := 2) (t := 58) node192 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node193 (by decide +kernel)

def selector195 : Fin 16 → Fin 108 := ![62,17,44,2,3,58,5,7,8,9,10,11,12,13,14,15]

def test195 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 16 → Fin 108 := ![62,17,44,58,3,4,5,7,8,9,10,11,12,13,14,15]

def test196 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 16 → Fin 108 := ![62,17,44,2,3,4,58,7,8,9,10,11,12,13,14,15]

def test197 : PaidTree.Plan ledger 16 :=
  (.endCut face107)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 16 → Fin 108 := ![62,17,44,2,58,4,5,7,8,9,10,11,12,13,14,15]

def test198 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 16 → Fin 108 := ![62,17,58,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test199 : PaidTree.Plan ledger 16 :=
  (.fork r36 9 1 (.endCut face108) (.endCut face104))

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 16 → Fin 108 := ![58,17,55,2,37,4,5,7,8,9,10,32,12,13,14,15]

def test200 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 16 → Fin 108 := ![58,17,55,2,3,37,5,7,8,9,10,32,12,13,14,15]

def test201 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 16 → Fin 108 := ![58,17,55,37,3,4,5,7,8,9,10,32,12,13,14,15]

def test202 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 16 → Fin 108 := ![58,37,55,2,3,4,5,7,8,9,10,32,12,13,14,15]

def test203 : PaidTree.Plan ledger 16 :=
  (.endCut face109)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 16 → Fin 108 := ![58,17,55,2,3,4,5,7,8,9,10,32,12,13,14,15]

theorem node204 : Proves ledger selector204 := by
  refine divide (g := {4,5,3,1}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 37) node200 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node201 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node202 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node203 (by decide +kernel)

def selector205 : Fin 16 → Fin 108 := ![58,17,44,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test205 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 3 (.fork r37 2 1 (.proved selector204 node204) (.fork r35 8 2 (.endCut face186) (.endCut face109))) (.endCut face147))

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector206 : Fin 16 → Fin 108 := ![62,17,44,2,3,4,5,7,8,9,10,11,12,13,14,15]

theorem node206 : Proves ledger selector206 := by
  refine divide (g := {5,3,6,4,2,0}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 58) node195 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node196 (by decide +kernel)
  · exact take_child (i := 6) (t := 58) node197 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node198 (by decide +kernel)
  · exact take_child (i := 2) (t := 58) node199 (by decide +kernel)
  · exact take_child (i := 0) (t := 58) node205 (by decide +kernel)

def selector207 : Fin 16 → Fin 108 := ![39,18,16,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test207 : PaidTree.Plan ledger 16 :=
  (.fork r39 9 2 (.fork r28 9 8 (.fork r24 1 0 (.proved selector141 node141) (.fork r18 5 0 (.endCut face158) (.proved selector150 node150))) (.fork r24 1 0 (.proved selector162 node162) (.fork r18 5 0 (.endCut face158) (.proved selector172 node172)))) (.fork r3 8 1 (.proved selector182 node182) (.fork r38 1 0 (.fork r35 8 2 (.fork r17 8 0 (.proved selector187 node187) (.proved selector194 node194)) (.fork r17 2 0 (.endCut face50) (.endCut face104))) (.proved selector206 node206))))

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 16 → Fin 108 := ![39,0,16,2,72,4,18,7,8,42,10,11,12,13,14,15]

def test208 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 16 → Fin 108 := ![39,0,16,72,3,4,18,7,8,42,10,11,12,13,14,15]

def test209 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,72,7,8,42,10,11,12,13,14,15]

def test210 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,18,7,72,42,10,11,12,13,14,15]

def test211 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 16 → Fin 108 := ![72,0,16,2,3,4,18,7,8,42,10,11,12,13,14,15]

def test212 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,18,7,8,42,10,11,12,13,14,15]

theorem node213 : Proves ledger selector213 := by
  refine divide (g := {4,3,6,8,0}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 72) node208 (by decide +kernel)
  · exact take_child (i := 3) (t := 72) node209 (by decide +kernel)
  · exact take_child (i := 6) (t := 72) node210 (by decide +kernel)
  · exact take_child (i := 8) (t := 72) node211 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node212 (by decide +kernel)

def selector214 : Fin 16 → Fin 108 := ![39,0,16,2,42,4,18,7,8,9,10,11,12,13,14,15]

def test214 : PaidTree.Plan ledger 16 :=
  (.endCut face112)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 16 → Fin 108 := ![39,0,16,2,3,42,18,7,8,9,10,11,12,13,14,15]

def test215 : PaidTree.Plan ledger 16 :=
  (.fork r40 10 5 (.endCut face113) (.endCut face114))

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 16 → Fin 108 := ![39,50,16,2,3,4,42,7,8,9,10,11,12,13,14,15]

def test216 : PaidTree.Plan ledger 16 :=
  (.fork r41 6 0 (.endCut face40) (.endCut face40))

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,42,7,8,50,10,11,12,13,14,15]

def test217 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,50,7,8,9,10,11,12,13,14,15]

def test218 : PaidTree.Plan ledger 16 :=
  (.endCut face51)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,42,7,8,9,10,11,12,13,14,15]

theorem node219 : Proves ledger selector219 := by
  refine divide (g := {1,9,6}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 50) node216 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node217 (by decide +kernel)
  · exact take_child (i := 6) (t := 50) node218 (by decide +kernel)

def selector220 : Fin 16 → Fin 108 := ![39,0,16,42,3,4,18,7,8,9,10,11,12,13,14,15]

def test220 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 16 → Fin 108 := ![39,42,16,2,3,4,19,7,8,9,10,11,12,13,14,15]

def test221 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 16 → Fin 108 := ![39,42,16,2,19,4,18,7,8,9,10,11,12,13,14,15]

def test222 : PaidTree.Plan ledger 16 :=
  (.fork r12 4 0 (.endCut face112) (.endCut face48))

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 16 → Fin 108 := ![39,42,16,2,3,19,18,7,8,9,10,11,12,13,14,15]

def test223 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 16 → Fin 108 := ![39,42,16,19,3,4,18,7,8,9,10,11,12,13,14,15]

def test224 : PaidTree.Plan ledger 16 :=
  (.fork r12 3 0 (.endCut face117) (.endCut face147))

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 16 → Fin 108 := ![39,42,16,2,3,4,18,7,8,9,10,11,12,13,14,15]

theorem node225 : Proves ledger selector225 := by
  refine divide (g := {6,4,5,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node221 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node222 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node223 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node224 (by decide +kernel)

def selector226 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,18,7,8,9,10,11,12,13,14,15]

theorem node226 : Proves ledger selector226 := by
  refine divide (g := {9,4,5,6,3,1}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 42) node213 (by decide +kernel)
  · exact take_child (i := 4) (t := 42) node214 (by decide +kernel)
  · exact take_child (i := 5) (t := 42) node215 (by decide +kernel)
  · exact take_child (i := 6) (t := 42) node219 (by decide +kernel)
  · exact take_child (i := 3) (t := 42) node220 (by decide +kernel)
  · exact take_child (i := 1) (t := 42) node225 (by decide +kernel)

def selector227 : Fin 16 → Fin 108 := ![39,0,16,2,3,4,5,7,8,9,10,11,12,13,14,15]

theorem node227 : Proves ledger selector227 := by
  refine divide (g := {9,1,6}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 18) node127 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node207 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node226 (by decide +kernel)

def selector228 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test228 : PaidTree.Plan ledger 16 :=
  (.fork r42 8 2 (.proved selector112 node112) (.proved selector227 node227))

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,31,81,10,11,12,13,14,15]

def test229 : PaidTree.Plan ledger 16 :=
  (.endCut face121)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,81,6,31,16,10,11,12,13,14,15]

def test230 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 16 → Fin 108 := ![39,0,1,2,81,4,5,6,31,16,10,11,12,13,14,15]

def test231 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 16 → Fin 108 := ![39,0,1,81,3,4,5,6,31,16,10,11,12,13,14,15]

def test232 : PaidTree.Plan ledger 16 :=
  (.endCut face124)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,31,16,10,11,12,13,14,15]

theorem node233 : Proves ledger selector233 := by
  refine divide (g := {9,6,4,3}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 81) node229 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node230 (by decide +kernel)
  · exact take_child (i := 4) (t := 81) node231 (by decide +kernel)
  · exact take_child (i := 3) (t := 81) node232 (by decide +kernel)

def selector234 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,23,16,10,11,12,13,14,15]

def test234 : PaidTree.Plan ledger 16 :=
  (.fork r10 8 3 (.proved selector233 node233) (.endCut face124))

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 16 → Fin 108 := ![39,0,31,2,3,4,5,6,8,19,10,11,12,13,14,15]

def test235 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 16 → Fin 108 := ![39,0,31,2,19,4,5,6,8,16,10,11,12,13,14,15]

def test236 : PaidTree.Plan ledger 16 :=
  (.fork r12 4 0 (.endCut face126) (.endCut face126))

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 16 → Fin 108 := ![39,0,31,2,3,4,19,6,8,16,10,11,12,13,14,15]

def test237 : PaidTree.Plan ledger 16 :=
  (.endCut face37)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 16 → Fin 108 := ![39,0,31,2,3,19,5,6,8,16,10,11,12,13,14,15]

def test238 : PaidTree.Plan ledger 16 :=
  (.endCut face38)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 16 → Fin 108 := ![39,0,31,19,3,4,5,6,8,16,10,11,12,13,14,15]

def test239 : PaidTree.Plan ledger 16 :=
  (.endCut face39)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector240 : Fin 16 → Fin 108 := ![39,0,31,2,3,4,5,6,8,16,10,11,12,13,14,15]

theorem node240 : Proves ledger selector240 := by
  refine divide (g := {9,4,6,5,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node235 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node236 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node237 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node238 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node239 (by decide +kernel)

def selector241 : Fin 16 → Fin 108 := ![39,0,23,2,3,4,5,6,8,16,10,11,12,13,14,15]

def test241 : PaidTree.Plan ledger 16 :=
  (.fork r8 3 2 (.endCut face39) (.proved selector240 node240))

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 16 → Fin 108 := ![39,0,1,2,23,4,5,6,76,16,10,11,12,13,14,15]

def test242 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 3 (.endCut face125) (.endCut face124))

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 16 → Fin 108 := ![39,0,76,2,23,4,5,6,8,16,10,11,12,13,14,15]

def test243 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 3 (.endCut face126) (.endCut face39))

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 16 → Fin 108 := ![39,0,1,2,76,4,5,6,18,16,10,11,12,13,14,15]

def test244 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 16 → Fin 108 := ![39,0,18,2,76,4,5,6,8,16,10,11,12,13,14,15]

def test245 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 16 → Fin 108 := ![39,0,1,2,76,4,18,6,8,16,10,11,12,13,14,15]

def test246 : PaidTree.Plan ledger 16 :=
  (.endCut face127)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 16 → Fin 108 := ![39,0,1,2,76,4,5,6,8,16,10,11,12,13,14,15]

theorem node247 : Proves ledger selector247 := by
  refine divide (g := {8,2,6}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 18) node244 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node245 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node246 (by decide +kernel)

def selector248 : Fin 16 → Fin 108 := ![39,0,1,2,23,4,5,6,8,16,10,11,12,13,14,15]

theorem node248 : Proves ledger selector248 := by
  refine divide (g := {8,2,4}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 76) node242 (by decide +kernel)
  · exact take_child (i := 2) (t := 76) node243 (by decide +kernel)
  · exact take_child (i := 4) (t := 76) node247 (by decide +kernel)

def selector249 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,8,16,10,11,12,13,14,15]

theorem node249 : Proves ledger selector249 := by
  refine divide (g := {8,2,4}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 23) node234 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node241 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node248 (by decide +kernel)

def selector250 : Fin 16 → Fin 108 := ![39,16,1,81,3,4,5,6,43,9,10,11,12,13,14,15]

def test250 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 16 → Fin 108 := ![39,16,1,2,3,4,81,6,43,9,10,11,12,13,14,15]

def test251 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 16 → Fin 108 := ![39,16,1,2,81,4,5,6,43,9,10,11,12,13,14,15]

def test252 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 16 → Fin 108 := ![39,81,1,19,3,4,5,6,43,9,10,11,12,13,14,15]

def test253 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 16 → Fin 108 := ![39,81,1,2,3,4,5,6,19,9,10,11,12,13,14,15]

def test254 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 16 → Fin 108 := ![39,81,1,2,3,4,19,6,43,9,10,11,12,13,14,15]

def test255 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 16 → Fin 108 := ![39,81,1,2,19,4,5,6,43,9,10,11,12,13,14,15]

def test256 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 16 → Fin 108 := ![39,81,1,2,3,4,5,6,43,9,10,11,12,13,14,15]

theorem node257 : Proves ledger selector257 := by
  refine divide (g := {3,8,6,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node253 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node254 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node255 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node256 (by decide +kernel)

def selector258 : Fin 16 → Fin 108 := ![39,16,1,2,3,4,5,6,43,9,10,11,12,13,14,15]

theorem node258 : Proves ledger selector258 := by
  refine divide (g := {3,6,4,1}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 81) node250 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node251 (by decide +kernel)
  · exact take_child (i := 4) (t := 81) node252 (by decide +kernel)
  · exact take_child (i := 1) (t := 81) node257 (by decide +kernel)

def selector259 : Fin 16 → Fin 108 := ![39,16,86,2,3,89,5,6,8,9,10,11,12,13,14,15]

def test259 : PaidTree.Plan ledger 16 :=
  (.endCut face130)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 16 → Fin 108 := ![39,16,86,31,3,4,5,6,89,9,10,11,12,13,14,15]

def test260 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 16 → Fin 108 := ![39,31,86,2,3,4,5,6,89,9,10,11,12,13,14,15]

def test261 : PaidTree.Plan ledger 16 :=
  (.endCut face49)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 16 → Fin 108 := ![39,16,86,2,31,4,5,6,89,9,10,11,12,13,14,15]

def test262 : PaidTree.Plan ledger 16 :=
  (.endCut face132)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 16 → Fin 108 := ![39,16,86,2,3,4,5,6,89,9,10,11,12,13,14,15]

theorem node263 : Proves ledger selector263 := by
  refine divide (g := {3,1,4}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node260 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node261 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node262 (by decide +kernel)

def selector264 : Fin 16 → Fin 108 := ![39,19,86,2,3,4,5,6,8,89,10,11,12,13,14,15]

def test264 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 16 → Fin 108 := ![39,16,86,2,19,4,5,6,8,89,10,11,12,13,14,15]

def test265 : PaidTree.Plan ledger 16 :=
  (.endCut face134)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 16 → Fin 108 := ![39,16,86,2,3,4,19,6,8,89,10,11,12,13,14,15]

def test266 : PaidTree.Plan ledger 16 :=
  (.endCut face135)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 16 → Fin 108 := ![39,16,86,2,3,19,5,6,8,89,10,11,12,13,14,15]

def test267 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 16 → Fin 108 := ![39,16,86,19,3,4,5,6,8,89,10,11,12,13,14,15]

def test268 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 16 → Fin 108 := ![39,16,86,2,3,4,5,6,8,89,10,11,12,13,14,15]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {1,4,6,5,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 19) node264 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node265 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node266 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node267 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node268 (by decide +kernel)

def selector270 : Fin 16 → Fin 108 := ![39,16,86,2,3,4,89,6,8,9,10,11,12,13,14,15]

def test270 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 16 → Fin 108 := ![90,38,86,2,3,37,5,91,24,92,10,11,12,13,14,15]

def test271 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 16 → Fin 108 := ![90,38,86,2,37,4,5,91,24,92,10,11,12,13,14,15]

def test272 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 16 → Fin 108 := ![90,38,86,2,3,4,37,91,24,92,10,11,12,13,14,15]

def test273 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 16 → Fin 108 := ![90,38,86,37,3,4,5,91,24,92,10,11,12,13,14,15]

def test274 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 16 → Fin 108 := ![90,38,86,2,3,4,5,91,37,92,10,11,12,13,14,15]

def test275 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 16 → Fin 108 := ![90,38,86,2,3,4,5,91,24,92,10,11,12,13,14,15]

theorem node276 : Proves ledger selector276 := by
  refine divide (g := {5,4,6,3,8}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node271 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node272 (by decide +kernel)
  · exact take_child (i := 6) (t := 37) node273 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node274 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node275 (by decide +kernel)

def selector277 : Fin 16 → Fin 108 := ![90,19,86,2,3,4,5,91,24,92,10,11,12,13,14,15]

def test277 : PaidTree.Plan ledger 16 :=
  (.fork r45 8 1 (.fork r44 9 8 (.fork r43 8 0 (.endCut face143) (.endCut face141)) (.endCut face143)) (.proved selector276 node276))

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 16 → Fin 108 := ![90,16,86,2,3,19,5,91,24,92,10,11,12,13,14,15]

def test278 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 16 → Fin 108 := ![90,16,86,2,19,4,5,91,24,92,10,11,12,13,14,15]

def test279 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 16 → Fin 108 := ![90,16,86,2,3,4,19,91,24,92,10,11,12,13,14,15]

def test280 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 16 → Fin 108 := ![90,16,86,19,3,4,5,91,24,92,10,11,12,13,14,15]

def test281 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector282 : Fin 16 → Fin 108 := ![90,16,86,2,3,4,5,91,24,92,10,11,12,13,14,15]

theorem node282 : Proves ledger selector282 := by
  refine divide (g := {1,5,4,6,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 19) node277 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node278 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node279 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node280 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node281 (by decide +kernel)

def selector283 : Fin 16 → Fin 108 := ![90,24,86,2,94,4,5,91,8,92,10,11,12,13,14,15]

def test283 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 16 → Fin 108 := ![90,24,86,2,3,4,94,91,8,92,10,11,12,13,14,15]

def test284 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 16 → Fin 108 := ![90,24,86,2,3,94,5,91,8,92,10,11,12,13,14,15]

def test285 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 16 → Fin 108 := ![90,24,86,94,3,4,5,91,8,92,10,11,12,13,14,15]

def test286 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 16 → Fin 108 := ![90,94,86,2,3,4,5,91,8,92,10,11,12,13,14,15]

def test287 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 16 → Fin 108 := ![90,24,86,2,3,4,5,91,8,94,10,11,12,13,14,15]

def test288 : PaidTree.Plan ledger 16 :=
  (.endCut face142)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 16 → Fin 108 := ![90,24,86,2,3,4,5,91,8,92,10,11,12,13,14,15]

theorem node289 : Proves ledger selector289 := by
  refine divide (g := {4,6,5,3,1,9}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 94) node283 (by decide +kernel)
  · exact take_child (i := 6) (t := 94) node284 (by decide +kernel)
  · exact take_child (i := 5) (t := 94) node285 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node286 (by decide +kernel)
  · exact take_child (i := 1) (t := 94) node287 (by decide +kernel)
  · exact take_child (i := 9) (t := 94) node288 (by decide +kernel)

def selector290 : Fin 16 → Fin 108 := ![91,16,86,2,3,4,19,6,8,92,10,11,12,13,14,15]

def test290 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 16 → Fin 108 := ![91,16,86,2,19,4,5,6,8,92,10,11,12,13,14,15]

def test291 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 16 → Fin 108 := ![91,16,86,2,3,19,5,6,8,92,10,11,12,13,14,15]

def test292 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 16 → Fin 108 := ![91,19,86,2,3,4,5,6,8,92,10,11,12,13,14,15]

def test293 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 16 → Fin 108 := ![91,16,86,19,3,4,5,6,8,92,10,11,12,13,14,15]

def test294 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 16 → Fin 108 := ![91,16,86,2,3,4,5,6,8,92,10,11,12,13,14,15]

theorem node295 : Proves ledger selector295 := by
  refine divide (g := {6,4,5,1,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node290 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node291 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node292 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node293 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node294 (by decide +kernel)

def selector296 : Fin 16 → Fin 108 := ![89,16,92,2,3,19,5,91,8,9,10,11,12,13,14,15]

def test296 : PaidTree.Plan ledger 16 :=
  (.endCut face144)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 16 → Fin 108 := ![89,16,92,2,3,4,19,91,8,9,10,11,12,13,14,15]

def test297 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 16 → Fin 108 := ![89,16,92,2,19,4,5,91,8,9,10,11,12,13,14,15]

def test298 : PaidTree.Plan ledger 16 :=
  (.endCut face146)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 16 → Fin 108 := ![89,16,92,19,3,4,5,91,8,9,10,11,12,13,14,15]

def test299 : PaidTree.Plan ledger 16 :=
  (.fork r48 3 0 (.endCut face43) (.endCut face147))

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 16 → Fin 108 := ![89,19,92,2,3,4,5,91,8,9,10,11,12,13,14,15]

def test300 : PaidTree.Plan ledger 16 :=
  (.fork r49 11 1 (.endCut face148) (.endCut face50))

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 16 → Fin 108 := ![89,16,92,2,3,4,5,91,8,9,10,11,12,13,14,15]

theorem node301 : Proves ledger selector301 := by
  refine divide (g := {5,6,4,3,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node296 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node297 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node298 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node299 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node300 (by decide +kernel)

def selector302 : Fin 16 → Fin 108 := ![91,16,92,2,3,4,19,6,24,9,10,11,12,13,14,15]

def test302 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 16 → Fin 108 := ![91,16,92,2,19,4,5,6,24,9,10,11,12,13,14,15]

def test303 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 16 → Fin 108 := ![91,16,92,2,3,19,5,6,24,9,10,11,12,13,14,15]

def test304 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 16 → Fin 108 := ![91,16,92,19,3,4,5,6,24,9,10,11,12,13,14,15]

def test305 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 16 → Fin 108 := ![91,19,92,2,3,4,94,6,24,33,10,11,12,13,14,15]

def test306 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 16 → Fin 108 := ![91,19,92,2,94,4,5,6,24,33,10,11,12,13,14,15]

def test307 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 16 → Fin 108 := ![91,19,92,2,3,94,5,6,24,33,10,11,12,13,14,15]

def test308 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 16 → Fin 108 := ![91,19,92,94,3,4,5,6,24,33,10,11,12,13,14,15]

def test309 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 16 → Fin 108 := ![91,19,92,2,3,4,5,6,94,33,10,11,12,13,14,15]

def test310 : PaidTree.Plan ledger 16 :=
  (.endCut face152)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 16 → Fin 108 := ![91,19,94,2,3,4,5,6,24,33,10,11,12,13,14,15]

def test311 : PaidTree.Plan ledger 16 :=
  (.endCut face177)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 16 → Fin 108 := ![91,19,92,2,3,4,5,6,24,33,10,11,12,13,14,15]

theorem node312 : Proves ledger selector312 := by
  refine divide (g := {6,4,5,3,8,2}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 94) node306 (by decide +kernel)
  · exact take_child (i := 4) (t := 94) node307 (by decide +kernel)
  · exact take_child (i := 5) (t := 94) node308 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node309 (by decide +kernel)
  · exact take_child (i := 8) (t := 94) node310 (by decide +kernel)
  · exact take_child (i := 2) (t := 94) node311 (by decide +kernel)

def selector313 : Fin 16 → Fin 108 := ![91,19,92,2,3,4,5,6,24,9,10,11,12,13,14,15]

def test313 : PaidTree.Plan ledger 16 :=
  (.fork r6 9 8 (.proved selector312 node312) (.endCut face152))

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 16 → Fin 108 := ![91,16,92,2,3,4,5,6,24,9,10,11,12,13,14,15]

theorem node314 : Proves ledger selector314 := by
  refine divide (g := {6,4,5,3,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node302 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node303 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node304 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node305 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node313 (by decide +kernel)

def selector315 : Fin 16 → Fin 108 := ![91,24,92,2,3,4,37,6,8,33,10,11,12,13,14,15]

def test315 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 16 → Fin 108 := ![91,24,92,2,37,4,5,6,8,33,10,11,12,13,14,15]

def test316 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 16 → Fin 108 := ![91,24,92,37,3,4,5,6,8,33,10,11,12,13,14,15]

def test317 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 16 → Fin 108 := ![91,24,92,2,3,37,5,6,8,33,10,11,12,13,14,15]

def test318 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 16 → Fin 108 := ![91,37,92,2,3,4,5,6,8,33,10,11,12,13,14,15]

def test319 : PaidTree.Plan ledger 16 :=
  (.endCut face73)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 16 → Fin 108 := ![91,24,92,2,3,4,5,6,8,33,10,11,12,13,14,15]

theorem node320 : Proves ledger selector320 := by
  refine divide (g := {6,4,3,5,1}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 37) node315 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node316 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node317 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node318 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node319 (by decide +kernel)

def selector321 : Fin 16 → Fin 108 := ![91,33,92,2,3,4,97,6,8,9,10,11,12,13,14,15]

def test321 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 16 → Fin 108 := ![91,33,92,2,3,97,5,6,8,9,10,11,12,13,14,15]

def test322 : PaidTree.Plan ledger 16 :=
  (.endCut face130)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 16 → Fin 108 := ![91,33,92,97,3,4,5,6,8,9,10,11,12,13,14,15]

def test323 : PaidTree.Plan ledger 16 :=
  (.endCut face43)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 16 → Fin 108 := ![91,33,92,2,97,4,5,6,8,9,10,11,12,13,14,15]

def test324 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 16 → Fin 108 := ![91,97,92,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test325 : PaidTree.Plan ledger 16 :=
  (.endCut face50)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 16 → Fin 108 := ![91,33,97,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test326 : PaidTree.Plan ledger 16 :=
  (.endCut face104)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
