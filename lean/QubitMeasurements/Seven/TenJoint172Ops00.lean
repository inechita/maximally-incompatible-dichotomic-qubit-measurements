import QubitMeasurements.Seven.TenJoint172Cut00
import QubitMeasurements.Seven.TenJoint172Cut01
import QubitMeasurements.Seven.TenJoint172Cut02
import QubitMeasurements.Seven.TenJoint172Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 22 → Fin 72 := ![23,30,2,3,26,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test0 : PaidTree.Plan ledger 22 :=
  (.endCut face4)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 22 → Fin 72 := ![26,30,2,3,4,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test1 : PaidTree.Plan ledger 22 :=
  (.endCut face14)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 22 → Fin 72 := ![23,30,2,3,4,5,6,26,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test2 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 22 → Fin 72 := ![23,30,26,3,4,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test3 : PaidTree.Plan ledger 22 :=
  (.endCut face7)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 22 → Fin 72 := ![23,30,2,26,4,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test4 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 22 → Fin 72 := ![23,30,2,3,4,5,6,7,26,9,10,11,24,13,14,15,16,17,18,19,20,21]

def test5 : PaidTree.Plan ledger 22 :=
  (.endCut face9)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 22 → Fin 72 := ![23,30,2,3,4,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21]

theorem node6 : Proves ledger selector6 := by
  refine divide (g := {4,0,7,2,3,8}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 26) node0 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node1 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node2 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node3 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node4 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node5 (by decide +kernel)

def selector7 : Fin 22 → Fin 72 := ![23,22,2,3,31,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test7 : PaidTree.Plan ledger 22 :=
  (.endCut face4)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 22 → Fin 72 := ![23,22,2,3,4,5,6,31,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test8 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 22 → Fin 72 := ![23,22,31,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test9 : PaidTree.Plan ledger 22 :=
  (.endCut face7)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 22 → Fin 72 := ![23,22,2,31,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test10 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 22 → Fin 72 := ![31,22,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test11 : PaidTree.Plan ledger 22 :=
  (.endCut face14)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 22 → Fin 72 := ![23,22,2,3,4,5,6,7,8,9,10,31,30,13,14,15,16,17,18,19,20,21]

def test12 : PaidTree.Plan ledger 22 :=
  (.endCut face1)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 22 → Fin 72 := ![23,31,2,3,26,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test13 : PaidTree.Plan ledger 22 :=
  (.endCut face4)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 22 → Fin 72 := ![26,31,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test14 : PaidTree.Plan ledger 22 :=
  (.endCut face14)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 22 → Fin 72 := ![23,31,2,3,4,5,6,26,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test15 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 22 → Fin 72 := ![23,31,26,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test16 : PaidTree.Plan ledger 22 :=
  (.endCut face7)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 22 → Fin 72 := ![23,31,2,26,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test17 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 22 → Fin 72 := ![23,31,2,3,4,5,6,7,26,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test18 : PaidTree.Plan ledger 22 :=
  (.endCut face9)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 22 → Fin 72 := ![23,31,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {4,0,7,2,3,8}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 26) node13 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node14 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node15 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node16 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node17 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node18 (by decide +kernel)

def selector20 : Fin 22 → Fin 72 := ![23,22,2,3,4,5,6,7,8,9,10,11,30,13,14,15,16,17,18,19,20,21]

theorem node20 : Proves ledger selector20 := by
  refine divide (g := {4,7,2,3,0,11,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 31) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node8 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node9 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node10 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node11 (by decide +kernel)
  · exact take_child (i := 11) (t := 31) node12 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node19 (by decide +kernel)

def selector21 : Fin 22 → Fin 72 := ![0,1,2,3,4,5,6,7,22,9,27,23,12,13,14,15,16,17,18,19,20,21]

def test21 : PaidTree.Plan ledger 22 :=
  (.endCut face17)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 22 → Fin 72 := ![0,27,2,3,4,5,6,7,22,9,10,23,12,13,14,15,16,17,18,19,20,21]

def test22 : PaidTree.Plan ledger 22 :=
  (.fork r1 8 12 (.endCut face0) (.endCut face1))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 22 → Fin 72 := ![0,1,27,3,4,5,6,7,22,9,25,23,12,13,14,15,16,17,18,19,20,21]

def test23 : PaidTree.Plan ledger 22 :=
  (.endCut face17)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 22 → Fin 72 := ![0,25,27,3,4,5,6,7,22,9,10,23,12,13,14,15,16,17,18,19,20,21]

def test24 : PaidTree.Plan ledger 22 :=
  (.fork r4 3 2 (.endCut face32) (.endCut face19))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 22 → Fin 72 := ![0,1,27,3,25,5,6,7,22,9,10,23,12,13,14,15,16,17,18,19,20,21]

def test25 : PaidTree.Plan ledger 22 :=
  (.endCut face20)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 22 → Fin 72 := ![0,1,27,3,4,5,6,7,22,9,10,23,12,13,14,15,16,17,18,19,20,21]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {10,1,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 25) node23 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node24 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node25 (by decide +kernel)

def selector27 : Fin 22 → Fin 72 := ![0,1,2,3,4,5,6,7,22,9,10,23,12,13,14,15,16,17,18,19,20,21]

theorem node27 : Proves ledger selector27 := by
  refine divide (g := {10,1,2}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 27) node21 (by decide +kernel)
  · exact take_child (i := 1) (t := 27) node22 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node26 (by decide +kernel)

def selector28 : Fin 22 → Fin 72 := ![23,1,2,3,4,5,6,7,22,9,27,11,12,13,14,15,16,17,18,19,20,21]

def test28 : PaidTree.Plan ledger 22 :=
  (.endCut face21)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 22 → Fin 72 := ![23,27,2,3,33,5,6,7,22,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test29 : PaidTree.Plan ledger 22 :=
  (.endCut face4)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 22 → Fin 72 := ![23,27,2,3,4,5,6,33,22,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test30 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 22 → Fin 72 := ![23,27,2,33,4,5,6,7,22,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test31 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 22 → Fin 72 := ![23,27,33,3,4,5,6,7,22,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test32 : PaidTree.Plan ledger 22 :=
  (.fork r6 1 3 (.endCut face30) (.endCut face105))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 22 → Fin 72 := ![23,27,2,3,4,5,6,7,33,9,10,11,30,13,14,15,16,17,18,19,20,21]

def test33 : PaidTree.Plan ledger 22 :=
  (.endCut face9)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 22 → Fin 72 := ![23,27,2,3,4,5,6,7,22,9,10,11,30,13,14,15,16,17,18,19,20,21]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {4,7,3,2,8}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 33) node29 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node30 (by decide +kernel)
  · exact take_child (i := 3) (t := 33) node31 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node32 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node33 (by decide +kernel)

def selector35 : Fin 22 → Fin 72 := ![23,27,2,3,4,5,6,7,22,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test35 : PaidTree.Plan ledger 22 :=
  (.fork r1 8 12 (.fork r4 3 1 (.endCut face105) (.fork r5 10 12 (.endCut face21) (.endCut face9))) (.proved selector34 node34))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 22 → Fin 72 := ![23,1,27,3,4,5,6,7,22,9,25,11,12,13,14,15,16,17,18,19,20,21]

def test36 : PaidTree.Plan ledger 22 :=
  (.endCut face21)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 22 → Fin 72 := ![23,1,27,3,25,5,6,7,22,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test37 : PaidTree.Plan ledger 22 :=
  (.endCut face20)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 22 → Fin 72 := ![23,25,27,3,4,5,6,7,22,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test38 : PaidTree.Plan ledger 22 :=
  (.fork r6 2 3 (.endCut face30) (.endCut face105))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 22 → Fin 72 := ![23,1,27,3,4,5,6,7,22,9,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node39 : Proves ledger selector39 := by
  refine divide (g := {10,4,1}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 25) node36 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node38 (by decide +kernel)

def selector40 : Fin 22 → Fin 72 := ![23,1,2,3,4,5,6,7,22,9,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {10,1,2}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 27) node28 (by decide +kernel)
  · exact take_child (i := 1) (t := 27) node35 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node39 (by decide +kernel)

def selector41 : Fin 22 → Fin 72 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test41 : PaidTree.Plan ledger 22 :=
  (.fork r7 1 8 (.fork r3 11 0 (.fork r1 1 12 (.fork r0 8 12 (.endCut face0) (.endCut face1)) (.endCut face1)) (.fork r1 1 12 (.fork r0 8 12 (.fork r2 0 10 (.endCut face2) (.endCut face3)) (.proved selector6 node6)) (.proved selector20 node20))) (.fork r3 11 0 (.proved selector27 node27) (.proved selector40 node40)))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 22 → Fin 72 := ![0,22,23,2,4,5,6,7,8,9,10,37,12,13,14,15,16,17,18,19,20,21]

def test42 : PaidTree.Plan ledger 22 :=
  (.endCut face32)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 22 → Fin 72 := ![37,22,23,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test43 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 22 → Fin 72 := ![0,22,23,2,4,5,6,7,37,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test44 : PaidTree.Plan ledger 22 :=
  (.fork r9 12 9 (.endCut face34) (.fork r8 12 14 (.endCut face34) (.endCut face35)))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 22 → Fin 72 := ![0,22,23,2,37,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test45 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face49) (.fork r0 8 12 (.endCut face37) (.endCut face51)))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 22 → Fin 72 := ![0,22,23,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node46 : Proves ledger selector46 := by
  refine divide (g := {11,0,8,4}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 37) node42 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node43 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node44 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node45 (by decide +kernel)

def selector47 : Fin 22 → Fin 72 := ![0,34,23,35,4,5,6,7,8,22,10,37,12,13,14,15,16,17,18,19,20,21]

def test47 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 22 → Fin 72 := ![37,34,23,35,4,5,6,7,8,22,10,11,12,13,14,15,16,17,18,19,20,21]

def test48 : PaidTree.Plan ledger 22 :=
  (.endCut face99)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 22 → Fin 72 := ![0,34,23,35,4,5,6,7,37,22,10,11,12,13,14,15,16,17,18,19,20,21]

def test49 : PaidTree.Plan ledger 22 :=
  (.endCut face53)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 22 → Fin 72 := ![0,34,23,35,37,5,6,7,8,22,10,11,12,13,14,15,16,17,18,19,20,21]

def test50 : PaidTree.Plan ledger 22 :=
  (.endCut face49)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 22 → Fin 72 := ![0,34,23,35,4,5,6,7,8,22,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {11,0,8,4}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 37) node47 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node48 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node49 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node50 (by decide +kernel)

def selector52 : Fin 22 → Fin 72 := ![0,34,23,2,4,5,6,7,8,22,10,37,12,13,35,15,16,17,18,19,20,21]

def test52 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 22 → Fin 72 := ![37,34,23,2,4,5,6,7,8,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test53 : PaidTree.Plan ledger 22 :=
  (.endCut face44)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 22 → Fin 72 := ![0,34,23,2,37,5,6,7,8,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test54 : PaidTree.Plan ledger 22 :=
  (.endCut face93)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 22 → Fin 72 := ![0,34,23,2,4,5,6,7,37,22,10,27,12,13,35,15,16,17,18,19,20,21]

def test55 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 22 → Fin 72 := ![27,34,23,2,4,5,6,7,37,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test56 : PaidTree.Plan ledger 22 :=
  (.endCut face44)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 22 → Fin 72 := ![0,34,23,27,4,5,6,7,37,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test57 : PaidTree.Plan ledger 22 :=
  (.endCut face54)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 22 → Fin 72 := ![0,34,23,2,4,5,6,7,37,22,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node58 : Proves ledger selector58 := by
  refine divide (g := {11,0,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 27) node55 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node56 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node57 (by decide +kernel)

def selector59 : Fin 22 → Fin 72 := ![0,34,23,2,4,5,6,7,8,22,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node59 : Proves ledger selector59 := by
  refine divide (g := {11,0,4,8}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 37) node52 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node53 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node54 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node58 (by decide +kernel)

def selector60 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,8,9,23,37,12,13,14,15,16,17,18,19,20,21]

def test60 : PaidTree.Plan ledger 22 :=
  (.endCut face47)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 22 → Fin 72 := ![37,34,1,2,4,5,6,7,8,9,23,11,12,13,14,15,16,17,18,19,20,21]

def test61 : PaidTree.Plan ledger 22 :=
  (.endCut face48)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 22 → Fin 72 := ![0,34,1,2,37,5,6,7,8,9,23,11,12,13,14,15,16,17,18,19,20,21]

def test62 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face49) (.fork r0 8 12 (.endCut face50) (.endCut face51)))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,37,22,23,27,12,13,35,15,16,17,18,19,20,21]

def test63 : PaidTree.Plan ledger 22 :=
  (.endCut face73)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 22 → Fin 72 := ![27,34,1,2,4,5,6,7,37,22,23,11,12,13,35,15,16,17,18,19,20,21]

def test64 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 22 → Fin 72 := ![0,34,1,27,4,5,6,7,37,22,23,11,12,13,35,15,16,17,18,19,20,21]

def test65 : PaidTree.Plan ledger 22 :=
  (.endCut face54)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,37,22,23,11,12,13,35,15,16,17,18,19,20,21]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {11,0,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 27) node63 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node64 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node65 (by decide +kernel)

def selector67 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,37,9,23,11,12,13,14,15,16,17,18,19,20,21]

def test67 : PaidTree.Plan ledger 22 :=
  (.fork r11 1 9 (.endCut face52) (.fork r10 3 14 (.endCut face53) (.proved selector66 node66)))

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,8,9,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node68 : Proves ledger selector68 := by
  refine divide (g := {11,0,4,8}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 37) node60 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node61 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node62 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node67 (by decide +kernel)

def selector69 : Fin 22 → Fin 72 := ![0,34,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test69 : PaidTree.Plan ledger 22 :=
  (.fork r12 2 10 (.fork r11 1 9 (.proved selector46 node46) (.fork r10 3 14 (.proved selector51 node51) (.proved selector59 node59))) (.proved selector68 node68))

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 22 → Fin 72 := ![27,34,1,2,3,5,6,7,24,9,23,11,12,13,35,15,16,17,18,19,20,21]

def test70 : PaidTree.Plan ledger 22 :=
  (.endCut face87)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 22 → Fin 72 := ![0,34,1,2,3,5,6,7,24,9,23,27,12,13,35,15,16,17,18,19,20,21]

def test71 : PaidTree.Plan ledger 22 :=
  (.endCut face57)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 22 → Fin 72 := ![0,34,1,27,3,5,6,7,24,9,23,11,12,13,35,15,16,17,18,19,20,21]

def test72 : PaidTree.Plan ledger 22 :=
  (.endCut face58)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 22 → Fin 72 := ![0,34,1,2,3,5,6,7,24,9,23,11,12,13,35,15,16,17,18,19,20,21]

theorem node73 : Proves ledger selector73 := by
  refine divide (g := {0,11,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 27) node70 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node71 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node72 (by decide +kernel)

def selector74 : Fin 22 → Fin 72 := ![27,34,23,2,3,5,6,7,8,38,10,11,12,13,35,15,16,17,18,19,20,21]

def test74 : PaidTree.Plan ledger 22 :=
  (.endCut face147)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 22 → Fin 72 := ![0,34,23,2,3,5,6,7,8,38,10,27,12,13,35,15,16,17,18,19,20,21]

def test75 : PaidTree.Plan ledger 22 :=
  (.endCut face96)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 22 → Fin 72 := ![0,34,23,27,3,5,6,7,8,38,10,11,12,13,35,15,16,17,18,19,20,21]

def test76 : PaidTree.Plan ledger 22 :=
  (.endCut face61)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 22 → Fin 72 := ![0,34,23,2,3,5,6,7,8,38,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node77 : Proves ledger selector77 := by
  refine divide (g := {0,11,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 27) node74 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node75 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node76 (by decide +kernel)

def selector78 : Fin 22 → Fin 72 := ![0,34,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test78 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face49) (.fork r14 10 2 (.fork r13 12 8 (.endCut face55) (.proved selector73 node73)) (.fork r9 12 9 (.endCut face55) (.proved selector77 node77))))

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 22 → Fin 72 := ![23,22,39,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test79 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,8,9,39,11,12,13,14,15,16,17,18,19,20,21]

def test80 : PaidTree.Plan ledger 22 :=
  (.endCut face66)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,39,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test81 : PaidTree.Plan ledger 22 :=
  (.endCut face71)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {2,10,8}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node79 (by decide +kernel)
  · exact take_child (i := 10) (t := 39) node80 (by decide +kernel)
  · exact take_child (i := 8) (t := 39) node81 (by decide +kernel)

def selector83 : Fin 22 → Fin 72 := ![23,34,39,2,3,4,5,6,8,22,10,11,12,13,14,15,16,17,18,19,20,21]

def test83 : PaidTree.Plan ledger 22 :=
  (.endCut face65)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,8,22,39,11,12,13,14,15,16,17,18,19,20,21]

def test84 : PaidTree.Plan ledger 22 :=
  (.endCut face66)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 22 → Fin 72 := ![23,34,27,2,3,4,5,6,39,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test85 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,39,22,27,11,12,13,35,15,16,17,18,19,20,21]

def test86 : PaidTree.Plan ledger 22 :=
  (.endCut face66)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 22 → Fin 72 := ![23,34,1,27,3,4,5,6,39,22,10,11,12,13,35,15,16,17,18,19,20,21]

def test87 : PaidTree.Plan ledger 22 :=
  (.endCut face68)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,39,22,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node88 : Proves ledger selector88 := by
  refine divide (g := {2,10,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 27) node85 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node86 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node87 (by decide +kernel)

def selector89 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,39,22,10,11,12,13,14,15,16,17,18,19,20,21]

def test89 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face68) (.proved selector88 node88))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 22 → Fin 72 := ![23,34,1,2,3,4,5,6,8,22,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node90 : Proves ledger selector90 := by
  refine divide (g := {2,10,8}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node83 (by decide +kernel)
  · exact take_child (i := 10) (t := 39) node84 (by decide +kernel)
  · exact take_child (i := 8) (t := 39) node89 (by decide +kernel)

def selector91 : Fin 22 → Fin 72 := ![0,22,39,2,3,4,5,6,8,9,10,23,12,13,14,15,16,17,18,19,20,21]

def test91 : PaidTree.Plan ledger 22 :=
  (.endCut face69)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 22 → Fin 72 := ![0,22,1,2,3,4,5,6,8,9,39,23,12,13,14,15,16,17,18,19,20,21]

def test92 : PaidTree.Plan ledger 22 :=
  (.endCut face70)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 22 → Fin 72 := ![0,22,1,2,3,4,5,6,39,9,10,23,12,13,14,15,16,17,18,19,20,21]

def test93 : PaidTree.Plan ledger 22 :=
  (.endCut face71)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 22 → Fin 72 := ![0,22,1,2,3,4,5,6,8,9,10,23,12,13,14,15,16,17,18,19,20,21]

theorem node94 : Proves ledger selector94 := by
  refine divide (g := {2,10,8}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node91 (by decide +kernel)
  · exact take_child (i := 10) (t := 39) node92 (by decide +kernel)
  · exact take_child (i := 8) (t := 39) node93 (by decide +kernel)

def selector95 : Fin 22 → Fin 72 := ![0,34,39,2,3,4,5,6,8,22,10,23,12,13,14,15,16,17,18,19,20,21]

def test95 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,8,22,39,23,12,13,14,15,16,17,18,19,20,21]

def test96 : PaidTree.Plan ledger 22 :=
  (.endCut face70)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 22 → Fin 72 := ![0,34,27,2,3,4,5,6,39,22,10,23,12,13,35,15,16,17,18,19,20,21]

def test97 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,39,22,27,23,12,13,35,15,16,17,18,19,20,21]

def test98 : PaidTree.Plan ledger 22 :=
  (.endCut face70)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 22 → Fin 72 := ![0,34,1,27,3,4,5,6,39,22,10,23,12,13,35,15,16,17,18,19,20,21]

def test99 : PaidTree.Plan ledger 22 :=
  (.endCut face68)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,39,22,10,23,12,13,35,15,16,17,18,19,20,21]

theorem node100 : Proves ledger selector100 := by
  refine divide (g := {2,10,3}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 27) node97 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node98 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node99 (by decide +kernel)

def selector101 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,39,22,10,23,12,13,14,15,16,17,18,19,20,21]

def test101 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face68) (.proved selector100 node100))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,8,22,10,23,12,13,14,15,16,17,18,19,20,21]

theorem node102 : Proves ledger selector102 := by
  refine divide (g := {2,10,8}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node95 (by decide +kernel)
  · exact take_child (i := 10) (t := 39) node96 (by decide +kernel)
  · exact take_child (i := 8) (t := 39) node101 (by decide +kernel)

def selector103 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def test103 : PaidTree.Plan ledger 22 :=
  (.fork r15 0 11 (.fork r11 1 9 (.proved selector82 node82) (.proved selector90 node90)) (.fork r11 1 9 (.proved selector94 node94) (.proved selector102 node102)))

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,26,37,12,13,14,15,16,17,18,19,20,21]

def test104 : PaidTree.Plan ledger 22 :=
  (.endCut face156)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 22 → Fin 72 := ![0,34,22,2,26,4,5,6,7,8,23,37,12,13,14,15,16,17,18,19,20,21]

def test105 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 22 → Fin 72 := ![0,34,22,2,3,26,5,6,7,8,23,37,12,13,14,15,16,17,18,19,20,21]

def test106 : PaidTree.Plan ledger 22 :=
  (.endCut face96)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,26,8,23,37,12,13,14,15,16,17,18,19,20,21]

def test107 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 22 → Fin 72 := ![0,34,22,26,3,4,5,6,7,8,23,37,12,13,14,15,16,17,18,19,20,21]

def test108 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,26,23,37,12,13,14,15,16,17,18,19,20,21]

def test109 : PaidTree.Plan ledger 22 :=
  (.endCut face73)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,23,37,12,13,14,15,16,17,18,19,20,21]

theorem node110 : Proves ledger selector110 := by
  refine divide (g := {10,4,5,8,3,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 26) node104 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node105 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node106 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node107 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node108 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node109 (by decide +kernel)

def selector111 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,8,23,25,12,13,14,15,16,17,18,19,20,21]

def test111 : PaidTree.Plan ledger 22 :=
  (.fork r17 9 2 (.endCut face73) (.fork r16 11 9 (.proved selector110 node110) (.endCut face73)))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 22 → Fin 72 := ![25,34,1,2,3,4,5,6,45,22,23,11,12,13,14,15,16,17,18,19,20,21]

def test112 : PaidTree.Plan ledger 22 :=
  (.endCut face76)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 22 → Fin 72 := ![25,34,1,45,3,4,5,6,7,22,23,11,12,13,14,15,16,17,18,19,20,21]

def test113 : PaidTree.Plan ledger 22 :=
  (.endCut face88)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 22 → Fin 72 := ![25,34,1,40,3,4,5,6,7,22,45,11,12,13,14,15,16,17,18,19,20,21]

def test114 : PaidTree.Plan ledger 22 :=
  (.endCut face88)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 22 → Fin 72 := ![40,34,1,2,3,4,5,6,7,22,45,11,12,13,14,15,16,17,18,19,20,21]

def test115 : PaidTree.Plan ledger 22 :=
  (.endCut face78)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 22 → Fin 72 := ![25,34,1,2,3,4,5,6,40,22,45,11,12,13,14,15,16,17,18,19,20,21]

def test116 : PaidTree.Plan ledger 22 :=
  (.endCut face76)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 22 → Fin 72 := ![25,34,1,2,40,4,5,6,7,22,45,11,12,13,14,15,16,17,18,19,20,21]

def test117 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 22 → Fin 72 := ![25,34,1,2,3,4,5,6,7,22,45,11,12,13,14,15,16,17,18,19,20,21]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {3,0,8,4}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 40) node114 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node115 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node116 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node117 (by decide +kernel)

def selector119 : Fin 22 → Fin 72 := ![25,34,1,2,45,4,5,6,7,22,23,11,12,13,14,15,16,17,18,19,20,21]

def test119 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 22 → Fin 72 := ![25,34,1,2,3,4,5,6,7,22,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node120 : Proves ledger selector120 := by
  refine divide (g := {8,3,10,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 45) node112 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node113 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node118 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node119 (by decide +kernel)

def selector121 : Fin 22 → Fin 72 := ![37,34,22,2,3,4,5,6,7,8,40,11,12,13,14,15,16,17,18,19,20,21]

def test121 : PaidTree.Plan ledger 22 :=
  (.endCut face80)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 22 → Fin 72 := ![37,34,22,2,3,40,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test122 : PaidTree.Plan ledger 22 :=
  (.endCut face81)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 22 → Fin 72 := ![37,34,22,2,3,4,5,6,40,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test123 : PaidTree.Plan ledger 22 :=
  (.endCut face82)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 22 → Fin 72 := ![37,34,22,40,3,4,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test124 : PaidTree.Plan ledger 22 :=
  (.endCut face83)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 22 → Fin 72 := ![37,34,22,2,40,4,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test125 : PaidTree.Plan ledger 22 :=
  (.fork r18 4 9 (.endCut face48) (.endCut face79))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 22 → Fin 72 := ![37,34,22,2,3,4,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {10,5,8,3,4}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 40) node121 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node122 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node123 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node124 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node125 (by decide +kernel)

def selector127 : Fin 22 → Fin 72 := ![25,34,22,45,3,4,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test127 : PaidTree.Plan ledger 22 :=
  (.endCut face88)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 22 → Fin 72 := ![25,34,22,2,3,4,5,6,45,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test128 : PaidTree.Plan ledger 22 :=
  (.endCut face76)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 22 → Fin 72 := ![25,34,22,2,45,4,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test129 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 22 → Fin 72 := ![25,34,22,2,3,4,5,6,7,37,45,11,12,13,14,15,16,17,18,19,20,21]

def test130 : PaidTree.Plan ledger 22 :=
  (.fork r20 0 1 (.endCut face84) (.fork r19 11 0 (.endCut face85) (.endCut face86)))

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 22 → Fin 72 := ![25,34,22,2,3,4,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node131 : Proves ledger selector131 := by
  refine divide (g := {3,8,4,10}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 45) node127 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node128 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node129 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node130 (by decide +kernel)

def selector132 : Fin 22 → Fin 72 := ![25,34,1,2,3,4,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test132 : PaidTree.Plan ledger 22 :=
  (.fork r17 9 2 (.proved selector120 node120) (.fork r16 0 9 (.proved selector126 node126) (.proved selector131 node131)))

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 22 → Fin 72 := ![0,34,1,2,3,25,5,6,7,8,23,32,12,13,14,15,16,17,18,19,20,21]

def test133 : PaidTree.Plan ledger 22 :=
  (.fork r21 9 5 (.endCut face73) (.endCut face57))

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 22 → Fin 72 := ![32,34,1,40,3,25,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test134 : PaidTree.Plan ledger 22 :=
  (.endCut face88)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 22 → Fin 72 := ![32,34,1,2,3,25,5,6,40,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test135 : PaidTree.Plan ledger 22 :=
  (.endCut face76)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 22 → Fin 72 := ![32,34,1,2,3,40,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test136 : PaidTree.Plan ledger 22 :=
  (.endCut face89)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 22 → Fin 72 := ![32,34,1,2,40,25,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

def test137 : PaidTree.Plan ledger 22 :=
  (.endCut face79)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 22 → Fin 72 := ![32,34,1,2,3,25,5,6,7,37,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node138 : Proves ledger selector138 := by
  refine divide (g := {3,8,5,4}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 40) node134 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node135 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node136 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node137 (by decide +kernel)

def selector139 : Fin 22 → Fin 72 := ![32,34,1,2,3,25,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test139 : PaidTree.Plan ledger 22 :=
  (.fork r16 5 9 (.endCut face87) (.proved selector138 node138))

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 22 → Fin 72 := ![0,34,1,32,3,25,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test140 : PaidTree.Plan ledger 22 :=
  (.fork r21 9 5 (.endCut face90) (.endCut face49))

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 22 → Fin 72 := ![0,34,1,2,32,25,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

def test141 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face91) (.fork r17 9 2 (.endCut face92) (.endCut face93)))

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
