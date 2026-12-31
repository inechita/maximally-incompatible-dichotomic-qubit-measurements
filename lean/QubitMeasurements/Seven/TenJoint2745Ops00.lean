import QubitMeasurements.Seven.TenJoint2745Cut00
import QubitMeasurements.Seven.TenJoint2745Cut01
import QubitMeasurements.Seven.TenJoint2745Cut02
import QubitMeasurements.Seven.TenJoint2745Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 81 := ![0,1,2,3,4,15,6,16,8,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.endCut face0) (.fork r2 7 1 (.endCut face0) (.fork r1 4 1 (.fork r0 8 7 (.endCut face138) (.endCut face0)) (.endCut face3))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 81 := ![0,1,2,3,4,16,6,7,8,9,10,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.fork r3 5 1 (.fork r4 13 1 (.endCut face55) (.endCut face55)) (.endCut face5))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 81 := ![16,1,2,3,4,15,6,7,8,9,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.fork r7 6 0 (.endCut face6) (.fork r6 10 0 (.fork r5 13 0 (.endCut face7) (.endCut face8)) (.endCut face8)))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 81 := ![0,1,2,3,4,15,6,7,8,16,10,11,12,13,14]

def test3 : PaidTree.Plan ledger 15 :=
  (.fork r8 13 9 (.fork r3 9 1 (.endCut face60) (.endCut face61)) (.endCut face60))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 15 → Fin 81 := ![0,1,16,3,4,15,6,7,8,9,10,11,12,13,14]

def test4 : PaidTree.Plan ledger 15 :=
  (.fork r11 6 5 (.fork r0 8 2 (.fork r3 2 1 (.endCut face11) (.endCut face113)) (.endCut face11)) (.fork r10 5 4 (.fork r8 13 2 (.fork r7 6 2 (.endCut face13) (.endCut face119)) (.endCut face52)) (.fork r7 6 2 (.fork r3 2 1 (.fork r5 13 6 (.endCut face16) (.endCut face11)) (.fork r0 8 2 (.endCut face113) (.fork r9 8 6 (.endCut face113) (.endCut face11)))) (.fork r5 13 2 (.endCut face16) (.endCut face52)))))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 15 → Fin 81 := ![0,1,2,3,4,15,6,7,8,9,10,11,12,13,14]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {7,5,0,9,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 16) node0 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node2 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node3 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node4 (by decide +kernel)

def selector6 : Fin 15 → Fin 81 := ![0,1,2,3,16,5,6,7,8,9,10,11,12,13,14]

def test6 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 15 → Fin 81 := ![0,1,2,3,15,5,6,7,8,16,10,11,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.fork r13 9 8 (.endCut face121) (.fork r3 9 1 (.endCut face121) (.fork r12 9 5 (.endCut face121) (.endCut face145))))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 81 := ![0,1,2,3,15,5,6,16,8,9,10,11,12,13,14]

def test8 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.endCut face22) (.fork r14 11 7 (.fork r2 7 1 (.endCut face22) (.fork r0 8 7 (.endCut face138) (.endCut face22))) (.endCut face22)))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 15 → Fin 81 := ![17,1,2,3,15,5,6,31,8,9,10,11,12,13,14]

def test9 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 81 := ![17,31,2,3,15,5,6,7,8,9,10,11,12,13,14]

def test10 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 81 := ![17,1,2,3,31,5,6,7,8,9,10,11,12,13,14]

def test11 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 81 := ![17,1,31,3,15,5,6,7,8,9,10,11,12,13,14]

def test12 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 15 → Fin 81 := ![17,1,2,3,15,5,31,7,8,9,10,11,12,13,14]

def test13 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 81 := ![17,1,2,3,15,31,6,7,8,9,10,11,12,13,14]

def test14 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 15 → Fin 81 := ![17,1,2,3,15,5,6,7,8,31,10,11,12,13,14]

def test15 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 15 → Fin 81 := ![17,1,2,3,15,5,6,7,8,9,10,11,12,13,14]

theorem node16 : Proves ledger selector16 := by
  refine divide (g := {7,1,4,2,6,5,9}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node9 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node10 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node11 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node12 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node13 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node14 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node15 (by decide +kernel)

def selector17 : Fin 15 → Fin 81 := ![16,1,2,3,15,5,6,7,8,9,10,11,12,13,14]

def test17 : PaidTree.Plan ledger 15 :=
  (.fork r15 1 0 (.endCut face24) (.proved selector16 node16))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 15 → Fin 81 := ![0,1,16,3,15,5,6,7,8,9,10,11,12,13,14]

def test18 : PaidTree.Plan ledger 15 :=
  (.fork r0 8 2 (.fork r3 2 1 (.endCut face25) (.endCut face97)) (.endCut face25))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 81 := ![0,1,2,3,15,5,6,7,8,9,10,11,12,13,14]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {4,9,7,0,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 16) node6 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node8 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node17 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node18 (by decide +kernel)

def selector20 : Fin 15 → Fin 81 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test20 : PaidTree.Plan ledger 15 :=
  (.fork r16 5 4 (.proved selector5 node5) (.proved selector19 node19))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 81 := ![0,1,2,38,39,5,41,7,8,9,10,11,12,13,14]

def test21 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 81 := ![0,1,2,38,39,5,15,41,8,9,10,11,12,13,14]

def test22 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 15 → Fin 81 := ![0,1,41,38,39,5,15,7,8,9,10,11,12,13,14]

def test23 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 15 → Fin 81 := ![0,1,2,38,39,5,15,7,8,41,10,11,12,13,14]

def test24 : PaidTree.Plan ledger 15 :=
  (.fork r17 9 1 (.endCut face31) (.endCut face32))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 15 → Fin 81 := ![0,1,2,38,39,5,15,7,8,9,10,11,12,13,14]

theorem node25 : Proves ledger selector25 := by
  refine divide (g := {6,7,2,9}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 41) node21 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node22 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node23 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node24 (by decide +kernel)

def selector26 : Fin 15 → Fin 81 := ![0,1,2,38,35,5,15,7,8,9,10,11,12,13,14]

def test26 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 4 (.endCut face28) (.proved selector25 node25))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 81 := ![45,1,2,38,4,35,15,39,8,9,10,11,12,13,14]

def test27 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 15 → Fin 81 := ![24,1,45,38,4,35,15,39,8,9,10,11,12,13,14]

def test28 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 15 → Fin 81 := ![0,1,45,38,4,35,15,39,8,24,10,11,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 81 := ![0,1,45,38,4,44,15,24,8,9,10,11,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 81 := ![44,1,45,38,4,35,15,24,8,9,10,11,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 81 := ![0,44,45,38,4,35,15,24,8,9,10,11,12,13,14]

def test32 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 15 → Fin 81 := ![0,1,45,38,4,35,15,24,8,9,10,11,12,13,14]

theorem node33 : Proves ledger selector33 := by
  refine divide (g := {5,0,1}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 44) node30 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node31 (by decide +kernel)
  · exact take_child (i := 1) (t := 44) node32 (by decide +kernel)

def selector34 : Fin 15 → Fin 81 := ![0,1,45,38,4,35,15,39,24,9,10,11,12,13,14]

def test34 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 15 → Fin 81 := ![0,1,45,38,4,35,15,39,8,9,10,11,12,13,14]

theorem node35 : Proves ledger selector35 := by
  refine divide (g := {0,9,7,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 24) node28 (by decide +kernel)
  · exact take_child (i := 9) (t := 24) node29 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node33 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node34 (by decide +kernel)

def selector36 : Fin 15 → Fin 81 := ![24,1,2,38,4,35,45,39,8,9,10,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,45,39,8,24,10,11,12,13,14]

def test37 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,45,24,8,9,10,11,12,13,14]

def test38 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,45,39,24,9,10,11,12,13,14]

def test39 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,45,39,8,9,10,11,12,13,14]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {0,9,7,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 24) node36 (by decide +kernel)
  · exact take_child (i := 9) (t := 24) node37 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node38 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node39 (by decide +kernel)

def selector41 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,15,39,8,45,10,11,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 81 := ![0,45,2,38,4,35,15,39,8,9,10,11,12,13,14]

def test42 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,15,39,45,9,10,11,12,13,14]

def test43 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,15,39,8,9,10,11,12,13,14]

theorem node44 : Proves ledger selector44 := by
  refine divide (g := {0,2,6,9,1,8}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node27 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node35 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node40 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node41 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node42 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node43 (by decide +kernel)

def selector45 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,16,7,8,9,10,11,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 15 → Fin 81 := ![16,1,2,38,4,39,15,7,8,9,10,11,12,13,14]

def test46 : PaidTree.Plan ledger 15 :=
  (.endCut face43)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 15 → Fin 81 := ![0,1,16,38,4,39,15,7,8,9,10,11,12,13,14]

def test47 : PaidTree.Plan ledger 15 :=
  (.endCut face44)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,7,8,16,10,11,12,13,14]

def test48 : PaidTree.Plan ledger 15 :=
  (.fork r20 9 6 (.fork r19 6 3 (.endCut face45) (.endCut face46)) (.endCut face45))

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 15 → Fin 81 := ![45,1,2,38,4,39,15,24,8,9,10,11,12,13,14]

def test49 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 15 → Fin 81 := ![0,1,45,38,4,39,15,24,8,9,10,11,12,13,14]

def test50 : PaidTree.Plan ledger 15 :=
  (.endCut face44)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,45,24,8,9,10,11,12,13,14]

def test51 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,24,8,45,10,11,12,13,14]

def test52 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 15 → Fin 81 := ![0,45,2,38,4,39,15,24,8,9,10,11,12,13,14]

def test53 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,24,45,9,10,11,12,13,14]

def test54 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,24,8,9,10,11,12,13,14]

theorem node55 : Proves ledger selector55 := by
  refine divide (g := {0,2,6,9,1,8}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node49 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node50 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node51 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node52 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node53 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node54 (by decide +kernel)

def selector56 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,16,8,9,10,11,12,13,14]

def test56 : PaidTree.Plan ledger 15 :=
  (.fork r0 8 7 (.endCut face38) (.proved selector55 node55))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 15 → Fin 81 := ![0,1,2,38,4,39,15,7,8,9,10,11,12,13,14]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {6,0,2,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node45 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node46 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node47 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node48 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node56 (by decide +kernel)

def selector58 : Fin 15 → Fin 81 := ![0,1,2,38,4,35,15,7,8,9,10,11,12,13,14]

def test58 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 5 (.proved selector44 node44) (.proved selector57 node57))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 15 → Fin 81 := ![0,1,35,38,36,5,15,7,8,9,10,11,12,13,14]

def test59 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 2 (.endCut face28) (.endCut face30))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 15 → Fin 81 := ![45,1,35,38,4,36,15,39,8,9,10,11,12,13,14]

def test60 : PaidTree.Plan ledger 15 :=
  (.endCut face36)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 15 → Fin 81 := ![0,1,45,38,4,36,15,39,8,9,10,11,12,13,14]

def test61 : PaidTree.Plan ledger 15 :=
  (.endCut face44)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 15 → Fin 81 := ![0,1,35,38,4,36,15,39,8,45,10,11,12,13,14]

def test62 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 15 → Fin 81 := ![0,45,35,38,4,36,15,39,8,9,10,11,12,13,14]

def test63 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 15 → Fin 81 := ![0,1,35,38,4,36,15,39,45,9,10,11,12,13,14]

def test64 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 15 → Fin 81 := ![0,1,35,38,4,36,15,39,8,9,10,11,12,13,14]

theorem node65 : Proves ledger selector65 := by
  refine divide (g := {0,2,9,1,8}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node60 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node61 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node62 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node63 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node64 (by decide +kernel)

def selector66 : Fin 15 → Fin 81 := ![0,1,35,38,4,36,15,7,8,9,10,11,12,13,14]

def test66 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 2 (.proved selector65 node65) (.endCut face44))

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 15 → Fin 81 := ![36,1,35,38,4,33,15,7,8,9,10,11,12,13,14]

def test67 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 2 (.endCut face36) (.endCut face44))

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 15 → Fin 81 := ![36,1,35,38,33,5,15,7,8,9,10,11,12,13,14]

def test68 : PaidTree.Plan ledger 15 :=
  (.fork r18 7 2 (.endCut face47) (.endCut face30))

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 15 → Fin 81 := ![36,1,35,38,4,5,15,33,8,9,10,11,12,13,14]

def test69 : PaidTree.Plan ledger 15 :=
  (.endCut face48)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 15 → Fin 81 := ![36,1,35,38,4,5,15,7,8,9,10,11,12,13,14]

theorem node70 : Proves ledger selector70 := by
  refine divide (g := {5,4,7}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 33) node67 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node68 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node69 (by decide +kernel)

def selector71 : Fin 15 → Fin 81 := ![0,1,35,38,4,5,15,7,8,9,10,11,12,13,14]

theorem node71 : Proves ledger selector71 := by
  refine divide (g := {4,5,0}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 36) node59 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node66 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node70 (by decide +kernel)

def selector72 : Fin 15 → Fin 81 := ![0,1,2,38,4,5,15,7,8,9,10,11,12,13,14]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {4,5,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 35) node26 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node58 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node71 (by decide +kernel)

def selector73 : Fin 15 → Fin 81 := ![40,1,2,15,4,34,6,7,49,9,10,11,12,13,14]

def test73 : PaidTree.Plan ledger 15 :=
  (.endCut face49)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 15 → Fin 81 := ![0,1,40,15,4,34,6,7,49,9,10,11,12,13,14]

def test74 : PaidTree.Plan ledger 15 :=
  (.fork r24 8 6 (.fork r23 13 2 (.fork r22 12 2 (.fork r21 2 1 (.endCut face50) (.endCut face58)) (.endCut face52)) (.endCut face52)) (.endCut face53))

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 15 → Fin 81 := ![0,1,2,15,4,34,6,40,49,9,10,11,12,13,14]

def test75 : PaidTree.Plan ledger 15 :=
  (.fork r21 7 1 (.endCut face0) (.fork r25 13 1 (.endCut face54) (.endCut face59)))

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 15 → Fin 81 := ![16,1,2,40,4,34,6,7,49,9,10,11,12,13,14]

def test76 : PaidTree.Plan ledger 15 :=
  (.endCut face49)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 15 → Fin 81 := ![0,1,2,40,4,16,6,7,49,9,10,11,12,13,14]

def test77 : PaidTree.Plan ledger 15 :=
  (.fork r3 5 1 (.fork r21 3 1 (.endCut face55) (.fork r23 13 3 (.endCut face56) (.endCut face55))) (.endCut face5))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 15 → Fin 81 := ![0,1,16,40,4,34,6,7,49,9,10,11,12,13,14]

def test78 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 1 (.fork r21 3 1 (.fork r27 6 5 (.fork r26 12 3 (.endCut face50) (.endCut face11)) (.endCut face57)) (.endCut face58)) (.endCut face58))

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 15 → Fin 81 := ![0,1,2,40,4,34,6,16,49,9,10,11,12,13,14]

def test79 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.fork r21 3 1 (.endCut face0) (.fork r25 13 1 (.endCut face54) (.endCut face59))) (.endCut face59))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 15 → Fin 81 := ![0,1,2,40,4,34,6,7,49,9,10,11,12,13,14]

theorem node80 : Proves ledger selector80 := by
  refine divide (g := {0,5,2,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node76 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node77 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node78 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node79 (by decide +kernel)

def selector81 : Fin 15 → Fin 81 := ![0,1,2,15,4,34,6,7,49,9,10,11,12,13,14]

theorem node81 : Proves ledger selector81 := by
  refine divide (g := {0,2,7,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 40) node73 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node74 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node75 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node80 (by decide +kernel)

def selector82 : Fin 15 → Fin 81 := ![0,1,2,32,4,49,6,7,8,9,10,11,12,13,14]

def test82 : PaidTree.Plan ledger 15 :=
  (.endCut face55)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 15 → Fin 81 := ![32,1,2,15,4,49,6,7,8,9,10,11,12,13,14]

def test83 : PaidTree.Plan ledger 15 :=
  (.endCut face8)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,7,8,32,10,11,12,13,14]

def test84 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 15 → Fin 81 := ![0,1,32,15,4,49,6,7,8,9,10,11,12,13,14]

def test85 : PaidTree.Plan ledger 15 :=
  (.endCut face52)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,32,8,9,10,11,12,13,14]

def test86 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 15 → Fin 81 := ![16,1,2,15,4,49,6,7,32,9,10,11,12,13,14]

def test87 : PaidTree.Plan ledger 15 :=
  (.endCut face49)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,7,32,16,10,11,12,13,14]

def test88 : PaidTree.Plan ledger 15 :=
  (.fork r3 9 1 (.endCut face60) (.endCut face61))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 15 → Fin 81 := ![0,1,2,16,4,49,6,7,32,9,10,11,12,13,14]

def test89 : PaidTree.Plan ledger 15 :=
  (.fork r3 3 1 (.endCut face55) (.endCut face5))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,16,32,9,10,11,12,13,14]

def test90 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.endCut face0) (.endCut face59))

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 15 → Fin 81 := ![0,1,16,15,4,49,6,7,32,9,10,11,12,13,14]

def test91 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 1 (.fork r11 6 3 (.endCut face11) (.endCut face57)) (.endCut face58))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,7,32,9,10,11,12,13,14]

theorem node92 : Proves ledger selector92 := by
  refine divide (g := {0,9,3,7,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node87 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node88 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node89 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node90 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node91 (by decide +kernel)

def selector93 : Fin 15 → Fin 81 := ![16,32,2,15,4,49,6,7,8,9,10,11,12,13,14]

def test93 : PaidTree.Plan ledger 15 :=
  (.endCut face62)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 15 → Fin 81 := ![0,32,2,16,4,49,6,7,8,9,10,11,12,13,14]

def test94 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 15 → Fin 81 := ![0,32,2,15,4,49,6,7,8,16,10,11,12,13,14]

def test95 : PaidTree.Plan ledger 15 :=
  (.endCut face61)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 15 → Fin 81 := ![0,32,16,15,4,49,6,7,8,9,10,11,12,13,14]

def test96 : PaidTree.Plan ledger 15 :=
  (.fork r14 11 2 (.endCut face63) (.endCut face52))

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 15 → Fin 81 := ![0,32,2,15,4,49,6,16,8,9,10,11,12,13,14]

def test97 : PaidTree.Plan ledger 15 :=
  (.endCut face3)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 15 → Fin 81 := ![0,32,2,15,4,49,6,7,8,9,10,11,12,13,14]

theorem node98 : Proves ledger selector98 := by
  refine divide (g := {0,3,9,2,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node93 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node94 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node95 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node96 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node97 (by decide +kernel)

def selector99 : Fin 15 → Fin 81 := ![0,1,2,15,4,49,6,7,8,9,10,11,12,13,14]

theorem node99 : Proves ledger selector99 := by
  refine divide (g := {3,0,9,2,7,8,1}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 32) node82 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node83 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node84 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node85 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node86 (by decide +kernel)
  · exact take_child (i := 8) (t := 32) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node98 (by decide +kernel)

def selector100 : Fin 15 → Fin 81 := ![0,1,2,15,4,34,6,7,8,9,10,11,12,13,14]

def test100 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 5 (.proved selector81 node81) (.proved selector99 node99))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 15 → Fin 81 := ![17,1,2,15,34,5,18,7,50,9,10,11,12,13,14]

def test101 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,18,17,50,9,10,11,12,13,14]

def test102 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 15 → Fin 81 := ![0,1,17,15,34,5,18,7,50,9,10,11,12,13,14]

def test103 : PaidTree.Plan ledger 15 :=
  (.endCut face25)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,18,41,50,17,10,11,12,13,14]

def test104 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 15 → Fin 81 := ![0,1,2,15,41,5,18,7,50,17,10,11,12,13,14]

def test105 : PaidTree.Plan ledger 15 :=
  (.endCut face66)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 15 → Fin 81 := ![0,1,41,15,34,5,18,7,50,17,10,11,12,13,14]

def test106 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,18,7,50,17,10,11,12,13,14]

theorem node107 : Proves ledger selector107 := by
  refine divide (g := {7,4,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 41) node104 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node105 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node106 (by decide +kernel)

def selector108 : Fin 15 → Fin 81 := ![0,1,2,17,34,5,18,41,50,9,10,11,12,13,14]

def test108 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 15 → Fin 81 := ![0,1,2,17,41,5,18,7,50,19,10,11,12,13,14]

def test109 : PaidTree.Plan ledger 15 :=
  (.endCut face66)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 15 → Fin 81 := ![19,1,2,17,41,5,18,7,50,9,10,11,12,13,14]

def test110 : PaidTree.Plan ledger 15 :=
  (.endCut face74)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 15 → Fin 81 := ![0,1,2,17,41,5,18,19,50,9,10,11,12,13,14]

def test111 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 15 → Fin 81 := ![0,1,2,17,41,5,19,7,50,9,10,11,12,13,14]

def test112 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 15 → Fin 81 := ![0,1,19,17,41,5,18,7,50,9,10,11,12,13,14]

def test113 : PaidTree.Plan ledger 15 :=
  (.endCut face69)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 15 → Fin 81 := ![0,1,2,17,41,5,18,7,50,9,10,11,12,13,14]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {9,0,7,6,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node109 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node110 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node111 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node112 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node113 (by decide +kernel)

def selector115 : Fin 15 → Fin 81 := ![0,1,41,17,34,5,18,7,50,9,10,11,12,13,14]

def test115 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 15 → Fin 81 := ![0,1,2,17,34,5,18,7,50,9,10,11,12,13,14]

theorem node116 : Proves ledger selector116 := by
  refine divide (g := {7,4,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 41) node108 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node114 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node115 (by decide +kernel)

def selector117 : Fin 15 → Fin 81 := ![0,17,2,15,34,5,18,7,50,9,10,11,12,13,14]

def test117 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,18,7,50,9,10,11,12,13,14]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {0,7,2,9,3,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 17) node101 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node102 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node103 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node107 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node116 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node117 (by decide +kernel)

def selector119 : Fin 15 → Fin 81 := ![0,1,2,18,34,5,48,41,50,9,10,11,12,13,14]

def test119 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 15 → Fin 81 := ![0,1,2,18,41,5,48,54,50,9,10,11,12,13,14]

def test120 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 15 → Fin 81 := ![0,1,2,18,41,5,48,19,50,54,10,11,12,13,14]

def test121 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 15 → Fin 81 := ![0,1,2,18,41,5,19,7,50,54,10,11,12,13,14]

def test122 : PaidTree.Plan ledger 15 :=
  (.endCut face66)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 15 → Fin 81 := ![19,1,2,18,41,5,48,7,50,54,10,11,12,13,14]

def test123 : PaidTree.Plan ledger 15 :=
  (.endCut face74)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 15 → Fin 81 := ![0,1,19,18,41,5,48,7,50,54,10,11,12,13,14]

def test124 : PaidTree.Plan ledger 15 :=
  (.endCut face69)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 15 → Fin 81 := ![0,1,2,18,41,5,48,7,50,54,10,11,12,13,14]

theorem node125 : Proves ledger selector125 := by
  refine divide (g := {7,6,0,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node121 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node122 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node123 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node124 (by decide +kernel)

def selector126 : Fin 15 → Fin 81 := ![54,1,2,18,41,5,48,7,50,9,10,11,12,13,14]

def test126 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 15 → Fin 81 := ![0,1,54,18,41,5,48,7,50,9,10,11,12,13,14]

def test127 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 15 → Fin 81 := ![0,1,2,54,41,5,48,19,50,9,10,11,12,13,14]

def test128 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 15 → Fin 81 := ![19,1,2,54,41,5,48,7,50,9,10,11,12,13,14]

def test129 : PaidTree.Plan ledger 15 :=
  (.endCut face74)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 15 → Fin 81 := ![0,1,2,54,41,5,19,7,50,9,10,11,12,13,14]

def test130 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 15 → Fin 81 := ![0,1,19,54,41,5,48,7,50,9,10,11,12,13,14]

def test131 : PaidTree.Plan ledger 15 :=
  (.endCut face69)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
