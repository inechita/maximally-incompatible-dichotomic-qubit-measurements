import QubitMeasurements.Seven.TenJoint3022Cut00
import QubitMeasurements.Seven.TenJoint3022Cut01
import QubitMeasurements.Seven.TenJoint3022Cut02
import QubitMeasurements.Seven.TenJoint3022Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 18 → Fin 73 := ![0,1,2,3,4,19,6,7,8,9,10,11,12,13,14,15,16,17]

def test0 : PaidTree.Plan ledger 18 :=
  (.fork r0 1 0 (.endCut face0) (.endCut face1))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 18 → Fin 73 := ![21,1,2,3,4,5,6,7,8,9,10,25,22,13,14,15,16,17]

def test1 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 18 → Fin 73 := ![21,1,2,3,4,5,6,25,8,9,10,11,22,13,14,15,16,17]

def test2 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 18 → Fin 73 := ![21,1,2,3,4,25,6,7,8,9,10,11,22,13,14,15,16,17]

def test3 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 18 → Fin 73 := ![21,1,2,3,4,5,6,7,8,25,10,11,22,13,14,15,16,17]

def test4 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 18 → Fin 73 := ![21,1,2,3,4,5,6,7,8,9,10,11,22,13,14,15,16,17]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {11,7,5,9}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node1 (by decide +kernel)
  · exact take_child (i := 7) (t := 25) node2 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node3 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node4 (by decide +kernel)

def selector6 : Fin 18 → Fin 73 := ![0,1,2,3,4,5,6,7,8,9,10,11,19,13,14,15,16,17]

def test6 : PaidTree.Plan ledger 18 :=
  (.fork r0 1 0 (.fork r1 12 9 (.endCut face118) (.endCut face117)) (.fork r1 12 9 (.fork r4 12 3 (.fork r2 2 0 (.endCut face120) (.proved selector5 node5)) (.fork r3 1 0 (.endCut face120) (.endCut face120))) (.endCut face10)))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 18 → Fin 73 := ![19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test7 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 18 → Fin 73 := ![26,23,2,3,4,5,6,20,8,9,10,11,12,13,14,15,16,17]

def test8 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 18 → Fin 73 := ![0,23,2,26,4,5,6,20,8,9,10,11,12,13,14,15,16,17]

def test9 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 18 → Fin 73 := ![0,23,2,3,4,5,6,20,8,26,10,11,12,13,14,15,16,17]

def test10 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 18 → Fin 73 := ![0,23,2,3,4,5,6,20,8,9,10,11,26,13,14,15,16,17]

def test11 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 18 → Fin 73 := ![0,23,2,3,4,5,6,20,8,9,26,11,12,13,14,15,16,17]

def test12 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 18 → Fin 73 := ![0,23,2,3,4,5,6,20,8,9,10,11,12,13,14,15,16,17]

theorem node13 : Proves ledger selector13 := by
  refine divide (g := {0,3,9,12,10}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node8 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node9 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node10 (by decide +kernel)
  · exact take_child (i := 12) (t := 26) node11 (by decide +kernel)
  · exact take_child (i := 10) (t := 26) node12 (by decide +kernel)

def selector14 : Fin 18 → Fin 73 := ![0,1,2,3,4,5,6,19,8,9,10,11,12,13,14,15,16,17]

def test14 : PaidTree.Plan ledger 18 :=
  (.fork r0 1 0 (.fork r6 9 7 (.endCut face117) (.fork r5 1 0 (.proved selector13 node13) (.endCut face62))) (.endCut face17))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 18 → Fin 73 := ![0,1,2,3,4,5,6,7,8,9,10,19,12,13,14,15,16,17]

def test15 : PaidTree.Plan ledger 18 :=
  (.fork r0 1 0 (.fork r1 11 9 (.endCut face95) (.endCut face117)) (.fork r1 11 9 (.fork r3 1 0 (.fork r4 11 3 (.endCut face91) (.endCut face93)) (.endCut face92)) (.endCut face10)))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 18 → Fin 73 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node16 : Proves ledger selector16 := by
  refine divide (g := {5,12,0,7,11}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node0 (by decide +kernel)
  · exact take_child (i := 12) (t := 19) node6 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node14 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node15 (by decide +kernel)

def selector17 : Fin 18 → Fin 73 := ![31,1,32,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test17 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,9,10,11,32,13,14,15,16,17]

def test18 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,32,10,11,12,13,14,15,16,17]

def test19 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 18 → Fin 73 := ![31,1,18,3,4,32,6,7,8,9,10,11,12,13,14,15,16,17]

def test20 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 18 → Fin 73 := ![31,1,18,3,4,30,6,7,8,9,10,32,12,13,14,15,16,17]

def test21 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 18 → Fin 73 := ![31,1,30,3,4,5,6,7,8,9,10,32,12,13,14,15,16,17]

def test22 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,9,10,32,30,13,14,15,16,17]

def test23 : PaidTree.Plan ledger 18 :=
  (.fork r7 12 3 (.endCut face24) (.endCut face29))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,30,8,9,10,32,12,13,14,15,16,17]

def test24 : PaidTree.Plan ledger 18 :=
  (.fork r9 11 0 (.fork r8 7 0 (.endCut face30) (.endCut face31)) (.fork r7 7 3 (.endCut face17) (.endCut face75)))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,30,10,32,12,13,14,15,16,17]

def test25 : PaidTree.Plan ledger 18 :=
  (.fork r7 9 3 (.endCut face25) (.fork r13 11 3 (.endCut face33) (.fork r12 2 1 (.fork r11 2 0 (.endCut face42) (.fork r10 9 7 (.endCut face44) (.endCut face44))) (.endCut face82))))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,9,10,32,12,13,14,15,16,17]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {5,2,12,7,9}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node21 (by decide +kernel)
  · exact take_child (i := 2) (t := 30) node22 (by decide +kernel)
  · exact take_child (i := 12) (t := 30) node23 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node24 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node25 (by decide +kernel)

def selector27 : Fin 18 → Fin 73 := ![31,1,18,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node27 : Proves ledger selector27 := by
  refine divide (g := {2,12,9,5,11}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 32) node17 (by decide +kernel)
  · exact take_child (i := 12) (t := 32) node18 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node19 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node20 (by decide +kernel)
  · exact take_child (i := 11) (t := 32) node26 (by decide +kernel)

def selector28 : Fin 18 → Fin 73 := ![27,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test28 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 18 → Fin 73 := ![18,1,2,3,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

def test29 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 18 → Fin 73 := ![18,1,2,3,4,5,6,27,8,9,10,11,12,13,14,15,16,17]

def test30 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 18 → Fin 73 := ![18,1,2,3,4,5,6,7,8,9,10,11,27,13,14,15,16,17]

def test31 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 18 → Fin 73 := ![18,1,2,3,4,5,6,7,8,9,10,27,12,13,14,15,16,17]

def test32 : PaidTree.Plan ledger 18 :=
  (.fork r14 11 3 (.endCut face98) (.endCut face93))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 18 → Fin 73 := ![18,1,2,3,4,5,6,7,8,27,10,11,12,13,14,15,16,17]

def test33 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 18 → Fin 73 := ![18,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {0,5,7,12,11,9}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 27) node28 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node29 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node30 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node31 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node32 (by decide +kernel)
  · exact take_child (i := 9) (t := 27) node33 (by decide +kernel)

def selector35 : Fin 18 → Fin 73 := ![31,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test35 : PaidTree.Plan ledger 18 :=
  (.fork r15 2 0 (.proved selector27 node27) (.proved selector34 node34))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 18 → Fin 73 := ![43,46,1,27,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test36 : PaidTree.Plan ledger 18 :=
  (.endCut face42)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 18 → Fin 73 := ![43,46,1,18,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

def test37 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 18 → Fin 73 := ![43,46,1,18,4,5,6,7,8,9,10,11,27,13,14,15,16,17]

def test38 : PaidTree.Plan ledger 18 :=
  (.fork r16 11 1 (.endCut face44) (.endCut face24))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 18 → Fin 73 := ![43,46,1,18,4,5,6,27,8,9,10,11,12,13,14,15,16,17]

def test39 : PaidTree.Plan ledger 18 :=
  (.endCut face43)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 18 → Fin 73 := ![43,46,1,18,4,5,6,7,8,27,10,11,12,13,14,15,16,17]

def test40 : PaidTree.Plan ledger 18 :=
  (.endCut face41)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 18 → Fin 73 := ![43,46,1,18,4,5,6,7,8,9,10,27,12,13,14,15,16,17]

def test41 : PaidTree.Plan ledger 18 :=
  (.endCut face44)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 18 → Fin 73 := ![43,46,1,18,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node42 : Proves ledger selector42 := by
  refine divide (g := {3,5,12,7,9,11}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 27) node36 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node37 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node38 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node39 (by decide +kernel)
  · exact take_child (i := 9) (t := 27) node40 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node41 (by decide +kernel)

def selector43 : Fin 18 → Fin 73 := ![31,42,1,18,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test43 : PaidTree.Plan ledger 18 :=
  (.fork r18 9 1 (.endCut face41) (.fork r17 3 0 (.endCut face42) (.proved selector42 node42)))

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 18 → Fin 73 := ![31,0,39,18,4,5,6,42,8,9,10,11,12,13,14,15,16,17]

def test44 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 18 → Fin 73 := ![31,39,1,18,4,5,6,42,8,9,10,11,12,13,14,15,16,17]

def test45 : PaidTree.Plan ledger 18 :=
  (.fork r18 9 7 (.endCut face41) (.endCut face43))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 18 → Fin 73 := ![31,0,38,18,4,39,6,42,8,9,10,11,12,13,14,15,16,17]

def test46 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 18 → Fin 73 := ![31,38,1,18,4,39,6,42,8,9,10,11,12,13,14,15,16,17]

def test47 : PaidTree.Plan ledger 18 :=
  (.endCut face46)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 18 → Fin 73 := ![31,0,45,18,4,39,6,42,8,38,10,11,12,13,14,15,16,17]

def test48 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 18 → Fin 73 := ![31,45,1,18,4,39,6,42,8,38,10,11,12,13,14,15,16,17]

def test49 : PaidTree.Plan ledger 18 :=
  (.endCut face46)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,45,8,38,10,11,12,13,14,15,16,17]

def test50 : PaidTree.Plan ledger 18 :=
  (.endCut face47)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,42,8,38,10,11,12,13,14,15,16,17]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {2,1,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node48 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node49 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node50 (by decide +kernel)

def selector52 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,42,8,9,10,11,12,13,14,15,16,17]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {2,1,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node46 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node47 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node51 (by decide +kernel)

def selector53 : Fin 18 → Fin 73 := ![31,0,1,18,4,5,6,42,8,9,10,11,12,13,14,15,16,17]

theorem node53 : Proves ledger selector53 := by
  refine divide (g := {2,1,5}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node44 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node45 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node52 (by decide +kernel)

def selector54 : Fin 18 → Fin 73 := ![31,0,39,18,4,5,6,7,8,9,10,11,42,13,14,15,16,17]

def test54 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 18 → Fin 73 := ![31,39,1,18,4,5,6,7,8,9,10,11,42,13,14,15,16,17]

def test55 : PaidTree.Plan ledger 18 :=
  (.fork r19 12 9 (.fork r16 11 12 (.endCut face29) (.endCut face24)) (.endCut face41))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 18 → Fin 73 := ![31,0,38,18,4,39,6,7,8,9,10,11,42,13,14,15,16,17]

def test56 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 18 → Fin 73 := ![31,38,1,18,4,39,6,7,8,9,10,11,42,13,14,15,16,17]

def test57 : PaidTree.Plan ledger 18 :=
  (.fork r19 12 9 (.fork r16 11 12 (.endCut face29) (.endCut face24)) (.fork r16 11 9 (.endCut face48) (.fork r20 12 1 (.endCut face49) (.endCut face41))))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 18 → Fin 73 := ![31,0,45,18,4,39,6,7,8,38,10,11,42,13,14,15,16,17]

def test58 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 18 → Fin 73 := ![31,45,1,18,4,39,6,7,8,38,10,11,42,13,14,15,16,17]

def test59 : PaidTree.Plan ledger 18 :=
  (.fork r20 12 9 (.endCut face49) (.endCut face41))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 18 → Fin 73 := ![31,0,40,18,4,39,6,7,8,38,10,11,45,13,14,15,16,17]

def test60 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 18 → Fin 73 := ![31,40,1,18,4,39,6,7,8,38,10,11,45,13,14,15,16,17]

def test61 : PaidTree.Plan ledger 18 :=
  (.endCut face49)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,40,8,38,10,11,45,13,14,15,16,17]

def test62 : PaidTree.Plan ledger 18 :=
  (.endCut face50)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,7,8,38,10,11,45,13,14,15,16,17]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {2,1,7}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node60 (by decide +kernel)
  · exact take_child (i := 1) (t := 40) node61 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node62 (by decide +kernel)

def selector64 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,7,8,38,10,11,42,13,14,15,16,17]

theorem node64 : Proves ledger selector64 := by
  refine divide (g := {2,1,12}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node58 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node59 (by decide +kernel)
  · exact take_child (i := 12) (t := 45) node63 (by decide +kernel)

def selector65 : Fin 18 → Fin 73 := ![31,0,1,18,4,39,6,7,8,9,10,11,42,13,14,15,16,17]

theorem node65 : Proves ledger selector65 := by
  refine divide (g := {2,1,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node56 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node57 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node64 (by decide +kernel)

def selector66 : Fin 18 → Fin 73 := ![31,0,1,18,4,5,6,7,8,9,10,11,42,13,14,15,16,17]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {2,1,5}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node54 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node55 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node65 (by decide +kernel)

def selector67 : Fin 18 → Fin 73 := ![31,0,42,18,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test67 : PaidTree.Plan ledger 18 :=
  (.endCut face45)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 18 → Fin 73 := ![31,0,1,18,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node68 : Proves ledger selector68 := by
  refine divide (g := {1,7,12,2}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 42) node43 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node53 (by decide +kernel)
  · exact take_child (i := 12) (t := 42) node66 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node67 (by decide +kernel)

def selector69 : Fin 18 → Fin 73 := ![18,0,39,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test69 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 18 → Fin 73 := ![18,39,1,2,4,5,6,27,8,9,10,11,12,13,14,15,16,17]

def test70 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 18 → Fin 73 := ![18,39,1,2,4,5,6,7,8,9,10,11,27,13,14,15,16,17]

def test71 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 18 → Fin 73 := ![18,44,1,2,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

def test72 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 18 → Fin 73 := ![18,39,1,2,4,27,6,44,8,9,10,11,12,13,14,15,16,17]

def test73 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 18 → Fin 73 := ![18,39,1,2,4,27,6,7,8,9,10,11,44,13,14,15,16,17]

def test74 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 18 → Fin 73 := ![18,39,1,2,4,27,6,7,8,44,10,11,12,13,14,15,16,17]

def test75 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 18 → Fin 73 := ![18,39,44,2,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

def test76 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 18 → Fin 73 := ![18,39,1,2,4,27,6,7,8,9,10,44,12,13,14,15,16,17]

def test77 : PaidTree.Plan ledger 18 :=
  (.endCut face93)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 18 → Fin 73 := ![18,39,1,2,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node78 : Proves ledger selector78 := by
  refine divide (g := {1,7,12,9,2,11}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 44) node72 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node73 (by decide +kernel)
  · exact take_child (i := 12) (t := 44) node74 (by decide +kernel)
  · exact take_child (i := 9) (t := 44) node75 (by decide +kernel)
  · exact take_child (i := 2) (t := 44) node76 (by decide +kernel)
  · exact take_child (i := 11) (t := 44) node77 (by decide +kernel)

def selector79 : Fin 18 → Fin 73 := ![27,44,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test79 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 18 → Fin 73 := ![27,39,1,2,4,5,6,44,8,9,10,11,12,13,14,15,16,17]

def test80 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 18 → Fin 73 := ![27,39,1,2,4,5,6,7,8,9,10,11,44,13,14,15,16,17]

def test81 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 18 → Fin 73 := ![27,39,1,2,4,5,6,7,8,44,10,11,12,13,14,15,16,17]

def test82 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 18 → Fin 73 := ![27,39,44,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test83 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 18 → Fin 73 := ![27,39,1,2,4,5,6,7,8,9,10,44,12,13,14,15,16,17]

def test84 : PaidTree.Plan ledger 18 :=
  (.endCut face93)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 18 → Fin 73 := ![27,39,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {1,7,12,9,2,11}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 44) node79 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node80 (by decide +kernel)
  · exact take_child (i := 12) (t := 44) node81 (by decide +kernel)
  · exact take_child (i := 9) (t := 44) node82 (by decide +kernel)
  · exact take_child (i := 2) (t := 44) node83 (by decide +kernel)
  · exact take_child (i := 11) (t := 44) node84 (by decide +kernel)

def selector86 : Fin 18 → Fin 73 := ![18,39,1,2,4,5,6,7,8,9,10,27,12,13,14,15,16,17]

def test86 : PaidTree.Plan ledger 18 :=
  (.endCut face93)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 18 → Fin 73 := ![18,39,1,2,4,5,6,7,8,27,10,11,12,13,14,15,16,17]

def test87 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 18 → Fin 73 := ![18,39,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node88 : Proves ledger selector88 := by
  refine divide (g := {7,12,5,0,11,9}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 27) node70 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node78 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node85 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node86 (by decide +kernel)
  · exact take_child (i := 9) (t := 27) node87 (by decide +kernel)

def selector89 : Fin 18 → Fin 73 := ![18,0,40,2,4,39,6,7,8,9,10,11,12,13,14,15,16,17]

def test89 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 18 → Fin 73 := ![18,40,1,2,4,27,6,7,8,9,10,11,12,13,14,15,16,17]

def test90 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 18 → Fin 73 := ![18,40,1,2,4,39,6,27,8,9,10,11,12,13,14,15,16,17]

def test91 : PaidTree.Plan ledger 18 :=
  (.endCut face53)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 18 → Fin 73 := ![18,40,1,2,4,39,6,7,8,9,10,11,27,13,14,15,16,17]

def test92 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 18 → Fin 73 := ![18,40,1,2,4,39,6,7,8,27,10,11,12,13,14,15,16,17]

def test93 : PaidTree.Plan ledger 18 :=
  (.endCut face10)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 18 → Fin 73 := ![18,40,1,2,4,39,6,7,8,9,10,27,12,13,14,15,16,17]

def test94 : PaidTree.Plan ledger 18 :=
  (.endCut face93)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 18 → Fin 73 := ![18,40,1,2,4,39,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node95 : Proves ledger selector95 := by
  refine divide (g := {5,7,12,9,11}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 27) node90 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node91 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node92 (by decide +kernel)
  · exact take_child (i := 9) (t := 27) node93 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node94 (by decide +kernel)

def selector96 : Fin 18 → Fin 73 := ![18,0,41,2,4,39,6,40,8,9,10,11,12,13,14,15,16,17]

def test96 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 18 → Fin 73 := ![18,41,1,2,4,39,6,40,8,9,10,11,12,13,14,15,16,17]

def test97 : PaidTree.Plan ledger 18 :=
  (.endCut face53)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 18 → Fin 73 := ![18,38,1,2,4,39,6,40,8,9,10,11,41,13,14,15,16,17]

def test98 : PaidTree.Plan ledger 18 :=
  (.endCut face53)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 18 → Fin 73 := ![18,0,38,2,4,39,6,40,8,9,10,11,41,13,14,15,16,17]

def test99 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 18 → Fin 73 := ![18,0,1,2,4,39,6,40,8,38,10,11,41,13,14,15,16,17]

def test100 : PaidTree.Plan ledger 18 :=
  (.endCut face50)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 18 → Fin 73 := ![18,0,1,2,4,39,6,40,8,9,10,11,41,13,14,15,16,17]

theorem node101 : Proves ledger selector101 := by
  refine divide (g := {1,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node98 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node99 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node100 (by decide +kernel)

def selector102 : Fin 18 → Fin 73 := ![18,0,1,2,4,39,6,40,8,9,10,11,12,13,14,15,16,17]

theorem node102 : Proves ledger selector102 := by
  refine divide (g := {2,1,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 41) node96 (by decide +kernel)
  · exact take_child (i := 1) (t := 41) node97 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node101 (by decide +kernel)

def selector103 : Fin 18 → Fin 73 := ![18,0,1,2,4,39,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {2,1,7}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node89 (by decide +kernel)
  · exact take_child (i := 1) (t := 40) node95 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node102 (by decide +kernel)

def selector104 : Fin 18 → Fin 73 := ![18,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {2,1,5}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node69 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node88 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node103 (by decide +kernel)

def selector105 : Fin 18 → Fin 73 := ![31,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test105 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector68 node68) (.proved selector104 node104))

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test106 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 18 → Fin 73 := ![31,0,38,18,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test107 : PaidTree.Plan ledger 18 :=
  (.endCut face54)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 18 → Fin 73 := ![31,41,1,18,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

def test108 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 18 → Fin 73 := ![31,0,41,18,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

def test109 : PaidTree.Plan ledger 18 :=
  (.endCut face66)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,6,7,8,38,10,11,41,13,14,15,16,17]

def test110 : PaidTree.Plan ledger 18 :=
  (.endCut face66)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

theorem node111 : Proves ledger selector111 := by
  refine divide (g := {1,2,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 41) node108 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node109 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node110 (by decide +kernel)

def selector112 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {1,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node106 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node107 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node111 (by decide +kernel)

def selector113 : Fin 18 → Fin 73 := ![18,38,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test113 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 18 → Fin 73 := ![18,0,38,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test114 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 18 → Fin 73 := ![18,41,1,2,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

def test115 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 18 → Fin 73 := ![18,0,41,2,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

def test116 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,6,7,8,38,10,11,41,13,14,15,16,17]

def test117 : PaidTree.Plan ledger 18 :=
  (.endCut face66)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,6,7,8,38,10,11,12,13,14,15,16,17]

theorem node118 : Proves ledger selector118 := by
  refine divide (g := {1,2,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 41) node115 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node116 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node117 (by decide +kernel)

def selector119 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {1,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node113 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node114 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node118 (by decide +kernel)

def selector120 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test120 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector112 node112) (.proved selector119 node119))

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

def test121 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 18 → Fin 73 := ![31,0,38,18,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

def test122 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 18 → Fin 73 := ![31,41,1,18,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

def test123 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 18 → Fin 73 := ![31,0,41,18,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

def test124 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,8,38,10,11,41,13,14,15,16,17]

def test125 : PaidTree.Plan ledger 18 :=
  (.endCut face58)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {1,2,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 41) node123 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node124 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node125 (by decide +kernel)

def selector127 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

theorem node127 : Proves ledger selector127 := by
  refine divide (g := {1,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node121 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node122 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node126 (by decide +kernel)

def selector128 : Fin 18 → Fin 73 := ![18,38,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

def test128 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 18 → Fin 73 := ![18,0,38,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

def test129 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 18 → Fin 73 := ![18,41,1,2,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

def test130 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 18 → Fin 73 := ![18,0,41,2,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

def test131 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,8,38,10,11,41,13,14,15,16,17]

def test132 : PaidTree.Plan ledger 18 :=
  (.endCut face58)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,8,38,10,11,12,13,14,15,16,17]

theorem node133 : Proves ledger selector133 := by
  refine divide (g := {1,2,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 41) node130 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node131 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node132 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
