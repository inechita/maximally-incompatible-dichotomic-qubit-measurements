import QubitMeasurements.Seven.TenJoint152Cut00
import QubitMeasurements.Seven.TenJoint152Cut01
import QubitMeasurements.Seven.TenJoint152Cut02
import QubitMeasurements.Seven.TenJoint152Cut03
import QubitMeasurements.Seven.TenJoint152Cut04
import QubitMeasurements.Seven.TenJoint152Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 14 → Fin 166 := ![0,28,2,3,4,14,6,7,15,9,10,11,24,26]

def test0 : PaidTree.Plan ledger 14 :=
  (.fork r0 12 0 (.endCut face106) (.endCut face265))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 14 → Fin 166 := ![0,1,2,3,4,28,6,7,15,9,10,11,24,26]

def test1 : PaidTree.Plan ledger 14 :=
  (.fork r1 13 0 (.fork r0 12 0 (.endCut face2) (.endCut face6)) (.endCut face6))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 14 → Fin 166 := ![0,1,2,3,4,14,6,7,28,9,10,11,24,26]

def test2 : PaidTree.Plan ledger 14 :=
  (.endCut face4)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 14 → Fin 166 := ![0,1,2,28,4,14,6,7,15,9,10,11,24,26]

def test3 : PaidTree.Plan ledger 14 :=
  (.endCut face5)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 14 → Fin 166 := ![0,1,2,3,4,14,6,7,15,9,10,11,24,26]

theorem node4 : Proves ledger selector4 := by
  refine divide (g := {1,5,8,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 28) node0 (by decide +kernel)
  · exact take_child (i := 5) (t := 28) node1 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node2 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node3 (by decide +kernel)

def selector5 : Fin 14 → Fin 166 := ![26,1,2,3,4,28,6,7,15,9,10,11,24,33]

def test5 : PaidTree.Plan ledger 14 :=
  (.endCut face6)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 14 → Fin 166 := ![26,1,2,28,4,14,6,7,15,9,10,11,24,33]

def test6 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 14 → Fin 166 := ![26,28,2,3,4,14,6,7,15,9,10,11,24,33]

def test7 : PaidTree.Plan ledger 14 :=
  (.endCut face265)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 14 → Fin 166 := ![26,1,2,3,4,14,6,7,28,9,10,11,24,33]

def test8 : PaidTree.Plan ledger 14 :=
  (.endCut face17)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 14 → Fin 166 := ![26,1,2,3,4,14,6,7,15,9,10,11,24,33]

theorem node9 : Proves ledger selector9 := by
  refine divide (g := {5,3,1,8}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 28) node5 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node6 (by decide +kernel)
  · exact take_child (i := 1) (t := 28) node7 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node8 (by decide +kernel)

def selector10 : Fin 14 → Fin 166 := ![30,1,2,3,35,14,6,7,15,9,10,36,37,33]

def test10 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 14 → Fin 166 := ![30,1,2,35,4,14,6,7,15,9,10,36,37,33]

def test11 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 14 → Fin 166 := ![30,35,2,3,4,14,6,7,15,9,10,36,37,33]

def test12 : PaidTree.Plan ledger 14 :=
  (.endCut face265)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 14 → Fin 166 := ![30,1,2,3,4,14,6,7,15,35,10,36,37,33]

def test13 : PaidTree.Plan ledger 14 :=
  (.endCut face187)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 14 → Fin 166 := ![30,1,2,3,4,14,6,7,35,9,10,36,37,33]

def test14 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 14 → Fin 166 := ![30,1,2,3,4,35,6,7,15,9,10,36,37,33]

def test15 : PaidTree.Plan ledger 14 :=
  (.endCut face173)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 14 → Fin 166 := ![30,1,2,3,4,14,6,7,15,9,10,36,37,33]

theorem node16 : Proves ledger selector16 := by
  refine divide (g := {4,3,1,9,8,5}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 35) node10 (by decide +kernel)
  · exact take_child (i := 3) (t := 35) node11 (by decide +kernel)
  · exact take_child (i := 1) (t := 35) node12 (by decide +kernel)
  · exact take_child (i := 9) (t := 35) node13 (by decide +kernel)
  · exact take_child (i := 8) (t := 35) node14 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node15 (by decide +kernel)

def selector17 : Fin 14 → Fin 166 := ![19,1,2,32,4,45,6,7,15,9,10,11,20,22]

def test17 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 14 → Fin 166 := ![19,1,2,3,32,45,6,7,15,9,10,11,20,22]

def test18 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 14 → Fin 166 := ![19,1,2,3,4,45,6,7,32,9,10,11,20,22]

def test19 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 14 → Fin 166 := ![19,32,2,3,4,45,6,7,15,9,10,11,20,22]

def test20 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 14 → Fin 166 := ![19,1,32,3,4,45,6,7,15,9,10,11,20,22]

def test21 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 1 (.endCut face167) (.endCut face19))

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 14 → Fin 166 := ![19,1,2,3,4,45,6,7,15,9,10,11,20,22]

theorem node22 : Proves ledger selector22 := by
  refine divide (g := {3,4,8,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 32) node17 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node18 (by decide +kernel)
  · exact take_child (i := 8) (t := 32) node19 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node20 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node21 (by decide +kernel)

def selector23 : Fin 14 → Fin 166 := ![19,1,2,3,4,34,6,7,15,9,10,11,12,13]

def test23 : PaidTree.Plan ledger 14 :=
  (.fork r22 12 5 (.fork r17 13 8 (.fork r20 13 5 (.fork r6 11 1 (.fork r11 9 8 (.endCut face174) (.endCut face17)) (.endCut face19)) (.fork r15 13 8 (.fork r11 9 8 (.endCut face174) (.endCut face17)) (.endCut face132))) (.endCut face132)) (.fork r21 12 8 (.fork r17 13 8 (.proved selector22 node22) (.endCut face132)) (.endCut face132)))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 14 → Fin 166 := ![19,1,2,34,4,14,6,7,15,9,10,11,12,13]

def test24 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 14 → Fin 166 := ![19,1,2,3,4,14,6,7,15,34,10,11,12,13]

def test25 : PaidTree.Plan ledger 14 :=
  (.fork r19 13 5 (.fork r24 12 5 (.fork r3 13 5 (.endCut face187) (.endCut face174)) (.fork r23 13 12 (.fork r21 12 8 (.endCut face174) (.endCut face132)) (.endCut face174))) (.fork r17 13 8 (.fork r21 12 8 (.fork r15 13 8 (.endCut face174) (.endCut face132)) (.endCut face132)) (.endCut face132)))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 14 → Fin 166 := ![19,34,2,3,4,14,6,7,15,9,10,11,12,13]

def test26 : PaidTree.Plan ledger 14 :=
  (.fork r24 12 5 (.fork r25 8 0 (.endCut face132) (.endCut face265)) (.fork r22 12 1 (.endCut face19) (.fork r21 12 8 (.endCut face19) (.endCut face132))))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 14 → Fin 166 := ![19,1,2,3,34,14,6,7,15,9,10,11,12,13]

def test27 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 14 → Fin 166 := ![19,1,2,3,4,14,6,7,15,9,10,11,12,13]

theorem node28 : Proves ledger selector28 := by
  refine divide (g := {5,3,9,1,4}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 34) node23 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node24 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node25 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node26 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node27 (by decide +kernel)

def selector29 : Fin 14 → Fin 166 := ![14,1,2,34,4,5,6,7,15,9,10,11,12,13]

def test29 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 14 → Fin 166 := ![34,1,2,3,57,5,6,7,15,18,10,48,54,56]

def test30 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 14 → Fin 166 := ![34,1,2,57,4,5,6,7,15,18,10,48,54,56]

def test31 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 14 → Fin 166 := ![34,1,2,3,4,57,6,7,15,18,10,48,54,56]

def test32 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,15,57,10,48,54,56]

def test33 : PaidTree.Plan ledger 14 :=
  (.endCut face29)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,15,18,10,48,54,56]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {4,3,5,9}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 57) node30 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node31 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node32 (by decide +kernel)
  · exact take_child (i := 9) (t := 57) node33 (by decide +kernel)

def selector35 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,32,56,10,48,54,52]

def test35 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 14 → Fin 166 := ![34,1,2,32,4,5,6,7,15,56,10,48,54,52]

def test36 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 14 → Fin 166 := ![34,1,2,3,32,5,6,7,15,56,10,48,54,52]

def test37 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 14 → Fin 166 := ![34,32,2,3,4,5,6,7,15,56,10,48,54,52]

def test38 : PaidTree.Plan ledger 14 :=
  (.fork r27 12 0 (.endCut face200) (.endCut face200))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 14 → Fin 166 := ![34,1,32,3,4,5,6,7,15,56,10,48,54,52]

def test39 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,15,56,10,48,54,52]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {8,3,4,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 32) node35 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node36 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node37 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node38 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node39 (by decide +kernel)

def selector41 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,17,54,10,48,51,52]

def test41 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 14 → Fin 166 := ![34,1,2,17,4,5,6,7,15,54,10,48,51,52]

def test42 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 14 → Fin 166 := ![34,1,2,3,17,5,6,7,15,54,10,48,51,52]

def test43 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 14 → Fin 166 := ![34,1,17,3,4,5,6,7,15,54,10,48,51,52]

def test44 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 14 → Fin 166 := ![34,17,2,3,4,5,6,7,15,54,10,48,51,52]

def test45 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 14 → Fin 166 := ![34,1,2,3,4,17,6,7,15,54,10,48,51,52]

def test46 : PaidTree.Plan ledger 14 :=
  (.endCut face37)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,15,54,10,48,51,52]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {8,3,4,2,1,5}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 17) node41 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node42 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node43 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node44 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node45 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node46 (by decide +kernel)

def selector48 : Fin 14 → Fin 166 := ![34,1,2,3,4,50,6,7,61,18,10,48,12,13]

def test48 : PaidTree.Plan ledger 14 :=
  (.fork r34 12 9 (.fork r35 11 1 (.endCut face177) (.endCut face19)) (.endCut face132))

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 14 → Fin 166 := ![34,1,2,61,4,50,6,7,15,18,10,48,12,13]

def test49 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 14 → Fin 166 := ![34,61,2,3,4,50,6,7,15,18,10,48,12,13]

def test50 : PaidTree.Plan ledger 14 :=
  (.fork r34 12 9 (.endCut face19) (.fork r22 12 0 (.endCut face19) (.fork r21 12 8 (.endCut face19) (.endCut face132))))

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 14 → Fin 166 := ![34,1,61,3,4,50,6,7,15,18,10,48,12,13]

def test51 : PaidTree.Plan ledger 14 :=
  (.fork r37 13 2 (.endCut face41) (.fork r36 13 6 (.endCut face191) (.fork r17 13 8 (.endCut face191) (.endCut face76))))

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 14 → Fin 166 := ![34,1,2,3,4,50,6,7,15,18,10,48,12,13]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {8,3,1,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 61) node48 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node49 (by decide +kernel)
  · exact take_child (i := 1) (t := 61) node50 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node51 (by decide +kernel)

def selector53 : Fin 14 → Fin 166 := ![34,1,2,32,4,48,6,7,15,9,10,11,20,22]

def test53 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 14 → Fin 166 := ![34,1,2,3,32,48,6,7,15,9,10,11,20,22]

def test54 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 14 → Fin 166 := ![34,1,2,3,4,48,6,7,32,9,10,11,20,22]

def test55 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 14 → Fin 166 := ![34,32,2,3,4,48,6,7,15,9,10,11,20,22]

def test56 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 14 → Fin 166 := ![34,1,32,3,4,48,6,7,15,9,10,11,20,22]

def test57 : PaidTree.Plan ledger 14 :=
  (.fork r41 11 2 (.fork r40 13 2 (.fork r39 10 2 (.fork r11 9 8 (.endCut face174) (.endCut face167)) (.endCut face167)) (.endCut face167)) (.fork r6 11 1 (.endCut face167) (.endCut face19)))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 14 → Fin 166 := ![34,1,2,3,4,48,6,7,15,9,10,11,20,22]

theorem node58 : Proves ledger selector58 := by
  refine divide (g := {3,4,8,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 32) node53 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node54 (by decide +kernel)
  · exact take_child (i := 8) (t := 32) node55 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node56 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node57 (by decide +kernel)

def selector59 : Fin 14 → Fin 166 := ![34,1,2,3,4,5,6,7,15,9,10,11,12,13]

def test59 : PaidTree.Plan ledger 14 :=
  (.fork r42 11 5 (.fork r11 9 8 (.fork r38 13 5 (.fork r34 12 9 (.fork r32 13 5 (.fork r29 12 9 (.fork r28 13 9 (.proved selector34 node34) (.proved selector40 node40)) (.proved selector47 node47)) (.fork r31 13 0 (.endCut face37) (.fork r30 13 8 (.endCut face37) (.endCut face17)))) (.fork r32 13 5 (.fork r21 12 8 (.fork r33 13 8 (.endCut face38) (.endCut face132)) (.endCut face132)) (.fork r30 13 8 (.fork r22 12 0 (.endCut face37) (.fork r21 12 8 (.endCut face37) (.endCut face132))) (.endCut face132)))) (.proved selector52 node52)) (.fork r35 11 1 (.fork r34 12 8 (.endCut face43) (.endCut face132)) (.endCut face207))) (.fork r21 12 8 (.fork r17 13 8 (.proved selector58 node58) (.endCut face132)) (.endCut face132)))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 14 → Fin 166 := ![14,34,2,3,4,5,6,7,15,9,10,11,12,13]

def test60 : PaidTree.Plan ledger 14 :=
  (.fork r24 12 0 (.endCut face265) (.fork r44 12 5 (.fork r43 12 8 (.endCut face265) (.endCut face132)) (.fork r11 9 8 (.fork r22 12 1 (.endCut face49) (.fork r34 12 9 (.endCut face49) (.fork r21 12 8 (.endCut face58) (.endCut face132)))) (.endCut face207))))

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 14 → Fin 166 := ![33,1,2,3,4,5,6,7,32,34,10,11,45,47]

def test61 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 14 → Fin 166 := ![33,1,2,32,4,5,6,7,15,34,10,11,45,47]

def test62 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 14 → Fin 166 := ![33,1,2,3,32,5,6,7,15,34,10,11,45,47]

def test63 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 14 → Fin 166 := ![33,32,2,3,4,5,6,7,15,34,10,11,45,47]

def test64 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 14 → Fin 166 := ![33,1,32,3,4,5,6,7,15,34,10,11,45,47]

def test65 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 14 → Fin 166 := ![33,1,2,3,4,5,6,7,15,34,10,11,45,47]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {8,3,4,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 32) node61 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node62 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node63 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node64 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node65 (by decide +kernel)

def selector67 : Fin 14 → Fin 166 := ![33,1,2,3,4,5,6,7,17,34,10,11,47,27]

def test67 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 14 → Fin 166 := ![33,1,2,17,4,5,6,7,15,34,10,11,47,27]

def test68 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 14 → Fin 166 := ![33,1,2,3,17,5,6,7,15,34,10,11,47,27]

def test69 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 14 → Fin 166 := ![33,1,17,3,4,5,6,7,15,34,10,11,47,27]

def test70 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 14 → Fin 166 := ![33,17,2,3,4,5,6,7,15,34,10,11,47,27]

def test71 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 14 → Fin 166 := ![33,1,2,3,4,17,6,7,15,34,10,11,47,27]

def test72 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 14 → Fin 166 := ![33,1,2,3,4,5,6,7,15,34,10,11,47,27]

theorem node73 : Proves ledger selector73 := by
  refine divide (g := {8,3,4,2,1,5}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 17) node67 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node68 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node69 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node70 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node72 (by decide +kernel)

def selector74 : Fin 14 → Fin 166 := ![23,1,2,3,4,5,6,7,16,34,10,11,12,13]

def test74 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 14 → Fin 166 := ![23,1,2,16,4,5,6,7,15,34,10,11,12,13]

def test75 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 14 → Fin 166 := ![23,1,2,3,16,5,6,7,15,34,10,11,12,13]

def test76 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 14 → Fin 166 := ![23,16,2,3,4,5,6,7,15,34,10,11,12,13]

def test77 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 8 (.endCut face58) (.endCut face132))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 14 → Fin 166 := ![23,1,69,3,4,16,6,7,15,34,10,11,12,13]

def test78 : PaidTree.Plan ledger 14 :=
  (.fork r17 13 8 (.fork r15 13 8 (.endCut face59) (.endCut face132)) (.endCut face132))

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 14 → Fin 166 := ![23,69,2,3,4,16,6,7,15,34,10,11,12,13]

def test79 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 8 (.endCut face19) (.endCut face132))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 14 → Fin 166 := ![23,1,2,3,4,16,6,7,69,34,10,11,12,13]

def test80 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 14 → Fin 166 := ![23,1,2,3,4,16,6,7,15,34,10,11,12,13]

theorem node81 : Proves ledger selector81 := by
  refine divide (g := {2,1,8}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 69) node78 (by decide +kernel)
  · exact take_child (i := 1) (t := 69) node79 (by decide +kernel)
  · exact take_child (i := 8) (t := 69) node80 (by decide +kernel)

def selector82 : Fin 14 → Fin 166 := ![23,1,2,3,4,5,6,7,15,34,10,11,12,13]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {8,3,4,1,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 16) node74 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node75 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node76 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node77 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node81 (by decide +kernel)

def selector83 : Fin 14 → Fin 166 := ![14,1,2,3,4,5,6,7,15,34,10,11,12,13]

def test83 : PaidTree.Plan ledger 14 :=
  (.fork r19 13 0 (.fork r3 13 0 (.fork r22 12 9 (.endCut face187) (.fork r21 12 8 (.endCut face187) (.endCut face132))) (.fork r23 13 12 (.fork r22 12 9 (.proved selector66 node66) (.fork r21 12 8 (.endCut face56) (.endCut face132))) (.fork r2 13 8 (.proved selector73 node73) (.endCut face132)))) (.proved selector82 node82))

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 14 → Fin 166 := ![14,1,2,3,34,5,6,7,15,9,10,11,12,13]

def test84 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 14 → Fin 166 := ![14,1,2,3,4,5,6,7,15,9,10,11,12,13]

theorem node85 : Proves ledger selector85 := by
  refine divide (g := {3,0,1,9,4}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 34) node29 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node59 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node60 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node83 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node84 (by decide +kernel)

def selector86 : Fin 14 → Fin 166 := ![49,1,2,3,4,5,6,7,8,9,10,11,20,13]

def test86 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 1 (.fork r46 11 1 (.endCut face275) (.endCut face275)) (.endCut face61))

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 14 → Fin 166 := ![15,1,2,49,4,5,6,7,8,9,10,11,20,13]

def test87 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 14 → Fin 166 := ![15,1,2,3,49,5,6,7,8,9,10,11,20,13]

def test88 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 14 → Fin 166 := ![15,49,2,3,4,5,6,7,8,9,10,11,20,13]

def test89 : PaidTree.Plan ledger 14 :=
  (.fork r47 12 0 (.endCut face265) (.endCut face61))

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 14 → Fin 166 := ![15,1,2,17,4,5,6,7,8,49,10,11,20,50]

def test90 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 14 → Fin 166 := ![17,1,2,3,4,5,6,7,8,49,10,11,20,50]

def test91 : PaidTree.Plan ledger 14 :=
  (.endCut face67)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 14 → Fin 166 := ![15,1,2,3,17,5,6,7,8,49,10,11,20,50]

def test92 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 14 → Fin 166 := ![15,17,2,3,4,5,6,7,8,49,10,11,20,50]

def test93 : PaidTree.Plan ledger 14 :=
  (.endCut face58)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 14 → Fin 166 := ![15,1,17,3,4,5,6,7,8,49,10,11,20,50]

def test94 : PaidTree.Plan ledger 14 :=
  (.endCut face191)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 14 → Fin 166 := ![15,1,2,3,4,17,6,7,8,49,10,11,20,50]

def test95 : PaidTree.Plan ledger 14 :=
  (.fork r30 13 0 (.endCut face65) (.endCut face67))

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 14 → Fin 166 := ![15,1,2,3,4,5,6,7,8,49,10,11,20,50]

theorem node96 : Proves ledger selector96 := by
  refine divide (g := {3,0,4,1,2,5}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node90 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node91 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node92 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node93 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node94 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node95 (by decide +kernel)

def selector97 : Fin 14 → Fin 166 := ![15,1,2,3,4,5,6,7,8,49,10,11,20,13]

def test97 : PaidTree.Plan ledger 14 :=
  (.fork r38 13 5 (.proved selector96 node96) (.fork r17 13 0 (.fork r15 13 0 (.fork r30 5 0 (.fork r48 13 1 (.endCut face65) (.endCut face19)) (.endCut face67)) (.endCut face67)) (.endCut face67)))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 14 → Fin 166 := ![15,1,2,3,4,49,6,7,8,9,10,11,20,13]

def test98 : PaidTree.Plan ledger 14 :=
  (.fork r17 13 0 (.fork r6 11 1 (.fork r15 13 0 (.fork r11 9 0 (.endCut face68) (.endCut face69)) (.endCut face275)) (.endCut face19)) (.fork r6 11 1 (.fork r46 11 1 (.endCut face275) (.endCut face19)) (.endCut face19)))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 14 → Fin 166 := ![15,1,2,3,4,5,6,7,8,9,10,11,20,13]

theorem node99 : Proves ledger selector99 := by
  refine divide (g := {0,3,4,1,9,5}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node86 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node87 (by decide +kernel)
  · exact take_child (i := 4) (t := 49) node88 (by decide +kernel)
  · exact take_child (i := 1) (t := 49) node89 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node97 (by decide +kernel)
  · exact take_child (i := 5) (t := 49) node98 (by decide +kernel)

def selector100 : Fin 14 → Fin 166 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test100 : PaidTree.Plan ledger 14 :=
  (.fork r49 8 0 (.fork r45 5 0 (.fork r26 12 0 (.fork r19 13 5 (.fork r9 12 0 (.fork r4 13 0 (.proved selector4 node4) (.fork r3 13 5 (.proved selector9 node9) (.fork r2 13 8 (.endCut face6) (.endCut face132)))) (.fork r8 12 5 (.fork r6 11 1 (.fork r3 13 5 (.fork r5 8 0 (.endCut face132) (.proved selector16 node16)) (.fork r2 13 8 (.endCut face173) (.endCut face132))) (.endCut face265)) (.fork r7 12 8 (.fork r6 11 1 (.endCut face173) (.endCut face19)) (.fork r6 11 1 (.endCut face132) (.endCut face132))))) (.fork r18 13 0 (.fork r14 13 0 (.fork r9 12 0 (.fork r4 5 0 (.fork r11 9 8 (.fork r10 13 0 (.fork r1 5 0 (.endCut face11) (.endCut face174)) (.endCut face12)) (.endCut face13)) (.fork r6 11 1 (.endCut face173) (.endCut face19))) (.fork r7 12 8 (.fork r12 13 1 (.fork r6 11 1 (.endCut face173) (.endCut face19)) (.endCut face19)) (.endCut face132))) (.fork r11 9 8 (.fork r13 13 8 (.endCut face12) (.fork r6 11 1 (.endCut face17) (.endCut face19))) (.endCut face17))) (.fork r17 13 8 (.fork r16 8 0 (.endCut face132) (.fork r15 13 8 (.fork r6 11 1 (.fork r11 9 8 (.endCut face68) (.endCut face17)) (.fork r7 12 8 (.endCut face19) (.endCut face132))) (.endCut face132))) (.endCut face132)))) (.proved selector28 node28)) (.proved selector85 node85)) (.fork r21 12 0 (.proved selector99 node99) (.fork r6 11 1 (.endCut face275) (.endCut face61))))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
