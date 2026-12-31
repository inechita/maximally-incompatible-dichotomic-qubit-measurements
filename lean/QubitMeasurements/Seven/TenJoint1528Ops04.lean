import QubitMeasurements.Seven.TenJoint1528Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector124 : Fin 12 → Fin 76 := ![33,72,14,12,4,5,6,7,8,73,9,52]

theorem node124 : Proves ledger selector124 := by
  refine divide (g := {3,7,5,6}) (t := 75) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 75) node120 (by decide +kernel)
  · exact take_child (i := 7) (t := 75) node121 (by decide +kernel)
  · exact take_child (i := 5) (t := 75) node122 (by decide +kernel)
  · exact take_child (i := 6) (t := 75) node123 (by decide +kernel)

def selector125 : Fin 12 → Fin 76 := ![33,72,35,1,4,5,6,7,8,73,9,29]

def test125 : PaidTree.Plan ledger 12 :=
  (.endCut face144)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 12 → Fin 76 := ![33,72,12,1,4,5,6,35,8,73,9,29]

def test126 : PaidTree.Plan ledger 12 :=
  (.endCut face145)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 12 → Fin 76 := ![33,72,12,1,35,5,6,7,8,73,9,29]

def test127 : PaidTree.Plan ledger 12 :=
  (.endCut face146)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 12 → Fin 76 := ![33,72,12,1,4,35,6,7,8,73,9,29]

def test128 : PaidTree.Plan ledger 12 :=
  (.endCut face147)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 12 → Fin 76 := ![33,72,12,1,4,5,35,7,8,73,9,29]

def test129 : PaidTree.Plan ledger 12 :=
  (.fork r24 6 0 (.fork r40 11 2 (.endCut face148) (.endCut face144)) (.endCut face149))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 12 → Fin 76 := ![33,72,12,1,4,5,6,7,8,73,9,29]

theorem node130 : Proves ledger selector130 := by
  refine divide (g := {2,7,4,5,6}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 35) node125 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node126 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node127 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node128 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node129 (by decide +kernel)

def selector131 : Fin 12 → Fin 76 := ![33,72,0,1,4,5,6,7,8,73,9,11]

def test131 : PaidTree.Plan ledger 12 :=
  (.fork r20 3 2 (.fork r19 11 2 (.proved selector119 node119) (.fork r16 11 3 (.fork r40 11 3 (.proved selector124 node124) (.endCut face144)) (.endCut face144))) (.fork r16 11 2 (.proved selector130 node130) (.endCut face144)))

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 12 → Fin 76 := ![33,72,0,1,3,5,6,7,8,73,9,11]

def test132 : PaidTree.Plan ledger 12 :=
  (.fork r20 3 2 (.fork r19 11 2 (.endCut face150) (.endCut face152)) (.endCut face152))

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 12 → Fin 76 := ![33,72,0,1,3,4,6,7,8,73,9,11]

def test133 : PaidTree.Plan ledger 12 :=
  (.fork r20 3 2 (.fork r19 11 2 (.endCut face153) (.endCut face154)) (.endCut face154))

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 12 → Fin 76 := ![33,72,0,1,3,4,5,6,8,73,9,11]

def test134 : PaidTree.Plan ledger 12 :=
  (.fork r20 3 2 (.fork r19 11 2 (.endCut face155) (.endCut face156)) (.endCut face156))

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
