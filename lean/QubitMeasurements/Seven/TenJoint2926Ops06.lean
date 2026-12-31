import QubitMeasurements.Seven.TenJoint2926Ops05

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector785 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,6,7,8,17,11,12,13,14,15]

theorem node785 : Proves ledger selector785 := by
  refine divide (g := {10,7,0,2,1,8}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 34) node766 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node767 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node768 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node778 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node779 (by decide +kernel)
  · exact take_child (i := 8) (t := 34) node784 (by decide +kernel)

def selector786 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,5,6,7,8,17,11,12,13,14,15]

theorem node786 : Proves ledger selector786 := by
  refine divide (g := {3,2,6}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 61) node727 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node758 (by decide +kernel)
  · exact take_child (i := 6) (t := 61) node785 (by decide +kernel)

def selector787 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,5,6,7,8,9,11,12,13,14,15]

theorem node787 : Proves ledger selector787 := by
  refine divide (g := {6,3,10}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 17) node687 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node718 (by decide +kernel)
  · exact take_child (i := 10) (t := 17) node786 (by decide +kernel)

def selector788 : Fin 16 → Fin 121 := ![0,1,30,2,3,4,5,6,7,8,9,11,12,13,14,15]

def test788 : PaidTree.Plan ledger 16 :=
  (.fork r33 5 4 (.proved selector661 node661) (.proved selector787 node787))

theorem node788 : Proves ledger selector788 :=
  PaidTree.accepted (P := test788) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
