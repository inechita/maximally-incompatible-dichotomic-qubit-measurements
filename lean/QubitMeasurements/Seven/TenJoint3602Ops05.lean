import QubitMeasurements.Seven.TenJoint3602Ops04

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector677 : Fin 15 → Fin 81 := ![0,78,1,2,3,4,22,6,7,40,16,11,12,13,14]

theorem node677 : Proves ledger selector677 := by
  refine divide (g := {3,5,0,10,8,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 24) node671 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node672 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node673 (by decide +kernel)
  · exact take_child (i := 10) (t := 24) node674 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node675 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node676 (by decide +kernel)

def selector678 : Fin 15 → Fin 81 := ![0,31,1,2,3,4,22,6,7,40,16,11,12,13,14]

def test678 : PaidTree.Plan ledger 15 :=
  (.fork r45 1 6 (.fork r40 3 1 (.endCut face42) (.proved selector677 node677)) (.fork r40 3 6 (.endCut face42) (.endCut face263)))

theorem node678 : Proves ledger selector678 :=
  PaidTree.accepted (P := test678) (by decide +kernel)

def selector679 : Fin 15 → Fin 81 := ![0,31,1,2,3,4,22,6,7,15,16,11,12,13,14]

theorem node679 : Proves ledger selector679 := by
  refine divide (g := {3,5,8,0,6,9}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 40) node645 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node646 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node647 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node669 (by decide +kernel)
  · exact take_child (i := 6) (t := 40) node670 (by decide +kernel)
  · exact take_child (i := 9) (t := 40) node678 (by decide +kernel)

def selector680 : Fin 15 → Fin 81 := ![0,31,1,2,3,4,5,6,7,15,16,11,12,13,14]

def test680 : PaidTree.Plan ledger 15 :=
  (.fork r2 10 6 (.fork r44 10 1 (.fork r24 6 1 (.fork r39 5 10 (.endCut face41) (.endCut face236)) (.fork r0 9 8 (.fork r40 3 10 (.endCut face42) (.endCut face246)) (.proved selector632 node632))) (.fork r0 9 8 (.fork r5 9 0 (.endCut face243) (.endCut face244)) (.proved selector644 node644))) (.proved selector679 node679))

theorem node680 : Proves ledger selector680 :=
  PaidTree.accepted (P := test680) (by decide +kernel)

def selector681 : Fin 15 → Fin 81 := ![0,30,1,2,31,4,5,6,73,15,16,11,12,13,14]

def test681 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node681 : Proves ledger selector681 :=
  PaidTree.accepted (P := test681) (by decide +kernel)

def selector682 : Fin 15 → Fin 81 := ![0,30,1,2,31,73,5,6,75,15,20,11,12,13,14]

def test682 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node682 : Proves ledger selector682 :=
  PaidTree.accepted (P := test682) (by decide +kernel)

def selector683 : Fin 15 → Fin 81 := ![0,75,1,2,31,73,5,6,7,15,20,11,12,13,14]

def test683 : PaidTree.Plan ledger 15 :=
  (.endCut face265)

theorem node683 : Proves ledger selector683 :=
  PaidTree.accepted (P := test683) (by decide +kernel)

def selector684 : Fin 15 → Fin 81 := ![0,30,1,2,31,75,5,6,7,15,20,11,12,13,14]

def test684 : PaidTree.Plan ledger 15 :=
  (.endCut face264)

theorem node684 : Proves ledger selector684 :=
  PaidTree.accepted (P := test684) (by decide +kernel)

def selector685 : Fin 15 → Fin 81 := ![0,30,1,2,31,73,5,6,7,15,20,11,12,13,14]

theorem node685 : Proves ledger selector685 := by
  refine divide (g := {8,1,5}) (t := 75) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 75) node682 (by decide +kernel)
  · exact take_child (i := 1) (t := 75) node683 (by decide +kernel)
  · exact take_child (i := 5) (t := 75) node684 (by decide +kernel)

def selector686 : Fin 15 → Fin 81 := ![0,30,1,2,31,73,5,6,7,15,16,11,12,13,14]

def test686 : PaidTree.Plan ledger 15 :=
  (.fork r46 5 10 (.endCut face264) (.proved selector685 node685))

theorem node686 : Proves ledger selector686 :=
  PaidTree.accepted (P := test686) (by decide +kernel)

def selector687 : Fin 15 → Fin 81 := ![0,30,1,73,31,4,5,6,75,15,20,11,12,13,14]

def test687 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node687 : Proves ledger selector687 :=
  PaidTree.accepted (P := test687) (by decide +kernel)

def selector688 : Fin 15 → Fin 81 := ![0,75,1,73,31,4,5,6,7,15,20,11,12,13,14]

def test688 : PaidTree.Plan ledger 15 :=
  (.endCut face267)

theorem node688 : Proves ledger selector688 :=
  PaidTree.accepted (P := test688) (by decide +kernel)

def selector689 : Fin 15 → Fin 81 := ![0,30,1,75,31,4,5,6,7,15,20,11,12,13,14]

def test689 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node689 : Proves ledger selector689 :=
  PaidTree.accepted (P := test689) (by decide +kernel)

def selector690 : Fin 15 → Fin 81 := ![0,30,1,73,31,4,5,6,7,15,20,11,12,13,14]

theorem node690 : Proves ledger selector690 := by
  refine divide (g := {8,1,3}) (t := 75) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 75) node687 (by decide +kernel)
  · exact take_child (i := 1) (t := 75) node688 (by decide +kernel)
  · exact take_child (i := 3) (t := 75) node689 (by decide +kernel)

def selector691 : Fin 15 → Fin 81 := ![0,30,1,73,31,4,5,6,7,15,16,11,12,13,14]

def test691 : PaidTree.Plan ledger 15 :=
  (.fork r46 3 10 (.endCut face266) (.proved selector690 node690))

theorem node691 : Proves ledger selector691 :=
  PaidTree.accepted (P := test691) (by decide +kernel)

def selector692 : Fin 15 → Fin 81 := ![0,73,1,80,31,4,51,6,7,15,16,11,12,13,14]

def test692 : PaidTree.Plan ledger 15 :=
  (.endCut face268)

theorem node692 : Proves ledger selector692 :=
  PaidTree.accepted (P := test692) (by decide +kernel)

def selector693 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,6,7,15,80,11,12,13,14]

def test693 : PaidTree.Plan ledger 15 :=
  (.endCut face236)

theorem node693 : Proves ledger selector693 :=
  PaidTree.accepted (P := test693) (by decide +kernel)

def selector694 : Fin 15 → Fin 81 := ![0,73,1,2,31,80,51,6,7,15,16,11,12,13,14]

def test694 : PaidTree.Plan ledger 15 :=
  (.endCut face270)

theorem node694 : Proves ledger selector694 :=
  PaidTree.accepted (P := test694) (by decide +kernel)

def selector695 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,6,80,15,16,11,12,13,14]

def test695 : PaidTree.Plan ledger 15 :=
  (.endCut face271)

theorem node695 : Proves ledger selector695 :=
  PaidTree.accepted (P := test695) (by decide +kernel)

def selector696 : Fin 15 → Fin 81 := ![0,73,1,2,31,77,51,80,7,15,16,11,12,13,14]

def test696 : PaidTree.Plan ledger 15 :=
  (.endCut face218)

theorem node696 : Proves ledger selector696 :=
  PaidTree.accepted (P := test696) (by decide +kernel)

def selector697 : Fin 15 → Fin 81 := ![0,73,1,77,31,4,51,80,7,15,16,11,12,13,14]

def test697 : PaidTree.Plan ledger 15 :=
  (.endCut face268)

theorem node697 : Proves ledger selector697 :=
  PaidTree.accepted (P := test697) (by decide +kernel)

def selector698 : Fin 15 → Fin 81 := ![77,73,1,2,31,4,51,80,7,15,16,11,12,13,14]

def test698 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node698 : Proves ledger selector698 :=
  PaidTree.accepted (P := test698) (by decide +kernel)

def selector699 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,80,7,15,77,11,12,13,14]

def test699 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node699 : Proves ledger selector699 :=
  PaidTree.accepted (P := test699) (by decide +kernel)

def selector700 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,77,80,7,15,16,11,12,13,14]

def test700 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node700 : Proves ledger selector700 :=
  PaidTree.accepted (P := test700) (by decide +kernel)

def selector701 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,80,77,15,16,11,12,13,14]

def test701 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node701 : Proves ledger selector701 :=
  PaidTree.accepted (P := test701) (by decide +kernel)

def selector702 : Fin 15 → Fin 81 := ![0,73,77,2,31,55,51,80,7,15,16,11,12,13,14]

def test702 : PaidTree.Plan ledger 15 :=
  (.endCut face218)

theorem node702 : Proves ledger selector702 :=
  PaidTree.accepted (P := test702) (by decide +kernel)

def selector703 : Fin 15 → Fin 81 := ![0,73,77,55,31,4,51,80,7,15,16,11,12,13,14]

def test703 : PaidTree.Plan ledger 15 :=
  (.endCut face268)

theorem node703 : Proves ledger selector703 :=
  PaidTree.accepted (P := test703) (by decide +kernel)

def selector704 : Fin 15 → Fin 81 := ![0,73,77,2,31,4,51,80,55,15,16,11,12,13,14]

def test704 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node704 : Proves ledger selector704 :=
  PaidTree.accepted (P := test704) (by decide +kernel)

def selector705 : Fin 15 → Fin 81 := ![0,73,77,2,31,4,55,80,7,15,16,11,12,13,14]

def test705 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node705 : Proves ledger selector705 :=
  PaidTree.accepted (P := test705) (by decide +kernel)

def selector706 : Fin 15 → Fin 81 := ![0,73,77,2,31,4,51,80,7,15,55,11,12,13,14]

def test706 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node706 : Proves ledger selector706 :=
  PaidTree.accepted (P := test706) (by decide +kernel)

def selector707 : Fin 15 → Fin 81 := ![0,73,77,2,31,4,51,80,7,15,16,11,12,13,14]

theorem node707 : Proves ledger selector707 := by
  refine divide (g := {5,3,8,6,10}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 55) node702 (by decide +kernel)
  · exact take_child (i := 3) (t := 55) node703 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node704 (by decide +kernel)
  · exact take_child (i := 6) (t := 55) node705 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node706 (by decide +kernel)

def selector708 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,80,7,15,16,11,12,13,14]

theorem node708 : Proves ledger selector708 := by
  refine divide (g := {5,3,0,10,6,8,2}) (t := 77) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 77) node696 (by decide +kernel)
  · exact take_child (i := 3) (t := 77) node697 (by decide +kernel)
  · exact take_child (i := 0) (t := 77) node698 (by decide +kernel)
  · exact take_child (i := 10) (t := 77) node699 (by decide +kernel)
  · exact take_child (i := 6) (t := 77) node700 (by decide +kernel)
  · exact take_child (i := 8) (t := 77) node701 (by decide +kernel)
  · exact take_child (i := 2) (t := 77) node707 (by decide +kernel)

def selector709 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,51,6,7,15,16,11,12,13,14]

theorem node709 : Proves ledger selector709 := by
  refine divide (g := {3,10,5,8,7}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 80) node692 (by decide +kernel)
  · exact take_child (i := 10) (t := 80) node693 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node694 (by decide +kernel)
  · exact take_child (i := 8) (t := 80) node695 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node708 (by decide +kernel)

def selector710 : Fin 15 → Fin 81 := ![0,20,1,72,51,4,5,6,7,15,16,11,12,13,14]

def test710 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node710 : Proves ledger selector710 :=
  PaidTree.accepted (P := test710) (by decide +kernel)

def selector711 : Fin 15 → Fin 81 := ![0,20,1,2,51,72,5,6,7,15,16,11,12,13,14]

def test711 : PaidTree.Plan ledger 15 :=
  (.endCut face274)

theorem node711 : Proves ledger selector711 :=
  PaidTree.accepted (P := test711) (by decide +kernel)

def selector712 : Fin 15 → Fin 81 := ![0,20,1,2,51,4,5,6,7,15,72,11,12,13,14]

def test712 : PaidTree.Plan ledger 15 :=
  (.endCut face275)

theorem node712 : Proves ledger selector712 :=
  PaidTree.accepted (P := test712) (by decide +kernel)

def selector713 : Fin 15 → Fin 81 := ![72,20,1,2,51,4,5,6,7,15,16,11,12,13,14]

def test713 : PaidTree.Plan ledger 15 :=
  (.endCut face276)

theorem node713 : Proves ledger selector713 :=
  PaidTree.accepted (P := test713) (by decide +kernel)

def selector714 : Fin 15 → Fin 81 := ![0,20,1,2,51,4,5,6,72,15,16,11,12,13,14]

def test714 : PaidTree.Plan ledger 15 :=
  (.endCut face277)

theorem node714 : Proves ledger selector714 :=
  PaidTree.accepted (P := test714) (by decide +kernel)

def selector715 : Fin 15 → Fin 81 := ![0,20,1,2,51,4,5,6,7,15,16,11,12,13,14]

theorem node715 : Proves ledger selector715 := by
  refine divide (g := {3,5,10,0,8}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 72) node710 (by decide +kernel)
  · exact take_child (i := 5) (t := 72) node711 (by decide +kernel)
  · exact take_child (i := 10) (t := 72) node712 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node713 (by decide +kernel)
  · exact take_child (i := 8) (t := 72) node714 (by decide +kernel)

def selector716 : Fin 15 → Fin 81 := ![0,73,1,2,31,4,5,6,7,15,16,11,12,13,14]

def test716 : PaidTree.Plan ledger 15 :=
  (.fork r24 6 4 (.proved selector709 node709) (.fork r47 10 1 (.endCut face275) (.proved selector715 node715)))

theorem node716 : Proves ledger selector716 :=
  PaidTree.accepted (P := test716) (by decide +kernel)

def selector717 : Fin 15 → Fin 81 := ![0,30,1,2,31,4,5,6,7,15,16,11,12,13,14]

theorem node717 : Proves ledger selector717 := by
  refine divide (g := {8,5,3,1}) (t := 73) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 73) node681 (by decide +kernel)
  · exact take_child (i := 5) (t := 73) node686 (by decide +kernel)
  · exact take_child (i := 3) (t := 73) node691 (by decide +kernel)
  · exact take_child (i := 1) (t := 73) node716 (by decide +kernel)

def selector718 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,31,15,16,11,12,13,14]

def test718 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node718 : Proves ledger selector718 :=
  PaidTree.accepted (P := test718) (by decide +kernel)

def selector719 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,7,15,16,11,12,13,14]

theorem node719 : Proves ledger selector719 := by
  refine divide (g := {1,4,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node680 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node717 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node718 (by decide +kernel)

def selector720 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,7,8,10,11,12,13,14]

def test720 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.fork r12 8 1 (.proved selector571 node571) (.proved selector583 node583)) (.fork r8 0 9 (.proved selector625 node625) (.proved selector719 node719)))

theorem node720 : Proves ledger selector720 :=
  PaidTree.accepted (P := test720) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
