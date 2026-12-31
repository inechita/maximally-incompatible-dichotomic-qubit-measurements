import QubitMeasurements.Seven.TenJoint903Ops04

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector654 : Fin 16 → Fin 99 := ![0,51,1,32,40,22,5,7,8,77,10,11,12,13,14,42]

theorem node654 : Proves ledger selector654 := by
  refine divide (g := {0,10,2,8,4,3}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 67) node648 (by decide +kernel)
  · exact take_child (i := 10) (t := 67) node649 (by decide +kernel)
  · exact take_child (i := 2) (t := 67) node650 (by decide +kernel)
  · exact take_child (i := 8) (t := 67) node651 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node652 (by decide +kernel)
  · exact take_child (i := 3) (t := 67) node653 (by decide +kernel)

def selector655 : Fin 16 → Fin 99 := ![0,51,1,32,3,22,5,7,8,77,10,11,12,13,14,15]

def test655 : PaidTree.Plan ledger 16 :=
  (.fork r12 3 15 (.endCut face279) (.fork r11 3 4 (.endCut face280) (.proved selector654 node654)))

theorem node655 : Proves ledger selector655 :=
  PaidTree.accepted (P := test655) (by decide +kernel)

def selector656 : Fin 16 → Fin 99 := ![0,51,22,32,3,61,5,7,8,77,10,11,12,13,14,15]

def test656 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node656 : Proves ledger selector656 :=
  PaidTree.accepted (P := test656) (by decide +kernel)

def selector657 : Fin 16 → Fin 99 := ![0,51,1,32,3,61,5,7,22,77,10,11,12,13,14,15]

def test657 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face83) (.endCut face286))

theorem node657 : Proves ledger selector657 :=
  PaidTree.accepted (P := test657) (by decide +kernel)

def selector658 : Fin 16 → Fin 99 := ![0,51,1,32,3,61,5,7,8,77,10,11,12,13,14,15]

theorem node658 : Proves ledger selector658 := by
  refine divide (g := {0,5,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node647 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node655 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node656 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node657 (by decide +kernel)

def selector659 : Fin 16 → Fin 99 := ![54,51,1,17,3,61,32,7,8,77,10,11,12,13,14,15]

def test659 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node659 : Proves ledger selector659 :=
  PaidTree.accepted (P := test659) (by decide +kernel)

def selector660 : Fin 16 → Fin 99 := ![0,51,54,17,3,61,32,7,8,77,10,11,12,13,14,15]

def test660 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node660 : Proves ledger selector660 :=
  PaidTree.accepted (P := test660) (by decide +kernel)

def selector661 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,32,7,54,77,10,11,12,13,14,15]

def test661 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node661 : Proves ledger selector661 :=
  PaidTree.accepted (P := test661) (by decide +kernel)

def selector662 : Fin 16 → Fin 99 := ![22,51,1,54,3,61,32,7,8,77,10,11,12,13,14,15]

def test662 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node662 : Proves ledger selector662 :=
  PaidTree.accepted (P := test662) (by decide +kernel)

def selector663 : Fin 16 → Fin 99 := ![33,51,1,54,40,34,32,7,8,77,10,11,12,13,14,42]

def test663 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node663 : Proves ledger selector663 :=
  PaidTree.accepted (P := test663) (by decide +kernel)

def selector664 : Fin 16 → Fin 99 := ![0,51,1,54,40,34,32,7,8,77,33,11,12,13,14,42]

def test664 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node664 : Proves ledger selector664 :=
  PaidTree.accepted (P := test664) (by decide +kernel)

def selector665 : Fin 16 → Fin 99 := ![0,51,33,54,40,34,32,7,8,77,10,11,12,13,14,42]

def test665 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node665 : Proves ledger selector665 :=
  PaidTree.accepted (P := test665) (by decide +kernel)

def selector666 : Fin 16 → Fin 99 := ![0,51,1,54,40,34,32,7,33,77,10,11,12,13,14,42]

def test666 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node666 : Proves ledger selector666 :=
  PaidTree.accepted (P := test666) (by decide +kernel)

def selector667 : Fin 16 → Fin 99 := ![0,51,1,54,40,34,33,7,8,77,10,11,12,13,14,42]

def test667 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node667 : Proves ledger selector667 :=
  PaidTree.accepted (P := test667) (by decide +kernel)

def selector668 : Fin 16 → Fin 99 := ![0,51,1,54,40,34,32,7,8,77,10,11,12,13,14,42]

theorem node668 : Proves ledger selector668 := by
  refine divide (g := {0,10,2,8,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node663 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node664 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node665 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node666 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node667 (by decide +kernel)

def selector669 : Fin 16 → Fin 99 := ![0,51,1,54,3,22,32,7,8,77,10,11,12,13,14,15]

def test669 : PaidTree.Plan ledger 16 :=
  (.fork r5 5 15 (.fork r12 6 15 (.endCut face56) (.fork r11 6 4 (.endCut face56) (.proved selector668 node668))) (.fork r11 6 4 (.endCut face280) (.fork r17 2 13 (.endCut face285) (.endCut face287))))

theorem node669 : Proves ledger selector669 :=
  PaidTree.accepted (P := test669) (by decide +kernel)

def selector670 : Fin 16 → Fin 99 := ![0,51,22,54,3,61,32,7,8,77,10,11,12,13,14,15]

def test670 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node670 : Proves ledger selector670 :=
  PaidTree.accepted (P := test670) (by decide +kernel)

def selector671 : Fin 16 → Fin 99 := ![0,51,1,54,3,61,32,7,22,77,10,11,12,13,14,15]

def test671 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face83) (.endCut face286))

theorem node671 : Proves ledger selector671 :=
  PaidTree.accepted (P := test671) (by decide +kernel)

def selector672 : Fin 16 → Fin 99 := ![0,51,1,54,3,61,32,7,8,77,10,11,12,13,14,15]

theorem node672 : Proves ledger selector672 := by
  refine divide (g := {0,5,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node662 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node669 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node670 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node671 (by decide +kernel)

def selector673 : Fin 16 → Fin 99 := ![22,51,1,17,3,61,32,7,8,77,54,11,12,13,14,15]

def test673 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node673 : Proves ledger selector673 :=
  PaidTree.accepted (P := test673) (by decide +kernel)

def selector674 : Fin 16 → Fin 99 := ![0,51,1,17,3,22,32,7,8,77,54,11,12,13,14,15]

def test674 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node674 : Proves ledger selector674 :=
  PaidTree.accepted (P := test674) (by decide +kernel)

def selector675 : Fin 16 → Fin 99 := ![0,51,22,17,3,61,32,7,8,77,54,11,12,13,14,15]

def test675 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node675 : Proves ledger selector675 :=
  PaidTree.accepted (P := test675) (by decide +kernel)

def selector676 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,32,7,22,77,54,11,12,13,14,15]

def test676 : PaidTree.Plan ledger 16 :=
  (.endCut face290)

theorem node676 : Proves ledger selector676 :=
  PaidTree.accepted (P := test676) (by decide +kernel)

def selector677 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,32,7,8,77,54,11,12,13,14,15]

theorem node677 : Proves ledger selector677 := by
  refine divide (g := {0,5,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node673 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node674 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node675 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node676 (by decide +kernel)

def selector678 : Fin 16 → Fin 99 := ![62,54,1,17,3,61,42,7,8,77,10,11,12,13,14,15]

def test678 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node678 : Proves ledger selector678 :=
  PaidTree.accepted (P := test678) (by decide +kernel)

def selector679 : Fin 16 → Fin 99 := ![0,54,62,17,3,61,42,7,8,77,10,11,12,13,14,15]

def test679 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node679 : Proves ledger selector679 :=
  PaidTree.accepted (P := test679) (by decide +kernel)

def selector680 : Fin 16 → Fin 99 := ![22,54,1,62,3,61,42,7,8,77,10,11,12,13,14,15]

def test680 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node680 : Proves ledger selector680 :=
  PaidTree.accepted (P := test680) (by decide +kernel)

def selector681 : Fin 16 → Fin 99 := ![0,54,22,62,3,61,42,7,8,77,10,11,12,13,14,15]

def test681 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node681 : Proves ledger selector681 :=
  PaidTree.accepted (P := test681) (by decide +kernel)

def selector682 : Fin 16 → Fin 99 := ![0,54,1,62,3,22,42,7,8,77,10,11,12,13,14,15]

def test682 : PaidTree.Plan ledger 16 :=
  (.endCut face276)

theorem node682 : Proves ledger selector682 :=
  PaidTree.accepted (P := test682) (by decide +kernel)

def selector683 : Fin 16 → Fin 99 := ![0,54,1,62,3,61,42,7,22,77,10,11,12,13,14,15]

def test683 : PaidTree.Plan ledger 16 :=
  (.endCut face312)

theorem node683 : Proves ledger selector683 :=
  PaidTree.accepted (P := test683) (by decide +kernel)

def selector684 : Fin 16 → Fin 99 := ![0,54,1,62,3,61,42,7,8,77,10,11,12,13,14,15]

theorem node684 : Proves ledger selector684 := by
  refine divide (g := {0,2,5,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node680 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node681 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node682 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node683 (by decide +kernel)

def selector685 : Fin 16 → Fin 99 := ![0,54,1,17,3,61,42,7,62,77,10,11,12,13,14,15]

def test685 : PaidTree.Plan ledger 16 :=
  (.endCut face312)

theorem node685 : Proves ledger selector685 :=
  PaidTree.accepted (P := test685) (by decide +kernel)

def selector686 : Fin 16 → Fin 99 := ![0,54,1,17,3,61,42,7,8,77,10,11,12,13,14,15]

theorem node686 : Proves ledger selector686 := by
  refine divide (g := {0,2,3,8}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 62) node678 (by decide +kernel)
  · exact take_child (i := 2) (t := 62) node679 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node684 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node685 (by decide +kernel)

def selector687 : Fin 16 → Fin 99 := ![22,54,1,27,3,61,32,7,8,77,10,11,12,13,14,66]

def test687 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node687 : Proves ledger selector687 :=
  PaidTree.accepted (P := test687) (by decide +kernel)

def selector688 : Fin 16 → Fin 99 := ![0,54,22,27,3,61,32,7,8,77,10,11,12,13,14,66]

def test688 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node688 : Proves ledger selector688 :=
  PaidTree.accepted (P := test688) (by decide +kernel)

def selector689 : Fin 16 → Fin 99 := ![0,54,1,27,3,61,32,7,22,77,10,11,12,13,14,66]

def test689 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node689 : Proves ledger selector689 :=
  PaidTree.accepted (P := test689) (by decide +kernel)

def selector690 : Fin 16 → Fin 99 := ![0,54,1,27,3,22,32,7,8,77,10,11,12,13,14,66]

def test690 : PaidTree.Plan ledger 16 :=
  (.fork r11 6 4 (.endCut face94) (.fork r17 2 13 (.endCut face285) (.endCut face292)))

theorem node690 : Proves ledger selector690 :=
  PaidTree.accepted (P := test690) (by decide +kernel)

def selector691 : Fin 16 → Fin 99 := ![0,54,1,27,3,61,32,7,8,77,10,11,12,13,14,66]

theorem node691 : Proves ledger selector691 := by
  refine divide (g := {0,2,8,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node687 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node688 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node689 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node690 (by decide +kernel)

def selector692 : Fin 16 → Fin 99 := ![81,54,1,17,27,61,32,7,8,77,10,11,12,13,14,66]

def test692 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node692 : Proves ledger selector692 :=
  PaidTree.accepted (P := test692) (by decide +kernel)

def selector693 : Fin 16 → Fin 99 := ![0,54,81,17,27,61,32,7,8,77,10,11,12,13,14,66]

def test693 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node693 : Proves ledger selector693 :=
  PaidTree.accepted (P := test693) (by decide +kernel)

def selector694 : Fin 16 → Fin 99 := ![0,54,1,17,27,61,32,7,81,77,10,11,12,13,14,66]

def test694 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node694 : Proves ledger selector694 :=
  PaidTree.accepted (P := test694) (by decide +kernel)

def selector695 : Fin 16 → Fin 99 := ![0,54,1,17,27,61,32,7,8,77,81,11,12,13,14,66]

def test695 : PaidTree.Plan ledger 16 :=
  (.endCut face296)

theorem node695 : Proves ledger selector695 :=
  PaidTree.accepted (P := test695) (by decide +kernel)

def selector696 : Fin 16 → Fin 99 := ![0,54,1,17,81,61,32,7,8,77,10,11,12,13,14,66]

def test696 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node696 : Proves ledger selector696 :=
  PaidTree.accepted (P := test696) (by decide +kernel)

def selector697 : Fin 16 → Fin 99 := ![0,54,1,17,27,61,81,7,8,77,10,11,12,13,14,66]

def test697 : PaidTree.Plan ledger 16 :=
  (.endCut face298)

theorem node697 : Proves ledger selector697 :=
  PaidTree.accepted (P := test697) (by decide +kernel)

def selector698 : Fin 16 → Fin 99 := ![82,54,1,81,27,61,32,7,8,77,10,11,12,13,14,66]

def test698 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node698 : Proves ledger selector698 :=
  PaidTree.accepted (P := test698) (by decide +kernel)

def selector699 : Fin 16 → Fin 99 := ![0,54,82,81,27,61,32,7,8,77,10,11,12,13,14,66]

def test699 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node699 : Proves ledger selector699 :=
  PaidTree.accepted (P := test699) (by decide +kernel)

def selector700 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,7,82,77,10,11,12,13,14,66]

def test700 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node700 : Proves ledger selector700 :=
  PaidTree.accepted (P := test700) (by decide +kernel)

def selector701 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,7,8,77,82,11,12,13,14,66]

def test701 : PaidTree.Plan ledger 16 :=
  (.endCut face296)

theorem node701 : Proves ledger selector701 :=
  PaidTree.accepted (P := test701) (by decide +kernel)

def selector702 : Fin 16 → Fin 99 := ![0,54,1,81,27,82,32,7,8,77,10,11,12,13,14,66]

def test702 : PaidTree.Plan ledger 16 :=
  (.fork r17 2 13 (.endCut face285) (.endCut face292))

theorem node702 : Proves ledger selector702 :=
  PaidTree.accepted (P := test702) (by decide +kernel)

def selector703 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,82,7,8,77,10,11,12,13,14,66]

def test703 : PaidTree.Plan ledger 16 :=
  (.endCut face298)

theorem node703 : Proves ledger selector703 :=
  PaidTree.accepted (P := test703) (by decide +kernel)

def selector704 : Fin 16 → Fin 99 := ![0,54,1,81,82,61,32,7,8,77,10,11,12,13,14,66]

def test704 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node704 : Proves ledger selector704 :=
  PaidTree.accepted (P := test704) (by decide +kernel)

def selector705 : Fin 16 → Fin 99 := ![33,54,1,81,27,61,32,82,8,77,10,11,12,13,14,66]

def test705 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node705 : Proves ledger selector705 :=
  PaidTree.accepted (P := test705) (by decide +kernel)

def selector706 : Fin 16 → Fin 99 := ![0,54,33,81,27,61,32,82,8,77,10,11,12,13,14,66]

def test706 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node706 : Proves ledger selector706 :=
  PaidTree.accepted (P := test706) (by decide +kernel)

def selector707 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,82,8,77,33,11,12,13,14,66]

def test707 : PaidTree.Plan ledger 16 :=
  (.endCut face296)

theorem node707 : Proves ledger selector707 :=
  PaidTree.accepted (P := test707) (by decide +kernel)

def selector708 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,82,33,77,10,11,12,13,14,66]

def test708 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node708 : Proves ledger selector708 :=
  PaidTree.accepted (P := test708) (by decide +kernel)

def selector709 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,33,82,8,77,10,11,12,13,14,66]

def test709 : PaidTree.Plan ledger 16 :=
  (.endCut face298)

theorem node709 : Proves ledger selector709 :=
  PaidTree.accepted (P := test709) (by decide +kernel)

def selector710 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,82,8,77,10,11,12,13,14,66]

theorem node710 : Proves ledger selector710 := by
  refine divide (g := {0,2,10,8,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node705 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node706 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node707 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node708 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node709 (by decide +kernel)

def selector711 : Fin 16 → Fin 99 := ![0,54,1,81,27,61,32,7,8,77,10,11,12,13,14,66]

theorem node711 : Proves ledger selector711 := by
  refine divide (g := {0,2,8,10,5,6,4,7}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 82) node698 (by decide +kernel)
  · exact take_child (i := 2) (t := 82) node699 (by decide +kernel)
  · exact take_child (i := 8) (t := 82) node700 (by decide +kernel)
  · exact take_child (i := 10) (t := 82) node701 (by decide +kernel)
  · exact take_child (i := 5) (t := 82) node702 (by decide +kernel)
  · exact take_child (i := 6) (t := 82) node703 (by decide +kernel)
  · exact take_child (i := 4) (t := 82) node704 (by decide +kernel)
  · exact take_child (i := 7) (t := 82) node710 (by decide +kernel)

def selector712 : Fin 16 → Fin 99 := ![0,54,1,17,27,61,32,81,8,77,10,11,12,13,14,66]

def test712 : PaidTree.Plan ledger 16 :=
  (.fork r17 2 13 (.endCut face285) (.fork r32 0 15 (.endCut face384) (.endCut face309)))

theorem node712 : Proves ledger selector712 :=
  PaidTree.accepted (P := test712) (by decide +kernel)

def selector713 : Fin 16 → Fin 99 := ![0,54,1,17,27,61,32,7,8,77,10,11,12,13,14,66]

theorem node713 : Proves ledger selector713 := by
  refine divide (g := {0,2,8,10,4,6,3,7}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 81) node692 (by decide +kernel)
  · exact take_child (i := 2) (t := 81) node693 (by decide +kernel)
  · exact take_child (i := 8) (t := 81) node694 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node695 (by decide +kernel)
  · exact take_child (i := 4) (t := 81) node696 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node697 (by decide +kernel)
  · exact take_child (i := 3) (t := 81) node711 (by decide +kernel)
  · exact take_child (i := 7) (t := 81) node712 (by decide +kernel)

def selector714 : Fin 16 → Fin 99 := ![0,54,1,17,3,61,32,7,8,77,10,11,12,13,14,15]

def test714 : PaidTree.Plan ledger 16 :=
  (.fork r12 6 15 (.proved selector686 node686) (.fork r30 2 15 (.endCut face285) (.fork r3 3 4 (.proved selector691 node691) (.proved selector713 node713))))

theorem node714 : Proves ledger selector714 :=
  PaidTree.accepted (P := test714) (by decide +kernel)

def selector715 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,32,7,8,77,10,11,12,13,14,15]

theorem node715 : Proves ledger selector715 := by
  refine divide (g := {0,2,8,3,10,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node659 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node660 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node661 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node672 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node677 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node714 (by decide +kernel)

def selector716 : Fin 16 → Fin 99 := ![62,51,1,17,3,61,77,7,8,75,10,11,12,13,14,15]

def test716 : PaidTree.Plan ledger 16 :=
  (.endCut face313)

theorem node716 : Proves ledger selector716 :=
  PaidTree.accepted (P := test716) (by decide +kernel)

def selector717 : Fin 16 → Fin 99 := ![0,51,62,17,3,61,77,7,8,75,10,11,12,13,14,15]

def test717 : PaidTree.Plan ledger 16 :=
  (.endCut face311)

theorem node717 : Proves ledger selector717 :=
  PaidTree.accepted (P := test717) (by decide +kernel)

def selector718 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,77,7,62,75,10,11,12,13,14,15]

def test718 : PaidTree.Plan ledger 16 :=
  (.fork r39 8 1 (.endCut face127) (.endCut face312))

theorem node718 : Proves ledger selector718 :=
  PaidTree.accepted (P := test718) (by decide +kernel)

def selector719 : Fin 16 → Fin 99 := ![83,51,1,62,3,61,77,7,8,75,10,11,12,13,14,15]

def test719 : PaidTree.Plan ledger 16 :=
  (.endCut face313)

theorem node719 : Proves ledger selector719 :=
  PaidTree.accepted (P := test719) (by decide +kernel)

def selector720 : Fin 16 → Fin 99 := ![0,51,83,62,3,61,77,7,8,75,10,11,12,13,14,15]

def test720 : PaidTree.Plan ledger 16 :=
  (.endCut face311)

theorem node720 : Proves ledger selector720 :=
  PaidTree.accepted (P := test720) (by decide +kernel)

def selector721 : Fin 16 → Fin 99 := ![22,83,1,62,3,61,77,7,8,75,10,11,12,13,14,15]

def test721 : PaidTree.Plan ledger 16 :=
  (.endCut face313)

theorem node721 : Proves ledger selector721 :=
  PaidTree.accepted (P := test721) (by decide +kernel)

def selector722 : Fin 16 → Fin 99 := ![0,83,22,62,3,61,77,7,8,75,10,11,12,13,14,15]

def test722 : PaidTree.Plan ledger 16 :=
  (.endCut face311)

theorem node722 : Proves ledger selector722 :=
  PaidTree.accepted (P := test722) (by decide +kernel)

def selector723 : Fin 16 → Fin 99 := ![0,83,1,62,3,22,77,7,8,75,10,11,12,13,14,15]

def test723 : PaidTree.Plan ledger 16 :=
  (.endCut face276)

theorem node723 : Proves ledger selector723 :=
  PaidTree.accepted (P := test723) (by decide +kernel)

def selector724 : Fin 16 → Fin 99 := ![0,83,1,62,3,61,77,7,22,75,10,11,12,13,14,15]

def test724 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node724 : Proves ledger selector724 :=
  PaidTree.accepted (P := test724) (by decide +kernel)

def selector725 : Fin 16 → Fin 99 := ![0,83,1,62,3,61,77,7,8,75,10,11,12,13,14,15]

theorem node725 : Proves ledger selector725 := by
  refine divide (g := {0,2,5,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node721 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node722 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node723 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node724 (by decide +kernel)

def selector726 : Fin 16 → Fin 99 := ![0,51,1,62,3,83,77,7,8,75,10,11,12,13,14,15]

def test726 : PaidTree.Plan ledger 16 :=
  (.endCut face317)

theorem node726 : Proves ledger selector726 :=
  PaidTree.accepted (P := test726) (by decide +kernel)

def selector727 : Fin 16 → Fin 99 := ![0,51,1,62,3,61,77,7,8,75,10,11,12,13,14,15]

theorem node727 : Proves ledger selector727 := by
  refine divide (g := {0,2,1,5}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 83) node719 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node720 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node725 (by decide +kernel)
  · exact take_child (i := 5) (t := 83) node726 (by decide +kernel)

def selector728 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,77,7,8,75,10,11,12,13,14,15]

theorem node728 : Proves ledger selector728 := by
  refine divide (g := {0,2,8,3}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 62) node716 (by decide +kernel)
  · exact take_child (i := 2) (t := 62) node717 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node718 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node727 (by decide +kernel)

def selector729 : Fin 16 → Fin 99 := ![0,51,1,17,3,61,5,7,8,9,10,11,12,13,14,15]

def test729 : PaidTree.Plan ledger 16 :=
  (.fork r40 5 9 (.proved selector646 node646) (.fork r42 9 6 (.fork r14 3 6 (.proved selector658 node658) (.proved selector715 node715)) (.proved selector728 node728)))

theorem node729 : Proves ledger selector729 :=
  PaidTree.accepted (P := test729) (by decide +kernel)

def selector730 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,8,9,55,11,12,13,14,15]

def test730 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node730 : Proves ledger selector730 :=
  PaidTree.accepted (P := test730) (by decide +kernel)

def selector731 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,55,9,61,11,12,13,14,15]

def test731 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node731 : Proves ledger selector731 :=
  PaidTree.accepted (P := test731) (by decide +kernel)

def selector732 : Fin 16 → Fin 99 := ![55,72,1,17,24,4,5,7,57,9,61,11,12,13,14,15]

def test732 : PaidTree.Plan ledger 16 :=
  (.endCut face319)

theorem node732 : Proves ledger selector732 :=
  PaidTree.accepted (P := test732) (by decide +kernel)

def selector733 : Fin 16 → Fin 99 := ![55,72,1,17,24,4,5,7,8,9,57,11,12,13,14,15]

def test733 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node733 : Proves ledger selector733 :=
  PaidTree.accepted (P := test733) (by decide +kernel)

def selector734 : Fin 16 → Fin 99 := ![55,72,57,17,24,4,5,7,8,9,61,11,12,13,14,15]

def test734 : PaidTree.Plan ledger 16 :=
  (.endCut face321)

theorem node734 : Proves ledger selector734 :=
  PaidTree.accepted (P := test734) (by decide +kernel)

def selector735 : Fin 16 → Fin 99 := ![55,72,1,17,24,4,5,7,8,9,61,11,12,13,14,15]

theorem node735 : Proves ledger selector735 := by
  refine divide (g := {8,10,2}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 57) node732 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node733 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node734 (by decide +kernel)

def selector736 : Fin 16 → Fin 99 := ![55,51,1,17,24,4,5,7,8,9,61,11,12,13,14,15]

def test736 : PaidTree.Plan ledger 16 :=
  (.fork r27 4 1 (.endCut face318) (.proved selector735 node735))

theorem node736 : Proves ledger selector736 :=
  PaidTree.accepted (P := test736) (by decide +kernel)

def selector737 : Fin 16 → Fin 99 := ![0,51,55,17,24,4,5,7,8,9,61,11,12,13,14,15]

def test737 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node737 : Proves ledger selector737 :=
  PaidTree.accepted (P := test737) (by decide +kernel)

def selector738 : Fin 16 → Fin 99 := ![22,55,62,17,24,4,5,7,8,9,61,11,12,13,14,15]

def test738 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node738 : Proves ledger selector738 :=
  PaidTree.accepted (P := test738) (by decide +kernel)

def selector739 : Fin 16 → Fin 99 := ![22,55,1,17,62,4,5,7,8,9,61,11,12,13,14,15]

def test739 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node739 : Proves ledger selector739 :=
  PaidTree.accepted (P := test739) (by decide +kernel)

def selector740 : Fin 16 → Fin 99 := ![22,55,1,17,24,4,5,7,62,9,61,11,12,13,14,15]

def test740 : PaidTree.Plan ledger 16 :=
  (.fork r5 0 15 (.endCut face319) (.endCut face117))

theorem node740 : Proves ledger selector740 :=
  PaidTree.accepted (P := test740) (by decide +kernel)

def selector741 : Fin 16 → Fin 99 := ![22,55,1,17,24,4,5,7,8,9,61,11,12,13,14,15]

theorem node741 : Proves ledger selector741 := by
  refine divide (g := {2,4,8}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 62) node738 (by decide +kernel)
  · exact take_child (i := 4) (t := 62) node739 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node740 (by decide +kernel)

def selector742 : Fin 16 → Fin 99 := ![0,55,22,17,24,4,5,7,8,9,61,11,12,13,14,15]

def test742 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node742 : Proves ledger selector742 :=
  PaidTree.accepted (P := test742) (by decide +kernel)

def selector743 : Fin 16 → Fin 99 := ![0,55,1,17,24,4,5,7,8,9,22,11,12,13,14,15]

def test743 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node743 : Proves ledger selector743 :=
  PaidTree.accepted (P := test743) (by decide +kernel)

def selector744 : Fin 16 → Fin 99 := ![0,55,1,17,24,4,5,7,22,9,61,11,12,13,14,15]

def test744 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face175) (.endCut face117))

theorem node744 : Proves ledger selector744 :=
  PaidTree.accepted (P := test744) (by decide +kernel)

def selector745 : Fin 16 → Fin 99 := ![0,55,1,17,24,4,5,7,8,9,61,11,12,13,14,15]

theorem node745 : Proves ledger selector745 := by
  refine divide (g := {0,2,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node741 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node742 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node743 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node744 (by decide +kernel)

def selector746 : Fin 16 → Fin 99 := ![22,51,62,17,24,4,5,7,8,55,61,11,12,13,14,15]

def test746 : PaidTree.Plan ledger 16 :=
  (.endCut face323)

theorem node746 : Proves ledger selector746 :=
  PaidTree.accepted (P := test746) (by decide +kernel)

def selector747 : Fin 16 → Fin 99 := ![22,51,1,17,62,4,5,7,8,55,61,11,12,13,14,15]

def test747 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node747 : Proves ledger selector747 :=
  PaidTree.accepted (P := test747) (by decide +kernel)

def selector748 : Fin 16 → Fin 99 := ![22,51,1,17,24,4,5,7,62,55,61,11,12,13,14,15]

def test748 : PaidTree.Plan ledger 16 :=
  (.fork r5 0 15 (.endCut face324) (.endCut face117))

theorem node748 : Proves ledger selector748 :=
  PaidTree.accepted (P := test748) (by decide +kernel)

def selector749 : Fin 16 → Fin 99 := ![22,51,1,17,24,4,5,7,8,55,61,11,12,13,14,15]

theorem node749 : Proves ledger selector749 := by
  refine divide (g := {2,4,8}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 62) node746 (by decide +kernel)
  · exact take_child (i := 4) (t := 62) node747 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node748 (by decide +kernel)

def selector750 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,8,55,22,11,12,13,14,15]

def test750 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node750 : Proves ledger selector750 :=
  PaidTree.accepted (P := test750) (by decide +kernel)

def selector751 : Fin 16 → Fin 99 := ![0,51,22,17,24,4,5,7,8,55,61,11,12,13,14,15]

def test751 : PaidTree.Plan ledger 16 :=
  (.fork r5 2 15 (.endCut face179) (.endCut face236))

theorem node751 : Proves ledger selector751 :=
  PaidTree.accepted (P := test751) (by decide +kernel)

def selector752 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,22,55,61,11,12,13,14,15]

def test752 : PaidTree.Plan ledger 16 :=
  (.fork r22 8 1 (.endCut face175) (.fork r5 8 15 (.endCut face175) (.endCut face117)))

theorem node752 : Proves ledger selector752 :=
  PaidTree.accepted (P := test752) (by decide +kernel)

def selector753 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,8,55,61,11,12,13,14,15]

theorem node753 : Proves ledger selector753 := by
  refine divide (g := {0,10,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node749 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node750 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node751 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node752 (by decide +kernel)

def selector754 : Fin 16 → Fin 99 := ![0,51,1,17,24,4,5,7,8,9,61,11,12,13,14,15]

theorem node754 : Proves ledger selector754 := by
  refine divide (g := {10,8,0,2,1,9}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 55) node730 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node731 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node736 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node737 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node745 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node753 (by decide +kernel)

def selector755 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,8,9,55,11,12,13,14,15]

def test755 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node755 : Proves ledger selector755 :=
  PaidTree.accepted (P := test755) (by decide +kernel)

def selector756 : Fin 16 → Fin 99 := ![55,51,1,17,3,19,5,7,8,9,61,11,12,13,14,15]

def test756 : PaidTree.Plan ledger 16 :=
  (.endCut face325)

theorem node756 : Proves ledger selector756 :=
  PaidTree.accepted (P := test756) (by decide +kernel)

def selector757 : Fin 16 → Fin 99 := ![55,51,1,17,3,24,5,7,8,9,19,11,12,13,14,15]

def test757 : PaidTree.Plan ledger 16 :=
  (.endCut face326)

theorem node757 : Proves ledger selector757 :=
  PaidTree.accepted (P := test757) (by decide +kernel)

def selector758 : Fin 16 → Fin 99 := ![55,51,19,17,3,24,5,7,8,9,61,11,12,13,14,15]

def test758 : PaidTree.Plan ledger 16 :=
  (.endCut face340)

theorem node758 : Proves ledger selector758 :=
  PaidTree.accepted (P := test758) (by decide +kernel)

def selector759 : Fin 16 → Fin 99 := ![55,51,1,17,3,24,5,7,19,9,61,11,12,13,14,15]

def test759 : PaidTree.Plan ledger 16 :=
  (.endCut face339)

theorem node759 : Proves ledger selector759 :=
  PaidTree.accepted (P := test759) (by decide +kernel)

def selector760 : Fin 16 → Fin 99 := ![55,51,1,17,3,24,5,7,8,9,61,11,12,13,14,15]

theorem node760 : Proves ledger selector760 := by
  refine divide (g := {5,10,2,8}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node756 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node757 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node758 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node759 (by decide +kernel)

def selector761 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,55,9,61,11,12,13,14,15]

def test761 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node761 : Proves ledger selector761 :=
  PaidTree.accepted (P := test761) (by decide +kernel)

def selector762 : Fin 16 → Fin 99 := ![0,51,55,17,3,24,5,7,8,9,61,11,12,13,14,15]

def test762 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node762 : Proves ledger selector762 :=
  PaidTree.accepted (P := test762) (by decide +kernel)

def selector763 : Fin 16 → Fin 99 := ![22,55,1,17,3,24,5,7,8,9,61,11,12,13,14,15]

def test763 : PaidTree.Plan ledger 16 :=
  (.fork r10 5 15 (.endCut face111) (.endCut face330))

theorem node763 : Proves ledger selector763 :=
  PaidTree.accepted (P := test763) (by decide +kernel)

def selector764 : Fin 16 → Fin 99 := ![0,55,1,17,3,24,5,7,8,9,22,11,12,13,14,15]

def test764 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node764 : Proves ledger selector764 :=
  PaidTree.accepted (P := test764) (by decide +kernel)

def selector765 : Fin 16 → Fin 99 := ![0,55,22,17,3,24,5,7,8,9,61,11,12,13,14,15]

def test765 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node765 : Proves ledger selector765 :=
  PaidTree.accepted (P := test765) (by decide +kernel)

def selector766 : Fin 16 → Fin 99 := ![0,55,1,17,3,24,5,7,22,9,61,11,12,13,14,15]

def test766 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face83) (.endCut face333))

theorem node766 : Proves ledger selector766 :=
  PaidTree.accepted (P := test766) (by decide +kernel)

def selector767 : Fin 16 → Fin 99 := ![0,55,1,17,3,24,5,7,8,9,61,11,12,13,14,15]

theorem node767 : Proves ledger selector767 := by
  refine divide (g := {0,10,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node763 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node764 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node765 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node766 (by decide +kernel)

def selector768 : Fin 16 → Fin 99 := ![34,51,19,17,3,24,5,7,8,55,61,11,12,13,14,15]

def test768 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node768 : Proves ledger selector768 :=
  PaidTree.accepted (P := test768) (by decide +kernel)

def selector769 : Fin 16 → Fin 99 := ![34,51,1,17,3,19,5,7,8,55,61,11,12,13,14,15]

def test769 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node769 : Proves ledger selector769 :=
  PaidTree.accepted (P := test769) (by decide +kernel)

def selector770 : Fin 16 → Fin 99 := ![34,51,1,17,3,24,5,7,8,55,19,11,12,13,14,15]

def test770 : PaidTree.Plan ledger 16 :=
  (.endCut face335)

theorem node770 : Proves ledger selector770 :=
  PaidTree.accepted (P := test770) (by decide +kernel)

def selector771 : Fin 16 → Fin 99 := ![34,51,1,17,3,24,5,7,19,55,61,11,12,13,14,15]

def test771 : PaidTree.Plan ledger 16 :=
  (.endCut face339)

theorem node771 : Proves ledger selector771 :=
  PaidTree.accepted (P := test771) (by decide +kernel)

def selector772 : Fin 16 → Fin 99 := ![34,51,1,17,3,24,5,7,8,55,61,11,12,13,14,15]

theorem node772 : Proves ledger selector772 := by
  refine divide (g := {2,5,10,8}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 19) node768 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node769 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node770 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node771 (by decide +kernel)

def selector773 : Fin 16 → Fin 99 := ![22,51,1,17,3,24,5,7,8,55,61,11,12,13,14,15]

def test773 : PaidTree.Plan ledger 16 :=
  (.fork r5 0 15 (.proved selector772 node772) (.endCut face334))

theorem node773 : Proves ledger selector773 :=
  PaidTree.accepted (P := test773) (by decide +kernel)

def selector774 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,8,55,22,11,12,13,14,15]

def test774 : PaidTree.Plan ledger 16 :=
  (.endCut face335)

theorem node774 : Proves ledger selector774 :=
  PaidTree.accepted (P := test774) (by decide +kernel)

def selector775 : Fin 16 → Fin 99 := ![0,51,22,17,3,24,5,7,8,55,61,11,12,13,14,15]

def test775 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node775 : Proves ledger selector775 :=
  PaidTree.accepted (P := test775) (by decide +kernel)

def selector776 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,22,55,61,11,12,13,14,15]

def test776 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face83) (.endCut face286))

theorem node776 : Proves ledger selector776 :=
  PaidTree.accepted (P := test776) (by decide +kernel)

def selector777 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,8,55,61,11,12,13,14,15]

theorem node777 : Proves ledger selector777 := by
  refine divide (g := {0,10,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node773 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node774 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node775 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node776 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
