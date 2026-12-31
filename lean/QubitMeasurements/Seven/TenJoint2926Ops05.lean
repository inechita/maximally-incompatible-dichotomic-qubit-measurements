import QubitMeasurements.Seven.TenJoint2926Ops04

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector652 : Fin 16 → Fin 121 := ![105,1,85,2,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node652 : Proves ledger selector652 := by
  refine divide (g := {6,3,10}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 17) node649 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node650 (by decide +kernel)
  · exact take_child (i := 10) (t := 17) node651 (by decide +kernel)

def selector653 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,5,85,7,8,9,11,12,13,14,15]

def test653 : PaidTree.Plan ledger 16 :=
  (.endCut face250)

theorem node653 : Proves ledger selector653 :=
  PaidTree.accepted (P := test653) (by decide +kernel)

def selector654 : Fin 16 → Fin 121 := ![105,1,30,85,3,16,5,6,7,8,106,11,12,13,14,15]

def test654 : PaidTree.Plan ledger 16 :=
  (.endCut face259)

theorem node654 : Proves ledger selector654 :=
  PaidTree.accepted (P := test654) (by decide +kernel)

def selector655 : Fin 16 → Fin 121 := ![105,1,30,85,3,16,5,106,7,8,9,11,12,13,14,15]

def test655 : PaidTree.Plan ledger 16 :=
  (.endCut face260)

theorem node655 : Proves ledger selector655 :=
  PaidTree.accepted (P := test655) (by decide +kernel)

def selector656 : Fin 16 → Fin 121 := ![106,1,30,85,3,16,5,6,7,8,9,11,12,13,14,15]

def test656 : PaidTree.Plan ledger 16 :=
  (.endCut face261)

theorem node656 : Proves ledger selector656 :=
  PaidTree.accepted (P := test656) (by decide +kernel)

def selector657 : Fin 16 → Fin 121 := ![105,1,106,85,3,16,5,6,7,8,9,11,12,13,14,15]

def test657 : PaidTree.Plan ledger 16 :=
  (.endCut face257)

theorem node657 : Proves ledger selector657 :=
  PaidTree.accepted (P := test657) (by decide +kernel)

def selector658 : Fin 16 → Fin 121 := ![105,1,30,85,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node658 : Proves ledger selector658 := by
  refine divide (g := {10,7,0,2}) (t := 106) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 106) node654 (by decide +kernel)
  · exact take_child (i := 7) (t := 106) node655 (by decide +kernel)
  · exact take_child (i := 0) (t := 106) node656 (by decide +kernel)
  · exact take_child (i := 2) (t := 106) node657 (by decide +kernel)

def selector659 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node659 : Proves ledger selector659 := by
  refine divide (g := {6,2,7,3}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 85) node648 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node652 (by decide +kernel)
  · exact take_child (i := 7) (t := 85) node653 (by decide +kernel)
  · exact take_child (i := 3) (t := 85) node658 (by decide +kernel)

def selector660 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node660 : Proves ledger selector660 := by
  refine divide (g := {3,6,0}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 105) node634 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node642 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node659 (by decide +kernel)

def selector661 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node661 : Proves ledger selector661 := by
  refine divide (g := {6,3,0}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 66) node569 (by decide +kernel)
  · exact take_child (i := 3) (t := 66) node623 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node660 (by decide +kernel)

def selector662 : Fin 16 → Fin 121 := ![0,1,30,2,85,4,103,6,7,8,9,11,12,13,14,15]

def test662 : PaidTree.Plan ledger 16 :=
  (.fork r82 4 3 (.endCut face29) (.endCut face263))

theorem node662 : Proves ledger selector662 :=
  PaidTree.accepted (P := test662) (by decide +kernel)

def selector663 : Fin 16 → Fin 121 := ![0,1,30,2,85,4,17,103,7,8,9,11,12,13,14,15]

def test663 : PaidTree.Plan ledger 16 :=
  (.fork r83 3 4 (.endCut face264) (.endCut face222))

theorem node663 : Proves ledger selector663 :=
  PaidTree.accepted (P := test663) (by decide +kernel)

def selector664 : Fin 16 → Fin 121 := ![72,1,103,2,85,116,17,6,7,8,9,11,12,13,14,15]

def test664 : PaidTree.Plan ledger 16 :=
  (.endCut face254)

theorem node664 : Proves ledger selector664 :=
  PaidTree.accepted (P := test664) (by decide +kernel)

def selector665 : Fin 16 → Fin 121 := ![0,1,103,2,85,116,72,6,7,8,9,11,12,13,14,15]

def test665 : PaidTree.Plan ledger 16 :=
  (.endCut face265)

theorem node665 : Proves ledger selector665 :=
  PaidTree.accepted (P := test665) (by decide +kernel)

def selector666 : Fin 16 → Fin 121 := ![0,1,103,2,72,116,17,6,7,8,9,11,12,13,14,15]

def test666 : PaidTree.Plan ledger 16 :=
  (.endCut face266)

theorem node666 : Proves ledger selector666 :=
  PaidTree.accepted (P := test666) (by decide +kernel)

def selector667 : Fin 16 → Fin 121 := ![0,72,103,2,85,116,17,6,7,8,9,11,12,13,14,15]

def test667 : PaidTree.Plan ledger 16 :=
  (.endCut face267)

theorem node667 : Proves ledger selector667 :=
  PaidTree.accepted (P := test667) (by decide +kernel)

def selector668 : Fin 16 → Fin 121 := ![0,1,103,2,85,116,17,6,7,8,9,11,12,13,14,15]

theorem node668 : Proves ledger selector668 := by
  refine divide (g := {0,6,4,1}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 72) node664 (by decide +kernel)
  · exact take_child (i := 6) (t := 72) node665 (by decide +kernel)
  · exact take_child (i := 4) (t := 72) node666 (by decide +kernel)
  · exact take_child (i := 1) (t := 72) node667 (by decide +kernel)

def selector669 : Fin 16 → Fin 121 := ![0,1,103,2,85,4,17,6,7,8,9,11,12,13,14,15]

def test669 : PaidTree.Plan ledger 16 :=
  (.fork r85 5 4 (.proved selector668 node668) (.fork r5 6 5 (.endCut face268) (.fork r84 4 3 (.endCut face269) (.endCut face272))))

theorem node669 : Proves ledger selector669 :=
  PaidTree.accepted (P := test669) (by decide +kernel)

def selector670 : Fin 16 → Fin 121 := ![0,103,30,2,85,4,17,6,7,8,9,11,12,13,14,15]

def test670 : PaidTree.Plan ledger 16 :=
  (.endCut face267)

theorem node670 : Proves ledger selector670 :=
  PaidTree.accepted (P := test670) (by decide +kernel)

def selector671 : Fin 16 → Fin 121 := ![0,1,30,2,85,4,17,6,7,8,9,11,12,13,14,15]

theorem node671 : Proves ledger selector671 := by
  refine divide (g := {6,7,2,1}) (t := 103) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 103) node662 (by decide +kernel)
  · exact take_child (i := 7) (t := 103) node663 (by decide +kernel)
  · exact take_child (i := 2) (t := 103) node669 (by decide +kernel)
  · exact take_child (i := 1) (t := 103) node670 (by decide +kernel)

def selector672 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,85,7,8,9,11,12,13,14,15]

def test672 : PaidTree.Plan ledger 16 :=
  (.fork r83 3 7 (.endCut face264) (.endCut face222))

theorem node672 : Proves ledger selector672 :=
  PaidTree.accepted (P := test672) (by decide +kernel)

def selector673 : Fin 16 → Fin 121 := ![34,1,85,115,16,116,17,6,7,8,9,11,12,13,14,15]

def test673 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node673 : Proves ledger selector673 :=
  PaidTree.accepted (P := test673) (by decide +kernel)

def selector674 : Fin 16 → Fin 121 := ![0,1,85,115,16,116,17,6,7,8,34,11,12,13,14,15]

def test674 : PaidTree.Plan ledger 16 :=
  (.endCut face271)

theorem node674 : Proves ledger selector674 :=
  PaidTree.accepted (P := test674) (by decide +kernel)

def selector675 : Fin 16 → Fin 121 := ![0,34,85,115,16,116,17,6,7,8,9,11,12,13,14,15]

def test675 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node675 : Proves ledger selector675 :=
  PaidTree.accepted (P := test675) (by decide +kernel)

def selector676 : Fin 16 → Fin 121 := ![0,1,34,115,16,116,17,6,7,8,9,11,12,13,14,15]

def test676 : PaidTree.Plan ledger 16 :=
  (.endCut face266)

theorem node676 : Proves ledger selector676 :=
  PaidTree.accepted (P := test676) (by decide +kernel)

def selector677 : Fin 16 → Fin 121 := ![91,1,85,115,16,116,17,6,34,8,9,11,12,13,14,15]

def test677 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node677 : Proves ledger selector677 :=
  PaidTree.accepted (P := test677) (by decide +kernel)

def selector678 : Fin 16 → Fin 121 := ![0,91,85,115,16,116,17,6,34,8,9,11,12,13,14,15]

def test678 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node678 : Proves ledger selector678 :=
  PaidTree.accepted (P := test678) (by decide +kernel)

def selector679 : Fin 16 → Fin 121 := ![0,1,91,115,16,116,17,6,34,8,9,11,12,13,14,15]

def test679 : PaidTree.Plan ledger 16 :=
  (.endCut face266)

theorem node679 : Proves ledger selector679 :=
  PaidTree.accepted (P := test679) (by decide +kernel)

def selector680 : Fin 16 → Fin 121 := ![0,1,85,115,16,116,17,6,34,8,9,11,12,13,14,15]

theorem node680 : Proves ledger selector680 := by
  refine divide (g := {0,1,2}) (t := 91) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 91) node677 (by decide +kernel)
  · exact take_child (i := 1) (t := 91) node678 (by decide +kernel)
  · exact take_child (i := 2) (t := 91) node679 (by decide +kernel)

def selector681 : Fin 16 → Fin 121 := ![0,1,85,115,16,116,17,6,7,8,9,11,12,13,14,15]

theorem node681 : Proves ledger selector681 := by
  refine divide (g := {0,10,1,2,8}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 34) node673 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node674 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node675 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node676 (by decide +kernel)
  · exact take_child (i := 8) (t := 34) node680 (by decide +kernel)

def selector682 : Fin 16 → Fin 121 := ![94,1,115,2,16,4,17,6,7,8,9,11,12,13,14,15]

def test682 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node682 : Proves ledger selector682 :=
  PaidTree.accepted (P := test682) (by decide +kernel)

def selector683 : Fin 16 → Fin 121 := ![0,94,115,2,16,4,17,6,7,8,9,11,12,13,14,15]

def test683 : PaidTree.Plan ledger 16 :=
  (.endCut face274)

theorem node683 : Proves ledger selector683 :=
  PaidTree.accepted (P := test683) (by decide +kernel)

def selector684 : Fin 16 → Fin 121 := ![0,1,94,2,16,4,17,6,7,8,9,11,12,13,14,15]

def test684 : PaidTree.Plan ledger 16 :=
  (.fork r7 5 4 (.endCut face41) (.fork r5 6 5 (.endCut face268) (.endCut face41)))

theorem node684 : Proves ledger selector684 :=
  PaidTree.accepted (P := test684) (by decide +kernel)

def selector685 : Fin 16 → Fin 121 := ![0,1,115,2,16,4,17,6,7,8,9,11,12,13,14,15]

theorem node685 : Proves ledger selector685 := by
  refine divide (g := {0,1,2}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 94) node682 (by decide +kernel)
  · exact take_child (i := 1) (t := 94) node683 (by decide +kernel)
  · exact take_child (i := 2) (t := 94) node684 (by decide +kernel)

def selector686 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,17,6,7,8,9,11,12,13,14,15]

def test686 : PaidTree.Plan ledger 16 :=
  (.fork r83 3 2 (.fork r85 5 2 (.proved selector681 node681) (.fork r86 5 3 (.endCut face266) (.endCut face272))) (.proved selector685 node685))

theorem node686 : Proves ledger selector686 :=
  PaidTree.accepted (P := test686) (by decide +kernel)

def selector687 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,6,7,8,9,11,12,13,14,15]

theorem node687 : Proves ledger selector687 := by
  refine divide (g := {4,7,2}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 85) node671 (by decide +kernel)
  · exact take_child (i := 7) (t := 85) node672 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node686 (by decide +kernel)

def selector688 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,40,91,62,8,9,11,12,13,14,15]

def test688 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node688 : Proves ledger selector688 :=
  PaidTree.accepted (P := test688) (by decide +kernel)

def selector689 : Fin 16 → Fin 121 := ![91,1,30,17,16,4,40,6,62,8,9,11,12,13,14,15]

def test689 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node689 : Proves ledger selector689 :=
  PaidTree.accepted (P := test689) (by decide +kernel)

def selector690 : Fin 16 → Fin 121 := ![0,1,91,17,16,4,40,6,62,8,9,11,12,13,14,15]

def test690 : PaidTree.Plan ledger 16 :=
  (.endCut face277)

theorem node690 : Proves ledger selector690 :=
  PaidTree.accepted (P := test690) (by decide +kernel)

def selector691 : Fin 16 → Fin 121 := ![0,1,30,103,91,4,40,6,62,8,9,11,12,13,14,15]

def test691 : PaidTree.Plan ledger 16 :=
  (.endCut face278)

theorem node691 : Proves ledger selector691 :=
  PaidTree.accepted (P := test691) (by decide +kernel)

def selector692 : Fin 16 → Fin 121 := ![0,1,30,17,91,4,40,103,62,8,9,11,12,13,14,15]

def test692 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node692 : Proves ledger selector692 :=
  PaidTree.accepted (P := test692) (by decide +kernel)

def selector693 : Fin 16 → Fin 121 := ![0,1,103,17,91,4,40,6,62,8,9,11,12,13,14,15]

def test693 : PaidTree.Plan ledger 16 :=
  (.endCut face277)

theorem node693 : Proves ledger selector693 :=
  PaidTree.accepted (P := test693) (by decide +kernel)

def selector694 : Fin 16 → Fin 121 := ![0,103,30,17,91,4,40,6,62,8,9,11,12,13,14,15]

def test694 : PaidTree.Plan ledger 16 :=
  (.endCut face279)

theorem node694 : Proves ledger selector694 :=
  PaidTree.accepted (P := test694) (by decide +kernel)

def selector695 : Fin 16 → Fin 121 := ![0,1,30,17,91,4,40,6,62,8,9,11,12,13,14,15]

theorem node695 : Proves ledger selector695 := by
  refine divide (g := {3,7,2,1}) (t := 103) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 103) node691 (by decide +kernel)
  · exact take_child (i := 7) (t := 103) node692 (by decide +kernel)
  · exact take_child (i := 2) (t := 103) node693 (by decide +kernel)
  · exact take_child (i := 1) (t := 103) node694 (by decide +kernel)

def selector696 : Fin 16 → Fin 121 := ![0,91,30,17,16,4,40,6,62,8,9,11,12,13,14,15]

def test696 : PaidTree.Plan ledger 16 :=
  (.endCut face279)

theorem node696 : Proves ledger selector696 :=
  PaidTree.accepted (P := test696) (by decide +kernel)

def selector697 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,40,6,62,8,9,11,12,13,14,15]

theorem node697 : Proves ledger selector697 := by
  refine divide (g := {7,0,2,4,1}) (t := 91) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 91) node688 (by decide +kernel)
  · exact take_child (i := 0) (t := 91) node689 (by decide +kernel)
  · exact take_child (i := 2) (t := 91) node690 (by decide +kernel)
  · exact take_child (i := 4) (t := 91) node695 (by decide +kernel)
  · exact take_child (i := 1) (t := 91) node696 (by decide +kernel)

def selector698 : Fin 16 → Fin 121 := ![0,1,30,17,40,4,5,31,62,8,9,11,12,13,14,15]

def test698 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node698 : Proves ledger selector698 :=
  PaidTree.accepted (P := test698) (by decide +kernel)

def selector699 : Fin 16 → Fin 121 := ![0,1,30,31,40,4,5,6,62,8,9,11,12,13,14,15]

def test699 : PaidTree.Plan ledger 16 :=
  (.endCut face278)

theorem node699 : Proves ledger selector699 :=
  PaidTree.accepted (P := test699) (by decide +kernel)

def selector700 : Fin 16 → Fin 121 := ![31,1,30,17,40,4,5,6,62,8,9,11,12,13,14,15]

def test700 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node700 : Proves ledger selector700 :=
  PaidTree.accepted (P := test700) (by decide +kernel)

def selector701 : Fin 16 → Fin 121 := ![0,1,31,17,40,4,5,6,62,8,9,11,12,13,14,15]

def test701 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node701 : Proves ledger selector701 :=
  PaidTree.accepted (P := test701) (by decide +kernel)

def selector702 : Fin 16 → Fin 121 := ![0,31,30,17,40,4,5,6,62,8,9,11,12,13,14,15]

def test702 : PaidTree.Plan ledger 16 :=
  (.endCut face281)

theorem node702 : Proves ledger selector702 :=
  PaidTree.accepted (P := test702) (by decide +kernel)

def selector703 : Fin 16 → Fin 121 := ![0,1,30,17,40,4,5,6,62,8,9,11,12,13,14,15]

theorem node703 : Proves ledger selector703 := by
  refine divide (g := {7,3,0,2,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node698 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node699 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node700 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node701 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node702 (by decide +kernel)

def selector704 : Fin 16 → Fin 121 := ![0,1,30,62,34,4,5,6,7,8,9,11,12,13,14,15]

def test704 : PaidTree.Plan ledger 16 :=
  (.endCut face278)

theorem node704 : Proves ledger selector704 :=
  PaidTree.accepted (P := test704) (by decide +kernel)

def selector705 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,6,7,8,34,11,12,13,14,15]

def test705 : PaidTree.Plan ledger 16 :=
  (.endCut face282)

theorem node705 : Proves ledger selector705 :=
  PaidTree.accepted (P := test705) (by decide +kernel)

def selector706 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,34,7,8,9,11,12,13,14,15]

def test706 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node706 : Proves ledger selector706 :=
  PaidTree.accepted (P := test706) (by decide +kernel)

def selector707 : Fin 16 → Fin 121 := ![34,1,30,62,16,4,5,6,7,8,9,11,12,13,14,15]

def test707 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node707 : Proves ledger selector707 :=
  PaidTree.accepted (P := test707) (by decide +kernel)

def selector708 : Fin 16 → Fin 121 := ![0,1,34,62,16,4,5,6,7,8,9,11,12,13,14,15]

def test708 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node708 : Proves ledger selector708 :=
  PaidTree.accepted (P := test708) (by decide +kernel)

def selector709 : Fin 16 → Fin 121 := ![0,34,30,62,16,4,5,6,7,8,9,11,12,13,14,15]

def test709 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node709 : Proves ledger selector709 :=
  PaidTree.accepted (P := test709) (by decide +kernel)

def selector710 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,31,34,8,9,11,12,13,14,15]

def test710 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node710 : Proves ledger selector710 :=
  PaidTree.accepted (P := test710) (by decide +kernel)

def selector711 : Fin 16 → Fin 121 := ![0,1,30,62,31,4,5,6,34,8,9,11,12,13,14,15]

def test711 : PaidTree.Plan ledger 16 :=
  (.endCut face278)

theorem node711 : Proves ledger selector711 :=
  PaidTree.accepted (P := test711) (by decide +kernel)

def selector712 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,6,34,8,31,11,12,13,14,15]

def test712 : PaidTree.Plan ledger 16 :=
  (.endCut face282)

theorem node712 : Proves ledger selector712 :=
  PaidTree.accepted (P := test712) (by decide +kernel)

def selector713 : Fin 16 → Fin 121 := ![31,1,30,62,16,4,5,6,34,8,9,11,12,13,14,15]

def test713 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node713 : Proves ledger selector713 :=
  PaidTree.accepted (P := test713) (by decide +kernel)

def selector714 : Fin 16 → Fin 121 := ![0,1,31,62,16,4,5,6,34,8,9,11,12,13,14,15]

def test714 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node714 : Proves ledger selector714 :=
  PaidTree.accepted (P := test714) (by decide +kernel)

def selector715 : Fin 16 → Fin 121 := ![0,31,30,62,16,4,5,6,34,8,9,11,12,13,14,15]

def test715 : PaidTree.Plan ledger 16 :=
  (.fork r87 3 1 (.endCut face47) (.endCut face52))

theorem node715 : Proves ledger selector715 :=
  PaidTree.accepted (P := test715) (by decide +kernel)

def selector716 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,6,34,8,9,11,12,13,14,15]

theorem node716 : Proves ledger selector716 := by
  refine divide (g := {7,4,10,0,2,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node710 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node711 (by decide +kernel)
  · exact take_child (i := 10) (t := 31) node712 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node713 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node714 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node715 (by decide +kernel)

def selector717 : Fin 16 → Fin 121 := ![0,1,30,62,16,4,5,6,7,8,9,11,12,13,14,15]

theorem node717 : Proves ledger selector717 := by
  refine divide (g := {4,10,7,0,2,1,8}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 34) node704 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node705 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node706 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node707 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node708 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node709 (by decide +kernel)
  · exact take_child (i := 8) (t := 34) node716 (by decide +kernel)

def selector718 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,5,6,7,8,9,11,12,13,14,15]

def test718 : PaidTree.Plan ledger 16 :=
  (.fork r34 8 3 (.fork r13 6 4 (.proved selector697 node697) (.proved selector703 node703)) (.proved selector717 node717))

theorem node718 : Proves ledger selector718 :=
  PaidTree.accepted (P := test718) (by decide +kernel)

def selector719 : Fin 16 → Fin 121 := ![0,1,30,61,16,4,5,6,7,8,71,11,12,13,14,15]

def test719 : PaidTree.Plan ledger 16 :=
  (.fork r77 10 1 (.endCut face46) (.fork r74 10 8 (.endCut face46) (.endCut face153)))

theorem node719 : Proves ledger selector719 :=
  PaidTree.accepted (P := test719) (by decide +kernel)

def selector720 : Fin 16 → Fin 121 := ![71,1,30,61,16,4,5,6,7,8,17,11,12,13,14,15]

def test720 : PaidTree.Plan ledger 16 :=
  (.fork r73 1 0 (.endCut face286) (.endCut face283))

theorem node720 : Proves ledger selector720 :=
  PaidTree.accepted (P := test720) (by decide +kernel)

def selector721 : Fin 16 → Fin 121 := ![0,1,30,61,16,4,5,71,7,8,17,11,12,13,14,15]

def test721 : PaidTree.Plan ledger 16 :=
  (.fork r77 7 1 (.endCut face287) (.endCut face288))

theorem node721 : Proves ledger selector721 :=
  PaidTree.accepted (P := test721) (by decide +kernel)

def selector722 : Fin 16 → Fin 121 := ![91,1,31,85,16,4,5,6,7,8,17,11,12,13,14,15]

def test722 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node722 : Proves ledger selector722 :=
  PaidTree.accepted (P := test722) (by decide +kernel)

def selector723 : Fin 16 → Fin 121 := ![0,91,31,85,16,4,5,6,7,8,17,11,12,13,14,15]

def test723 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node723 : Proves ledger selector723 :=
  PaidTree.accepted (P := test723) (by decide +kernel)

def selector724 : Fin 16 → Fin 121 := ![0,1,31,91,16,4,5,6,7,8,17,11,12,13,14,15]

def test724 : PaidTree.Plan ledger 16 :=
  (.endCut face290)

theorem node724 : Proves ledger selector724 :=
  PaidTree.accepted (P := test724) (by decide +kernel)

def selector725 : Fin 16 → Fin 121 := ![0,1,31,85,16,4,5,6,7,8,17,11,12,13,14,15]

theorem node725 : Proves ledger selector725 := by
  refine divide (g := {0,1,3}) (t := 91) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 91) node722 (by decide +kernel)
  · exact take_child (i := 1) (t := 91) node723 (by decide +kernel)
  · exact take_child (i := 3) (t := 91) node724 (by decide +kernel)

def selector726 : Fin 16 → Fin 121 := ![0,1,71,61,16,4,5,6,7,8,17,11,12,13,14,15]

def test726 : PaidTree.Plan ledger 16 :=
  (.fork r88 7 3 (.fork r77 2 1 (.endCut face287) (.endCut face288)) (.fork r77 2 1 (.proved selector725 node725) (.endCut face291)))

theorem node726 : Proves ledger selector726 :=
  PaidTree.accepted (P := test726) (by decide +kernel)

def selector727 : Fin 16 → Fin 121 := ![0,1,30,61,16,4,5,6,7,8,17,11,12,13,14,15]

theorem node727 : Proves ledger selector727 := by
  refine divide (g := {10,0,7,2}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 71) node719 (by decide +kernel)
  · exact take_child (i := 0) (t := 71) node720 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node721 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node726 (by decide +kernel)

def selector728 : Fin 16 → Fin 121 := ![0,1,61,66,16,4,5,85,7,8,62,11,12,13,14,15]

def test728 : PaidTree.Plan ledger 16 :=
  (.endCut face287)

theorem node728 : Proves ledger selector728 :=
  PaidTree.accepted (P := test728) (by decide +kernel)

def selector729 : Fin 16 → Fin 121 := ![0,1,61,2,16,4,66,85,7,8,62,11,12,13,14,15]

def test729 : PaidTree.Plan ledger 16 :=
  (.endCut face292)

theorem node729 : Proves ledger selector729 :=
  PaidTree.accepted (P := test729) (by decide +kernel)

def selector730 : Fin 16 → Fin 121 := ![66,1,61,2,16,4,5,85,7,8,62,11,12,13,14,15]

def test730 : PaidTree.Plan ledger 16 :=
  (.endCut face293)

theorem node730 : Proves ledger selector730 :=
  PaidTree.accepted (P := test730) (by decide +kernel)

def selector731 : Fin 16 → Fin 121 := ![0,1,61,2,16,4,5,85,7,8,62,11,12,13,14,15]

theorem node731 : Proves ledger selector731 := by
  refine divide (g := {3,6,0}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 66) node728 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node729 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node730 (by decide +kernel)

def selector732 : Fin 16 → Fin 121 := ![0,1,61,66,16,4,5,85,62,8,17,11,12,13,14,15]

def test732 : PaidTree.Plan ledger 16 :=
  (.endCut face287)

theorem node732 : Proves ledger selector732 :=
  PaidTree.accepted (P := test732) (by decide +kernel)

def selector733 : Fin 16 → Fin 121 := ![0,1,61,2,16,4,66,85,62,8,17,11,12,13,14,15]

def test733 : PaidTree.Plan ledger 16 :=
  (.endCut face197)

theorem node733 : Proves ledger selector733 :=
  PaidTree.accepted (P := test733) (by decide +kernel)

def selector734 : Fin 16 → Fin 121 := ![66,1,61,105,16,4,5,85,62,8,17,11,12,13,14,15]

def test734 : PaidTree.Plan ledger 16 :=
  (.endCut face287)

theorem node734 : Proves ledger selector734 :=
  PaidTree.accepted (P := test734) (by decide +kernel)

def selector735 : Fin 16 → Fin 121 := ![66,1,61,2,16,4,105,85,62,8,17,11,12,13,14,15]

def test735 : PaidTree.Plan ledger 16 :=
  (.endCut face197)

theorem node735 : Proves ledger selector735 :=
  PaidTree.accepted (P := test735) (by decide +kernel)

def selector736 : Fin 16 → Fin 121 := ![105,1,61,21,16,4,5,85,62,8,17,11,12,13,14,15]

def test736 : PaidTree.Plan ledger 16 :=
  (.endCut face287)

theorem node736 : Proves ledger selector736 :=
  PaidTree.accepted (P := test736) (by decide +kernel)

def selector737 : Fin 16 → Fin 121 := ![105,1,61,2,16,4,21,85,62,8,17,11,12,13,14,15]

def test737 : PaidTree.Plan ledger 16 :=
  (.endCut face197)

theorem node737 : Proves ledger selector737 :=
  PaidTree.accepted (P := test737) (by decide +kernel)

def selector738 : Fin 16 → Fin 121 := ![105,1,61,2,16,21,5,85,62,8,17,11,12,13,14,15]

def test738 : PaidTree.Plan ledger 16 :=
  (.endCut face250)

theorem node738 : Proves ledger selector738 :=
  PaidTree.accepted (P := test738) (by decide +kernel)

def selector739 : Fin 16 → Fin 121 := ![105,1,61,2,16,4,5,85,62,8,17,11,12,13,14,15]

theorem node739 : Proves ledger selector739 := by
  refine divide (g := {3,6,5}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 21) node736 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node737 (by decide +kernel)
  · exact take_child (i := 5) (t := 21) node738 (by decide +kernel)

def selector740 : Fin 16 → Fin 121 := ![66,1,61,2,16,4,5,85,62,8,17,11,12,13,14,15]

theorem node740 : Proves ledger selector740 := by
  refine divide (g := {3,6,0}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 105) node734 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node735 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node739 (by decide +kernel)

def selector741 : Fin 16 → Fin 121 := ![0,1,61,2,16,4,5,85,62,8,17,11,12,13,14,15]

theorem node741 : Proves ledger selector741 := by
  refine divide (g := {3,6,0}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 66) node732 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node733 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node740 (by decide +kernel)

def selector742 : Fin 16 → Fin 121 := ![72,1,85,66,16,4,5,6,7,8,17,11,12,13,14,15]

def test742 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node742 : Proves ledger selector742 :=
  PaidTree.accepted (P := test742) (by decide +kernel)

def selector743 : Fin 16 → Fin 121 := ![0,1,85,66,16,4,5,6,7,8,72,11,12,13,14,15]

def test743 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node743 : Proves ledger selector743 :=
  PaidTree.accepted (P := test743) (by decide +kernel)

def selector744 : Fin 16 → Fin 121 := ![0,1,72,66,16,4,5,6,7,8,17,11,12,13,14,15]

def test744 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node744 : Proves ledger selector744 :=
  PaidTree.accepted (P := test744) (by decide +kernel)

def selector745 : Fin 16 → Fin 121 := ![0,72,85,66,16,4,5,6,7,8,17,11,12,13,14,15]

def test745 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node745 : Proves ledger selector745 :=
  PaidTree.accepted (P := test745) (by decide +kernel)

def selector746 : Fin 16 → Fin 121 := ![0,1,85,66,16,4,5,6,7,8,17,11,12,13,14,15]

theorem node746 : Proves ledger selector746 := by
  refine divide (g := {0,10,2,1}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 72) node742 (by decide +kernel)
  · exact take_child (i := 10) (t := 72) node743 (by decide +kernel)
  · exact take_child (i := 2) (t := 72) node744 (by decide +kernel)
  · exact take_child (i := 1) (t := 72) node745 (by decide +kernel)

def selector747 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,66,6,7,8,72,11,12,13,14,15]

def test747 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node747 : Proves ledger selector747 :=
  PaidTree.accepted (P := test747) (by decide +kernel)

def selector748 : Fin 16 → Fin 121 := ![72,1,85,2,16,4,66,6,7,8,17,11,12,13,14,15]

def test748 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node748 : Proves ledger selector748 :=
  PaidTree.accepted (P := test748) (by decide +kernel)

def selector749 : Fin 16 → Fin 121 := ![0,72,85,2,16,4,66,6,7,8,17,11,12,13,14,15]

def test749 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node749 : Proves ledger selector749 :=
  PaidTree.accepted (P := test749) (by decide +kernel)

def selector750 : Fin 16 → Fin 121 := ![117,1,72,2,16,4,66,6,7,8,17,11,12,13,14,15]

def test750 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node750 : Proves ledger selector750 :=
  PaidTree.accepted (P := test750) (by decide +kernel)

def selector751 : Fin 16 → Fin 121 := ![0,117,72,2,16,4,66,6,7,8,17,11,12,13,14,15]

def test751 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node751 : Proves ledger selector751 :=
  PaidTree.accepted (P := test751) (by decide +kernel)

def selector752 : Fin 16 → Fin 121 := ![0,1,72,2,16,4,66,117,7,8,17,11,12,13,14,15]

def test752 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node752 : Proves ledger selector752 :=
  PaidTree.accepted (P := test752) (by decide +kernel)

def selector753 : Fin 16 → Fin 121 := ![0,1,72,117,16,4,66,6,7,8,17,11,12,13,14,15]

def test753 : PaidTree.Plan ledger 16 :=
  (.endCut face272)

theorem node753 : Proves ledger selector753 :=
  PaidTree.accepted (P := test753) (by decide +kernel)

def selector754 : Fin 16 → Fin 121 := ![0,1,72,2,16,4,66,6,7,8,17,11,12,13,14,15]

theorem node754 : Proves ledger selector754 := by
  refine divide (g := {0,1,7,3}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 117) node750 (by decide +kernel)
  · exact take_child (i := 1) (t := 117) node751 (by decide +kernel)
  · exact take_child (i := 7) (t := 117) node752 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node753 (by decide +kernel)

def selector755 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,66,6,7,8,17,11,12,13,14,15]

theorem node755 : Proves ledger selector755 := by
  refine divide (g := {10,0,1,2}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 72) node747 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node748 (by decide +kernel)
  · exact take_child (i := 1) (t := 72) node749 (by decide +kernel)
  · exact take_child (i := 2) (t := 72) node754 (by decide +kernel)

def selector756 : Fin 16 → Fin 121 := ![66,1,85,2,16,4,5,6,7,8,17,11,12,13,14,15]

def test756 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node756 : Proves ledger selector756 :=
  PaidTree.accepted (P := test756) (by decide +kernel)

def selector757 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,5,6,7,8,17,11,12,13,14,15]

theorem node757 : Proves ledger selector757 := by
  refine divide (g := {3,6,0}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 66) node746 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node755 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node756 (by decide +kernel)

def selector758 : Fin 16 → Fin 121 := ![0,1,61,2,16,4,5,6,7,8,17,11,12,13,14,15]

def test758 : PaidTree.Plan ledger 16 :=
  (.fork r88 7 2 (.fork r89 10 8 (.proved selector731 node731) (.proved selector741 node741)) (.proved selector757 node757))

theorem node758 : Proves ledger selector758 :=
  PaidTree.accepted (P := test758) (by decide +kernel)

def selector759 : Fin 16 → Fin 121 := ![0,1,30,26,16,4,61,6,7,8,34,11,12,13,14,15]

def test759 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node759 : Proves ledger selector759 :=
  PaidTree.accepted (P := test759) (by decide +kernel)

def selector760 : Fin 16 → Fin 121 := ![0,26,30,2,16,4,61,6,7,8,34,11,12,13,14,15]

def test760 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node760 : Proves ledger selector760 :=
  PaidTree.accepted (P := test760) (by decide +kernel)

def selector761 : Fin 16 → Fin 121 := ![26,1,30,120,16,4,61,6,7,8,34,11,12,13,14,15]

def test761 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node761 : Proves ledger selector761 :=
  PaidTree.accepted (P := test761) (by decide +kernel)

def selector762 : Fin 16 → Fin 121 := ![26,1,30,2,16,4,61,120,7,8,34,11,12,13,14,15]

def test762 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node762 : Proves ledger selector762 :=
  PaidTree.accepted (P := test762) (by decide +kernel)

def selector763 : Fin 16 → Fin 121 := ![26,1,120,2,16,4,61,6,7,8,34,11,12,13,14,15]

def test763 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node763 : Proves ledger selector763 :=
  PaidTree.accepted (P := test763) (by decide +kernel)

def selector764 : Fin 16 → Fin 121 := ![120,1,30,2,16,4,61,6,7,8,34,11,12,13,14,15]

def test764 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node764 : Proves ledger selector764 :=
  PaidTree.accepted (P := test764) (by decide +kernel)

def selector765 : Fin 16 → Fin 121 := ![26,1,30,2,16,4,61,6,7,8,34,11,12,13,14,15]

theorem node765 : Proves ledger selector765 := by
  refine divide (g := {3,7,2,0}) (t := 120) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 120) node761 (by decide +kernel)
  · exact take_child (i := 7) (t := 120) node762 (by decide +kernel)
  · exact take_child (i := 2) (t := 120) node763 (by decide +kernel)
  · exact take_child (i := 0) (t := 120) node764 (by decide +kernel)

def selector766 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,6,7,8,34,11,12,13,14,15]

theorem node766 : Proves ledger selector766 := by
  refine divide (g := {3,1,0}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 26) node759 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node760 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node765 (by decide +kernel)

def selector767 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,34,7,8,17,11,12,13,14,15]

def test767 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node767 : Proves ledger selector767 :=
  PaidTree.accepted (P := test767) (by decide +kernel)

def selector768 : Fin 16 → Fin 121 := ![34,1,30,2,16,4,61,6,7,8,17,11,12,13,14,15]

def test768 : PaidTree.Plan ledger 16 :=
  (.fork r5 10 5 (.fork r4 10 3 (.endCut face31) (.endCut face31)) (.endCut face31))

theorem node768 : Proves ledger selector768 :=
  PaidTree.accepted (P := test768) (by decide +kernel)

def selector769 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,85,6,7,8,72,11,12,13,14,15]

def test769 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node769 : Proves ledger selector769 :=
  PaidTree.accepted (P := test769) (by decide +kernel)

def selector770 : Fin 16 → Fin 121 := ![72,1,34,2,16,4,85,6,7,8,17,11,12,13,14,15]

def test770 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node770 : Proves ledger selector770 :=
  PaidTree.accepted (P := test770) (by decide +kernel)

def selector771 : Fin 16 → Fin 121 := ![0,72,34,2,16,4,85,6,7,8,17,11,12,13,14,15]

def test771 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node771 : Proves ledger selector771 :=
  PaidTree.accepted (P := test771) (by decide +kernel)

def selector772 : Fin 16 → Fin 121 := ![117,1,34,2,16,4,72,6,7,8,17,11,12,13,14,15]

def test772 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node772 : Proves ledger selector772 :=
  PaidTree.accepted (P := test772) (by decide +kernel)

def selector773 : Fin 16 → Fin 121 := ![0,117,34,2,16,4,72,6,7,8,17,11,12,13,14,15]

def test773 : PaidTree.Plan ledger 16 :=
  (.endCut face297)

theorem node773 : Proves ledger selector773 :=
  PaidTree.accepted (P := test773) (by decide +kernel)

def selector774 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,72,117,7,8,17,11,12,13,14,15]

def test774 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node774 : Proves ledger selector774 :=
  PaidTree.accepted (P := test774) (by decide +kernel)

def selector775 : Fin 16 → Fin 121 := ![0,1,34,117,16,4,72,6,7,8,17,11,12,13,14,15]

def test775 : PaidTree.Plan ledger 16 :=
  (.endCut face272)

theorem node775 : Proves ledger selector775 :=
  PaidTree.accepted (P := test775) (by decide +kernel)

def selector776 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,72,6,7,8,17,11,12,13,14,15]

theorem node776 : Proves ledger selector776 := by
  refine divide (g := {0,1,7,3}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 117) node772 (by decide +kernel)
  · exact take_child (i := 1) (t := 117) node773 (by decide +kernel)
  · exact take_child (i := 7) (t := 117) node774 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node775 (by decide +kernel)

def selector777 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,85,6,7,8,17,11,12,13,14,15]

theorem node777 : Proves ledger selector777 := by
  refine divide (g := {10,0,1,6}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 72) node769 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node770 (by decide +kernel)
  · exact take_child (i := 1) (t := 72) node771 (by decide +kernel)
  · exact take_child (i := 6) (t := 72) node776 (by decide +kernel)

def selector778 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,61,6,7,8,17,11,12,13,14,15]

def test778 : PaidTree.Plan ledger 16 :=
  (.fork r88 7 6 (.fork r83 3 7 (.endCut face264) (.endCut face222)) (.proved selector777 node777))

theorem node778 : Proves ledger selector778 :=
  PaidTree.accepted (P := test778) (by decide +kernel)

def selector779 : Fin 16 → Fin 121 := ![0,34,30,2,16,4,61,6,7,8,17,11,12,13,14,15]

def test779 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node779 : Proves ledger selector779 :=
  PaidTree.accepted (P := test779) (by decide +kernel)

def selector780 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,6,34,8,46,11,12,13,14,15]

def test780 : PaidTree.Plan ledger 16 :=
  (.endCut face304)

theorem node780 : Proves ledger selector780 :=
  PaidTree.accepted (P := test780) (by decide +kernel)

def selector781 : Fin 16 → Fin 121 := ![46,1,30,2,16,4,61,6,34,8,17,11,12,13,14,15]

def test781 : PaidTree.Plan ledger 16 :=
  (.fork r55 2 0 (.fork r90 6 0 (.endCut face170) (.endCut face91)) (.endCut face91))

theorem node781 : Proves ledger selector781 :=
  PaidTree.accepted (P := test781) (by decide +kernel)

def selector782 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,46,34,8,17,11,12,13,14,15]

def test782 : PaidTree.Plan ledger 16 :=
  (.fork r57 7 2 (.endCut face88) (.endCut face197))

theorem node782 : Proves ledger selector782 :=
  PaidTree.accepted (P := test782) (by decide +kernel)

def selector783 : Fin 16 → Fin 121 := ![0,46,30,2,16,4,61,6,34,8,17,11,12,13,14,15]

def test783 : PaidTree.Plan ledger 16 :=
  (.fork r55 2 1 (.fork r91 3 1 (.endCut face308) (.endCut face93)) (.endCut face93))

theorem node783 : Proves ledger selector783 :=
  PaidTree.accepted (P := test783) (by decide +kernel)

def selector784 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,61,6,34,8,17,11,12,13,14,15]

theorem node784 : Proves ledger selector784 := by
  refine divide (g := {10,0,7,1}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 46) node780 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node781 (by decide +kernel)
  · exact take_child (i := 7) (t := 46) node782 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node783 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
