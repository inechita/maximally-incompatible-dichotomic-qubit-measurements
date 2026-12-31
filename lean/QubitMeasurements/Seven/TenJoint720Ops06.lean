import QubitMeasurements.Seven.TenJoint720Ops05

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector679 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,55,6,7,9,10,11,12,13,14]

theorem node679 : Proves ledger selector679 := by
  refine divide (g := {2,4,0,8}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node671 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node676 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node677 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node678 (by decide +kernel)

def selector680 : Fin 15 → Fin 191 := ![0,1,17,43,15,68,52,6,7,9,10,11,12,13,55]

def test680 : PaidTree.Plan ledger 15 :=
  (.endCut face384)

theorem node680 : Proves ledger selector680 :=
  PaidTree.accepted (P := test680) (by decide +kernel)

def selector681 : Fin 15 → Fin 191 := ![17,1,2,43,15,68,52,6,7,9,10,11,12,13,55]

def test681 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node681 : Proves ledger selector681 :=
  PaidTree.accepted (P := test681) (by decide +kernel)

def selector682 : Fin 15 → Fin 191 := ![0,1,2,43,17,68,52,6,7,9,10,11,12,13,55]

def test682 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node682 : Proves ledger selector682 :=
  PaidTree.accepted (P := test682) (by decide +kernel)

def selector683 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,6,7,17,10,11,12,13,55]

def test683 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node683 : Proves ledger selector683 :=
  PaidTree.accepted (P := test683) (by decide +kernel)

def selector684 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,6,17,9,10,11,12,13,55]

def test684 : PaidTree.Plan ledger 15 :=
  (.endCut face537)

theorem node684 : Proves ledger selector684 :=
  PaidTree.accepted (P := test684) (by decide +kernel)

def selector685 : Fin 15 → Fin 191 := ![0,17,112,43,15,68,52,6,7,9,10,11,12,13,55]

def test685 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node685 : Proves ledger selector685 :=
  PaidTree.accepted (P := test685) (by decide +kernel)

def selector686 : Fin 15 → Fin 191 := ![112,17,2,43,15,68,52,6,7,9,10,11,12,13,55]

def test686 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node686 : Proves ledger selector686 :=
  PaidTree.accepted (P := test686) (by decide +kernel)

def selector687 : Fin 15 → Fin 191 := ![0,17,2,43,112,68,52,6,7,9,10,11,12,13,55]

def test687 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node687 : Proves ledger selector687 :=
  PaidTree.accepted (P := test687) (by decide +kernel)

def selector688 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,52,6,112,9,10,11,12,13,55]

def test688 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node688 : Proves ledger selector688 :=
  PaidTree.accepted (P := test688) (by decide +kernel)

def selector689 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,52,6,7,9,10,11,12,13,55]

theorem node689 : Proves ledger selector689 := by
  refine divide (g := {2,0,4,8}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node685 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node686 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node687 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node688 (by decide +kernel)

def selector690 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,6,7,9,10,11,12,13,55]

theorem node690 : Proves ledger selector690 := by
  refine divide (g := {2,0,4,9,8,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node680 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node681 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node682 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node683 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node684 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node689 (by decide +kernel)

def selector691 : Fin 15 → Fin 191 := ![0,1,17,43,15,68,50,6,7,9,10,52,12,13,55]

def test691 : PaidTree.Plan ledger 15 :=
  (.endCut face384)

theorem node691 : Proves ledger selector691 :=
  PaidTree.accepted (P := test691) (by decide +kernel)

def selector692 : Fin 15 → Fin 191 := ![17,1,2,43,15,68,50,6,7,9,10,52,12,13,55]

def test692 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node692 : Proves ledger selector692 :=
  PaidTree.accepted (P := test692) (by decide +kernel)

def selector693 : Fin 15 → Fin 191 := ![0,1,2,43,17,68,50,6,7,9,10,52,12,13,55]

def test693 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node693 : Proves ledger selector693 :=
  PaidTree.accepted (P := test693) (by decide +kernel)

def selector694 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,6,7,17,10,52,12,13,55]

def test694 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node694 : Proves ledger selector694 :=
  PaidTree.accepted (P := test694) (by decide +kernel)

def selector695 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,6,17,9,10,52,12,13,55]

def test695 : PaidTree.Plan ledger 15 :=
  (.endCut face537)

theorem node695 : Proves ledger selector695 :=
  PaidTree.accepted (P := test695) (by decide +kernel)

def selector696 : Fin 15 → Fin 191 := ![0,17,16,43,15,68,50,152,7,9,10,52,12,108,55]

def test696 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node696 : Proves ledger selector696 :=
  PaidTree.accepted (P := test696) (by decide +kernel)

def selector697 : Fin 15 → Fin 191 := ![0,17,2,43,16,68,50,152,7,9,10,52,12,108,55]

def test697 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node697 : Proves ledger selector697 :=
  PaidTree.accepted (P := test697) (by decide +kernel)

def selector698 : Fin 15 → Fin 191 := ![16,17,2,43,15,68,50,152,7,9,10,52,12,108,55]

def test698 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node698 : Proves ledger selector698 :=
  PaidTree.accepted (P := test698) (by decide +kernel)

def selector699 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,50,152,7,16,10,52,12,108,55]

def test699 : PaidTree.Plan ledger 15 :=
  (.endCut face670)

theorem node699 : Proves ledger selector699 :=
  PaidTree.accepted (P := test699) (by decide +kernel)

def selector700 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,50,152,16,9,10,52,12,108,55]

def test700 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node700 : Proves ledger selector700 :=
  PaidTree.accepted (P := test700) (by decide +kernel)

def selector701 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,50,152,7,9,10,52,12,108,55]

theorem node701 : Proves ledger selector701 := by
  refine divide (g := {2,4,0,9,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node696 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node697 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node698 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node699 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node700 (by decide +kernel)

def selector702 : Fin 15 → Fin 191 := ![0,17,2,43,153,68,152,6,7,9,10,52,12,13,55]

def test702 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node702 : Proves ledger selector702 :=
  PaidTree.accepted (P := test702) (by decide +kernel)

def selector703 : Fin 15 → Fin 191 := ![0,17,153,43,15,68,152,6,7,9,10,52,12,13,55]

def test703 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node703 : Proves ledger selector703 :=
  PaidTree.accepted (P := test703) (by decide +kernel)

def selector704 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,152,6,153,9,10,52,12,13,55]

def test704 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node704 : Proves ledger selector704 :=
  PaidTree.accepted (P := test704) (by decide +kernel)

def selector705 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,152,6,7,9,10,52,12,13,55]

theorem node705 : Proves ledger selector705 := by
  refine divide (g := {4,2,8}) (t := 153) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 153) node702 (by decide +kernel)
  · exact take_child (i := 2) (t := 153) node703 (by decide +kernel)
  · exact take_child (i := 8) (t := 153) node704 (by decide +kernel)

def selector706 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,50,6,7,9,10,52,12,13,55]

def test706 : PaidTree.Plan ledger 15 :=
  (.fork r120 7 6 (.fork r118 6 13 (.endCut face437) (.proved selector701 node701)) (.proved selector705 node705))

theorem node706 : Proves ledger selector706 :=
  PaidTree.accepted (P := test706) (by decide +kernel)

def selector707 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,6,7,9,10,52,12,13,55]

theorem node707 : Proves ledger selector707 := by
  refine divide (g := {2,0,4,9,8,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node691 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node692 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node693 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node694 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node695 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node706 (by decide +kernel)

def selector708 : Fin 15 → Fin 191 := ![0,50,2,43,112,4,154,6,7,9,10,52,12,13,55]

def test708 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node708 : Proves ledger selector708 :=
  PaidTree.accepted (P := test708) (by decide +kernel)

def selector709 : Fin 15 → Fin 191 := ![0,50,112,43,15,4,154,6,7,9,10,52,12,13,55]

def test709 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node709 : Proves ledger selector709 :=
  PaidTree.accepted (P := test709) (by decide +kernel)

def selector710 : Fin 15 → Fin 191 := ![112,50,2,43,15,4,154,6,7,9,10,52,12,13,55]

def test710 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node710 : Proves ledger selector710 :=
  PaidTree.accepted (P := test710) (by decide +kernel)

def selector711 : Fin 15 → Fin 191 := ![0,50,2,43,15,4,154,6,112,9,10,52,12,13,55]

def test711 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node711 : Proves ledger selector711 :=
  PaidTree.accepted (P := test711) (by decide +kernel)

def selector712 : Fin 15 → Fin 191 := ![0,50,2,43,15,4,154,6,7,9,10,52,12,13,55]

theorem node712 : Proves ledger selector712 := by
  refine divide (g := {4,2,0,8}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 112) node708 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node709 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node710 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node711 (by decide +kernel)

def selector713 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,49,6,7,9,10,11,12,13,14]

def test713 : PaidTree.Plan ledger 15 :=
  (.fork r34 6 14 (.proved selector679 node679) (.fork r28 6 11 (.fork r119 4 5 (.endCut face423) (.proved selector690 node690)) (.fork r29 6 1 (.fork r119 4 5 (.endCut face423) (.proved selector707 node707)) (.fork r122 6 7 (.proved selector712 node712) (.fork r103 1 12 (.fork r82 6 11 (.endCut face437) (.fork r30 6 12 (.endCut face437) (.endCut face438))) (.fork r118 1 13 (.fork r121 5 6 (.fork r51 6 13 (.endCut face437) (.endCut face419)) (.endCut face437)) (.fork r101 1 14 (.fork r82 6 11 (.endCut face437) (.endCut face438)) (.fork r82 6 11 (.endCut face440) (.endCut face441)))))))))

theorem node713 : Proves ledger selector713 :=
  PaidTree.accepted (P := test713) (by decide +kernel)

def selector714 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,6,7,9,10,11,12,13,14]

theorem node714 : Proves ledger selector714 := by
  refine divide (g := {0,2,9,8,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node667 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node668 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node669 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node670 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node713 (by decide +kernel)

def selector715 : Fin 15 → Fin 191 := ![49,1,2,48,139,4,5,6,7,9,10,11,12,13,14]

def test715 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node715 : Proves ledger selector715 :=
  PaidTree.accepted (P := test715) (by decide +kernel)

def selector716 : Fin 15 → Fin 191 := ![0,1,49,48,139,4,5,6,7,9,10,11,12,13,14]

def test716 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face447)))

theorem node716 : Proves ledger selector716 :=
  PaidTree.accepted (P := test716) (by decide +kernel)

def selector717 : Fin 15 → Fin 191 := ![0,1,2,48,139,4,5,6,7,49,10,11,12,13,14]

def test717 : PaidTree.Plan ledger 15 :=
  (.endCut face64)

theorem node717 : Proves ledger selector717 :=
  PaidTree.accepted (P := test717) (by decide +kernel)

def selector718 : Fin 15 → Fin 191 := ![0,1,2,48,139,4,5,6,49,9,10,11,12,13,14]

def test718 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node718 : Proves ledger selector718 :=
  PaidTree.accepted (P := test718) (by decide +kernel)

def selector719 : Fin 15 → Fin 191 := ![0,1,2,49,139,4,5,6,7,9,10,11,12,13,14]

def test719 : PaidTree.Plan ledger 15 :=
  (.fork r28 3 11 (.fork r123 4 11 (.endCut face33) (.endCut face443)) (.fork r30 3 12 (.endCut face443) (.fork r29 3 1 (.endCut face490) (.endCut face490))))

theorem node719 : Proves ledger selector719 :=
  PaidTree.accepted (P := test719) (by decide +kernel)

def selector720 : Fin 15 → Fin 191 := ![0,1,2,48,139,4,5,6,7,9,10,11,12,13,14]

theorem node720 : Proves ledger selector720 := by
  refine divide (g := {0,2,9,8,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node715 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node716 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node717 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node718 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node719 (by decide +kernel)

def selector721 : Fin 15 → Fin 191 := ![49,1,2,48,19,139,5,6,7,9,10,11,12,13,14]

def test721 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node721 : Proves ledger selector721 :=
  PaidTree.accepted (P := test721) (by decide +kernel)

def selector722 : Fin 15 → Fin 191 := ![0,1,2,48,19,139,5,6,7,49,10,11,12,13,14]

def test722 : PaidTree.Plan ledger 15 :=
  (.endCut face64)

theorem node722 : Proves ledger selector722 :=
  PaidTree.accepted (P := test722) (by decide +kernel)

def selector723 : Fin 15 → Fin 191 := ![0,1,2,48,19,139,5,6,49,9,10,11,12,13,14]

def test723 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node723 : Proves ledger selector723 :=
  PaidTree.accepted (P := test723) (by decide +kernel)

def selector724 : Fin 15 → Fin 191 := ![20,1,2,49,19,139,5,6,7,9,10,11,12,13,14]

def test724 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node724 : Proves ledger selector724 :=
  PaidTree.accepted (P := test724) (by decide +kernel)

def selector725 : Fin 15 → Fin 191 := ![0,1,2,49,19,139,5,6,7,20,10,11,12,13,14]

def test725 : PaidTree.Plan ledger 15 :=
  (.endCut face501)

theorem node725 : Proves ledger selector725 :=
  PaidTree.accepted (P := test725) (by decide +kernel)

def selector726 : Fin 15 → Fin 191 := ![0,1,2,49,19,139,5,6,20,9,10,11,12,13,14]

def test726 : PaidTree.Plan ledger 15 :=
  (.fork r1 8 13 (.endCut face65) (.endCut face446))

theorem node726 : Proves ledger selector726 :=
  PaidTree.accepted (P := test726) (by decide +kernel)

def selector727 : Fin 15 → Fin 191 := ![0,1,20,49,19,139,5,6,7,9,10,11,12,13,14]

def test727 : PaidTree.Plan ledger 15 :=
  (.fork r0 2 12 (.fork r30 3 12 (.endCut face384) (.fork r28 3 11 (.endCut face384) (.endCut face447))) (.fork r67 2 1 (.fork r28 3 11 (.endCut face384) (.endCut face447)) (.fork r13 2 11 (.fork r28 3 11 (.endCut face384) (.endCut face447)) (.endCut face448))))

theorem node727 : Proves ledger selector727 :=
  PaidTree.accepted (P := test727) (by decide +kernel)

def selector728 : Fin 15 → Fin 191 := ![0,1,2,49,20,139,5,6,7,9,10,11,12,13,14]

def test728 : PaidTree.Plan ledger 15 :=
  (.fork r13 4 11 (.fork r28 3 11 (.fork r123 5 11 (.endCut face33) (.endCut face443)) (.fork r30 3 12 (.endCut face443) (.fork r71 1 3 (.endCut face490) (.endCut face490)))) (.fork r0 4 12 (.fork r30 3 12 (.endCut face443) (.fork r34 3 14 (.endCut face490) (.endCut face490))) (.fork r67 4 1 (.fork r29 3 1 (.endCut face490) (.endCut face490)) (.fork r1 4 13 (.endCut face490) (.endCut face450)))))

theorem node728 : Proves ledger selector728 :=
  PaidTree.accepted (P := test728) (by decide +kernel)

def selector729 : Fin 15 → Fin 191 := ![0,1,2,49,19,139,5,6,7,9,10,11,12,13,14]

theorem node729 : Proves ledger selector729 := by
  refine divide (g := {0,9,8,2,4}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node724 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node725 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node726 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node727 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node728 (by decide +kernel)

def selector730 : Fin 15 → Fin 191 := ![0,1,49,48,19,139,5,6,7,9,10,11,12,13,14]

def test730 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face447)))

theorem node730 : Proves ledger selector730 :=
  PaidTree.accepted (P := test730) (by decide +kernel)

def selector731 : Fin 15 → Fin 191 := ![0,1,2,48,19,139,5,6,7,9,10,11,12,13,14]

theorem node731 : Proves ledger selector731 := by
  refine divide (g := {0,9,8,3,2}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node721 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node722 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node723 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node729 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node730 (by decide +kernel)

def selector732 : Fin 15 → Fin 191 := ![0,1,16,48,15,4,139,6,7,9,10,11,12,13,14]

def test732 : PaidTree.Plan ledger 15 :=
  (.fork r5 2 1 (.endCut face384) (.endCut face48))

theorem node732 : Proves ledger selector732 :=
  PaidTree.accepted (P := test732) (by decide +kernel)

def selector733 : Fin 15 → Fin 191 := ![16,1,2,48,15,4,139,6,7,9,10,11,12,13,14]

def test733 : PaidTree.Plan ledger 15 :=
  (.endCut face452)

theorem node733 : Proves ledger selector733 :=
  PaidTree.accepted (P := test733) (by decide +kernel)

def selector734 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,139,6,16,9,10,11,12,13,14]

def test734 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face537) (.fork r11 8 11 (.endCut face537) (.endCut face401)))

theorem node734 : Proves ledger selector734 :=
  PaidTree.accepted (P := test734) (by decide +kernel)

def selector735 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,139,6,7,16,10,11,12,13,14]

def test735 : PaidTree.Plan ledger 15 :=
  (.fork r11 9 11 (.endCut face38) (.fork r5 9 1 (.endCut face38) (.endCut face453)))

theorem node735 : Proves ledger selector735 :=
  PaidTree.accepted (P := test735) (by decide +kernel)

def selector736 : Fin 15 → Fin 191 := ![49,1,2,48,16,4,139,6,7,9,10,11,12,13,14]

def test736 : PaidTree.Plan ledger 15 :=
  (.endCut face454)

theorem node736 : Proves ledger selector736 :=
  PaidTree.accepted (P := test736) (by decide +kernel)

def selector737 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,139,6,49,9,10,11,12,13,14]

def test737 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 11 (.fork r5 4 1 (.endCut face537) (.fork r11 4 11 (.endCut face537) (.endCut face401))) (.fork r5 4 1 (.endCut face65) (.endCut face401)))

theorem node737 : Proves ledger selector737 :=
  PaidTree.accepted (P := test737) (by decide +kernel)

def selector738 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,139,6,7,49,10,11,12,13,14]

def test738 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.fork r5 4 1 (.endCut face38) (.fork r11 4 11 (.endCut face38) (.endCut face453))) (.fork r17 4 5 (.endCut face404) (.fork r51 9 13 (.fork r5 4 1 (.endCut face38) (.endCut face670)) (.fork r9 4 14 (.endCut face404) (.endCut face455)))))

theorem node738 : Proves ledger selector738 :=
  PaidTree.accepted (P := test738) (by decide +kernel)

def selector739 : Fin 15 → Fin 191 := ![0,1,49,48,16,4,139,6,7,9,10,11,12,13,14]

def test739 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r30 2 12 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face447))) (.fork r28 2 11 (.endCut face48) (.endCut face410)))

theorem node739 : Proves ledger selector739 :=
  PaidTree.accepted (P := test739) (by decide +kernel)

def selector740 : Fin 15 → Fin 191 := ![0,1,2,49,16,4,139,6,7,9,10,11,12,13,14]

def test740 : PaidTree.Plan ledger 15 :=
  (.fork r47 1 4 (.fork r11 4 11 (.fork r28 3 11 (.fork r123 6 11 (.endCut face341) (.endCut face443)) (.endCut face457)) (.endCut face457)) (.fork r28 3 11 (.fork r123 6 11 (.endCut face341) (.endCut face443)) (.fork r29 3 1 (.endCut face443) (.endCut face457))))

theorem node740 : Proves ledger selector740 :=
  PaidTree.accepted (P := test740) (by decide +kernel)

def selector741 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,139,6,7,9,10,11,12,13,14]

theorem node741 : Proves ledger selector741 := by
  refine divide (g := {0,8,9,2,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node736 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node737 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node738 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node739 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node740 (by decide +kernel)

def selector742 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,139,6,7,9,10,11,12,13,14]

theorem node742 : Proves ledger selector742 := by
  refine divide (g := {2,0,8,9,4}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node732 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node733 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node734 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node735 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node741 (by decide +kernel)

def selector743 : Fin 15 → Fin 191 := ![16,1,2,48,15,155,19,6,7,9,10,11,12,13,14]

def test743 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node743 : Proves ledger selector743 :=
  PaidTree.accepted (P := test743) (by decide +kernel)

def selector744 : Fin 15 → Fin 191 := ![0,1,16,48,15,155,19,6,7,9,10,11,12,13,14]

def test744 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node744 : Proves ledger selector744 :=
  PaidTree.accepted (P := test744) (by decide +kernel)

def selector745 : Fin 15 → Fin 191 := ![0,1,2,48,15,155,19,6,7,16,10,11,12,13,14]

def test745 : PaidTree.Plan ledger 15 :=
  (.fork r15 9 13 (.endCut face38) (.endCut face461))

theorem node745 : Proves ledger selector745 :=
  PaidTree.accepted (P := test745) (by decide +kernel)

def selector746 : Fin 15 → Fin 191 := ![0,1,2,48,15,155,19,6,16,9,10,11,12,13,14]

def test746 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.fork r11 8 11 (.endCut face29) (.fork r125 8 5 (.endCut face29) (.endCut face470))))

theorem node746 : Proves ledger selector746 :=
  PaidTree.accepted (P := test746) (by decide +kernel)

def selector747 : Fin 15 → Fin 191 := ![49,1,2,48,16,155,19,6,7,9,10,11,12,13,14]

def test747 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node747 : Proves ledger selector747 :=
  PaidTree.accepted (P := test747) (by decide +kernel)

def selector748 : Fin 15 → Fin 191 := ![0,1,2,48,16,155,19,6,7,49,10,11,12,13,14]

def test748 : PaidTree.Plan ledger 15 :=
  (.fork r51 9 13 (.fork r15 4 13 (.endCut face38) (.endCut face172)) (.endCut face172))

theorem node748 : Proves ledger selector748 :=
  PaidTree.accepted (P := test748) (by decide +kernel)

def selector749 : Fin 15 → Fin 191 := ![0,1,49,48,16,155,19,6,7,9,10,11,12,13,14]

def test749 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face101) (.fork r28 2 11 (.endCut face101) (.fork r5 4 1 (.endCut face447) (.endCut face294))))

theorem node749 : Proves ledger selector749 :=
  PaidTree.accepted (P := test749) (by decide +kernel)

def selector750 : Fin 15 → Fin 191 := ![20,1,2,49,16,155,19,6,7,9,10,11,12,13,14]

def test750 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node750 : Proves ledger selector750 :=
  PaidTree.accepted (P := test750) (by decide +kernel)

def selector751 : Fin 15 → Fin 191 := ![0,1,2,49,16,155,19,6,7,20,10,11,12,13,14]

def test751 : PaidTree.Plan ledger 15 :=
  (.fork r51 3 13 (.fork r15 4 13 (.endCut face501) (.endCut face172)) (.endCut face172))

theorem node751 : Proves ledger selector751 :=
  PaidTree.accepted (P := test751) (by decide +kernel)

def selector752 : Fin 15 → Fin 191 := ![0,1,2,49,16,155,19,6,20,9,10,11,12,13,14]

def test752 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r1 8 13 (.endCut face65) (.endCut face446)) (.fork r13 8 11 (.fork r28 3 11 (.fork r11 4 11 (.endCut face29) (.fork r125 4 5 (.endCut face29) (.endCut face470))) (.endCut face470)) (.fork r128 8 5 (.fork r34 3 14 (.fork r125 4 5 (.endCut face29) (.endCut face470)) (.fork r126 4 3 (.endCut face470) (.endCut face470))) (.fork r1 8 13 (.endCut face470) (.fork r127 8 14 (.endCut face470) (.endCut face488))))))

theorem node752 : Proves ledger selector752 :=
  PaidTree.accepted (P := test752) (by decide +kernel)

def selector753 : Fin 15 → Fin 191 := ![0,1,20,49,16,155,19,6,7,9,10,11,12,13,14]

def test753 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r67 2 1 (.fork r30 3 12 (.endCut face101) (.fork r28 3 11 (.endCut face101) (.endCut face447))) (.endCut face477)) (.endCut face477))

theorem node753 : Proves ledger selector753 :=
  PaidTree.accepted (P := test753) (by decide +kernel)

def selector754 : Fin 15 → Fin 191 := ![0,1,2,49,16,155,20,6,7,9,10,11,12,13,14]

def test754 : PaidTree.Plan ledger 15 :=
  (.fork r1 6 13 (.endCut face478) (.endCut face479))

theorem node754 : Proves ledger selector754 :=
  PaidTree.accepted (P := test754) (by decide +kernel)

def selector755 : Fin 15 → Fin 191 := ![0,1,2,49,16,155,19,6,7,9,10,11,12,13,14]

theorem node755 : Proves ledger selector755 := by
  refine divide (g := {0,9,8,2,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node750 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node751 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node752 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node753 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node754 (by decide +kernel)

def selector756 : Fin 15 → Fin 191 := ![0,1,2,48,16,155,19,6,49,9,10,11,12,13,14]

def test756 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 11 (.fork r5 4 1 (.endCut face29) (.fork r11 4 11 (.endCut face29) (.endCut face470))) (.fork r5 4 1 (.endCut face65) (.endCut face470)))

theorem node756 : Proves ledger selector756 :=
  PaidTree.accepted (P := test756) (by decide +kernel)

def selector757 : Fin 15 → Fin 191 := ![0,1,2,48,16,155,19,6,7,9,10,11,12,13,14]

theorem node757 : Proves ledger selector757 := by
  refine divide (g := {0,9,2,3,8}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node747 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node748 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node749 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node755 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node756 (by decide +kernel)

def selector758 : Fin 15 → Fin 191 := ![0,1,2,48,15,155,19,6,7,9,10,11,12,13,14]

theorem node758 : Proves ledger selector758 := by
  refine divide (g := {0,2,9,8,4}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node743 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node744 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node745 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node746 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node757 (by decide +kernel)

def selector759 : Fin 15 → Fin 191 := ![16,1,2,48,15,139,19,6,7,9,10,155,12,13,14]

def test759 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node759 : Proves ledger selector759 :=
  PaidTree.accepted (P := test759) (by decide +kernel)

def selector760 : Fin 15 → Fin 191 := ![0,1,16,48,15,139,19,6,7,9,10,155,12,13,14]

def test760 : PaidTree.Plan ledger 15 :=
  (.endCut face481)

theorem node760 : Proves ledger selector760 :=
  PaidTree.accepted (P := test760) (by decide +kernel)

def selector761 : Fin 15 → Fin 191 := ![0,1,2,48,15,139,19,6,7,16,10,155,12,13,14]

def test761 : PaidTree.Plan ledger 15 :=
  (.fork r15 9 13 (.endCut face38) (.fork r5 9 1 (.endCut face38) (.endCut face670)))

theorem node761 : Proves ledger selector761 :=
  PaidTree.accepted (P := test761) (by decide +kernel)

def selector762 : Fin 15 → Fin 191 := ![0,1,2,48,15,139,19,6,16,9,10,155,12,13,14]

def test762 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face537) (.endCut face470))

theorem node762 : Proves ledger selector762 :=
  PaidTree.accepted (P := test762) (by decide +kernel)

def selector763 : Fin 15 → Fin 191 := ![49,1,2,48,16,139,19,6,7,9,10,155,12,18,14]

def test763 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node763 : Proves ledger selector763 :=
  PaidTree.accepted (P := test763) (by decide +kernel)

def selector764 : Fin 15 → Fin 191 := ![0,1,2,48,16,139,19,6,7,49,10,155,12,18,14]

def test764 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face404) (.endCut face670))

theorem node764 : Proves ledger selector764 :=
  PaidTree.accepted (P := test764) (by decide +kernel)

def selector765 : Fin 15 → Fin 191 := ![0,1,2,48,16,139,19,6,49,9,10,155,12,18,14]

def test765 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face65) (.endCut face470))

theorem node765 : Proves ledger selector765 :=
  PaidTree.accepted (P := test765) (by decide +kernel)

def selector766 : Fin 15 → Fin 191 := ![20,1,2,49,16,156,19,6,7,9,10,155,12,18,14]

def test766 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node766 : Proves ledger selector766 :=
  PaidTree.accepted (P := test766) (by decide +kernel)

def selector767 : Fin 15 → Fin 191 := ![0,1,2,49,16,156,19,6,7,20,10,155,12,18,14]

def test767 : PaidTree.Plan ledger 15 :=
  (.fork r60 3 13 (.fork r7 9 13 (.fork r5 4 1 (.endCut face38) (.endCut face172)) (.endCut face172)) (.endCut face172))

theorem node767 : Proves ledger selector767 :=
  PaidTree.accepted (P := test767) (by decide +kernel)

def selector768 : Fin 15 → Fin 191 := ![0,1,20,49,16,156,19,6,7,9,10,155,12,18,14]

def test768 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face484) (.endCut face477))

theorem node768 : Proves ledger selector768 :=
  PaidTree.accepted (P := test768) (by decide +kernel)

def selector769 : Fin 15 → Fin 191 := ![0,1,2,49,16,156,19,6,20,9,10,155,12,18,14]

def test769 : PaidTree.Plan ledger 15 :=
  (.fork r127 8 14 (.fork r9 4 14 (.endCut face65) (.fork r5 4 1 (.endCut face65) (.endCut face470))) (.fork r5 4 1 (.endCut face446) (.fork r128 8 11 (.endCut face470) (.endCut face488))))

theorem node769 : Proves ledger selector769 :=
  PaidTree.accepted (P := test769) (by decide +kernel)

def selector770 : Fin 15 → Fin 191 := ![0,1,2,49,16,156,20,6,7,9,10,155,12,18,14]

def test770 : PaidTree.Plan ledger 15 :=
  (.endCut face486)

theorem node770 : Proves ledger selector770 :=
  PaidTree.accepted (P := test770) (by decide +kernel)

def selector771 : Fin 15 → Fin 191 := ![0,1,2,49,16,156,19,6,7,9,10,155,12,18,14]

theorem node771 : Proves ledger selector771 := by
  refine divide (g := {0,9,2,8,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node766 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node767 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node768 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node769 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node770 (by decide +kernel)

def selector772 : Fin 15 → Fin 191 := ![20,1,2,49,16,139,19,6,7,9,10,155,156,18,14]

def test772 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node772 : Proves ledger selector772 :=
  PaidTree.accepted (P := test772) (by decide +kernel)

def selector773 : Fin 15 → Fin 191 := ![0,1,2,49,16,139,19,6,7,20,10,155,156,18,14]

def test773 : PaidTree.Plan ledger 15 :=
  (.fork r127 9 14 (.fork r5 4 1 (.endCut face404) (.endCut face670)) (.endCut face487))

theorem node773 : Proves ledger selector773 :=
  PaidTree.accepted (P := test773) (by decide +kernel)

def selector774 : Fin 15 → Fin 191 := ![0,1,2,49,16,139,19,6,20,9,10,155,156,18,14]

def test774 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face446) (.fork r128 8 11 (.fork r129 3 11 (.fork r125 4 11 (.endCut face537) (.endCut face470)) (.endCut face470)) (.endCut face488)))

theorem node774 : Proves ledger selector774 :=
  PaidTree.accepted (P := test774) (by decide +kernel)

def selector775 : Fin 15 → Fin 191 := ![0,1,20,49,16,139,19,6,7,9,10,155,156,18,14]

def test775 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face489) (.endCut face467))

theorem node775 : Proves ledger selector775 :=
  PaidTree.accepted (P := test775) (by decide +kernel)

def selector776 : Fin 15 → Fin 191 := ![0,1,2,49,16,139,20,6,7,9,10,155,156,18,14]

def test776 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r127 6 14 (.endCut face490) (.fork r7 6 13 (.endCut face490) (.fork r128 6 11 (.endCut face490) (.fork r67 6 1 (.endCut face490) (.endCut face367))))) (.fork r128 6 11 (.endCut face457) (.fork r127 6 14 (.endCut face457) (.endCut face491))))

theorem node776 : Proves ledger selector776 :=
  PaidTree.accepted (P := test776) (by decide +kernel)

def selector777 : Fin 15 → Fin 191 := ![0,1,2,49,16,139,19,6,7,9,10,155,156,18,14]

theorem node777 : Proves ledger selector777 := by
  refine divide (g := {0,9,8,2,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node772 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node773 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node774 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node775 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node776 (by decide +kernel)

def selector778 : Fin 15 → Fin 191 := ![0,1,2,49,16,139,19,6,7,9,10,155,12,18,14]

def test778 : PaidTree.Plan ledger 15 :=
  (.fork r130 5 12 (.proved selector771 node771) (.proved selector777 node777))

theorem node778 : Proves ledger selector778 :=
  PaidTree.accepted (P := test778) (by decide +kernel)

def selector779 : Fin 15 → Fin 191 := ![0,1,49,48,16,139,19,6,7,9,10,155,12,18,14]

def test779 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face481) (.fork r5 4 1 (.endCut face447) (.endCut face467)))

theorem node779 : Proves ledger selector779 :=
  PaidTree.accepted (P := test779) (by decide +kernel)

def selector780 : Fin 15 → Fin 191 := ![0,1,2,48,16,139,19,6,7,9,10,155,12,18,14]

theorem node780 : Proves ledger selector780 := by
  refine divide (g := {0,9,8,3,2}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node763 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node764 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node765 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node778 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node779 (by decide +kernel)

def selector781 : Fin 15 → Fin 191 := ![0,1,2,48,16,139,19,6,7,9,10,155,12,13,14]

def test781 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face483) (.proved selector780 node780))

theorem node781 : Proves ledger selector781 :=
  PaidTree.accepted (P := test781) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
