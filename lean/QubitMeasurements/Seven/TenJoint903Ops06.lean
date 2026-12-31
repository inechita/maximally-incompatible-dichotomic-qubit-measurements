import QubitMeasurements.Seven.TenJoint903Ops05

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector778 : Fin 16 → Fin 99 := ![0,51,1,17,3,24,5,7,8,9,61,11,12,13,14,15]

theorem node778 : Proves ledger selector778 := by
  refine divide (g := {10,0,8,2,1,9}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 55) node755 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node760 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node761 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node762 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node767 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node777 (by decide +kernel)

def selector779 : Fin 16 → Fin 99 := ![24,51,1,17,3,4,5,7,84,9,61,11,12,13,14,15]

def test779 : PaidTree.Plan ledger 16 :=
  (.endCut face336)

theorem node779 : Proves ledger selector779 :=
  PaidTree.accepted (P := test779) (by decide +kernel)

def selector780 : Fin 16 → Fin 99 := ![19,51,1,17,3,84,5,7,8,9,61,11,12,13,14,15]

def test780 : PaidTree.Plan ledger 16 :=
  (.endCut face325)

theorem node780 : Proves ledger selector780 :=
  PaidTree.accepted (P := test780) (by decide +kernel)

def selector781 : Fin 16 → Fin 99 := ![24,51,1,17,3,84,5,7,8,9,19,11,12,13,14,15]

def test781 : PaidTree.Plan ledger 16 :=
  (.endCut face326)

theorem node781 : Proves ledger selector781 :=
  PaidTree.accepted (P := test781) (by decide +kernel)

def selector782 : Fin 16 → Fin 99 := ![24,51,1,17,3,84,5,7,19,9,61,11,12,13,14,15]

def test782 : PaidTree.Plan ledger 16 :=
  (.endCut face339)

theorem node782 : Proves ledger selector782 :=
  PaidTree.accepted (P := test782) (by decide +kernel)

def selector783 : Fin 16 → Fin 99 := ![24,51,19,17,3,84,5,7,8,9,61,11,12,13,14,15]

def test783 : PaidTree.Plan ledger 16 :=
  (.endCut face340)

theorem node783 : Proves ledger selector783 :=
  PaidTree.accepted (P := test783) (by decide +kernel)

def selector784 : Fin 16 → Fin 99 := ![24,51,1,17,3,84,5,7,8,9,61,11,12,13,14,15]

theorem node784 : Proves ledger selector784 := by
  refine divide (g := {0,10,8,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node780 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node781 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node782 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node783 (by decide +kernel)

def selector785 : Fin 16 → Fin 99 := ![24,51,84,17,3,4,5,7,8,9,61,11,12,13,14,15]

def test785 : PaidTree.Plan ledger 16 :=
  (.endCut face341)

theorem node785 : Proves ledger selector785 :=
  PaidTree.accepted (P := test785) (by decide +kernel)

def selector786 : Fin 16 → Fin 99 := ![24,51,1,17,3,4,5,7,8,9,61,11,12,13,14,15]

theorem node786 : Proves ledger selector786 := by
  refine divide (g := {8,5,2}) (t := 84) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 84) node779 (by decide +kernel)
  · exact take_child (i := 5) (t := 84) node784 (by decide +kernel)
  · exact take_child (i := 2) (t := 84) node785 (by decide +kernel)

def selector787 : Fin 16 → Fin 99 := ![0,51,1,17,3,4,5,7,8,9,61,11,12,13,14,15]

theorem node787 : Proves ledger selector787 := by
  refine divide (g := {4,5,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node754 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node778 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node786 (by decide +kernel)

def selector788 : Fin 16 → Fin 99 := ![0,51,1,17,3,4,5,7,8,9,10,11,12,13,14,15]

theorem node788 : Proves ledger selector788 := by
  refine divide (g := {4,5,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node589 (by decide +kernel)
  · exact take_child (i := 5) (t := 61) node729 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node787 (by decide +kernel)

def selector789 : Fin 16 → Fin 99 := ![0,51,1,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test789 : PaidTree.Plan ledger 16 :=
  (.fork r20 6 3 (.proved selector528 node528) (.proved selector788 node788))

theorem node789 : Proves ledger selector789 :=
  PaidTree.accepted (P := test789) (by decide +kernel)

def selector790 : Fin 16 → Fin 99 := ![0,51,16,2,3,17,61,6,7,8,10,11,12,13,14,15]

def test790 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node790 : Proves ledger selector790 :=
  PaidTree.accepted (P := test790) (by decide +kernel)

def selector791 : Fin 16 → Fin 99 := ![0,51,16,61,3,17,5,6,7,8,10,11,12,13,14,15]

def test791 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node791 : Proves ledger selector791 :=
  PaidTree.accepted (P := test791) (by decide +kernel)

def selector792 : Fin 16 → Fin 99 := ![0,51,16,2,3,17,5,6,7,8,61,11,12,13,14,15]

def test792 : PaidTree.Plan ledger 16 :=
  (.endCut face343)

theorem node792 : Proves ledger selector792 :=
  PaidTree.accepted (P := test792) (by decide +kernel)

def selector793 : Fin 16 → Fin 99 := ![0,51,16,2,3,17,5,6,7,8,10,11,12,13,14,15]

theorem node793 : Proves ledger selector793 := by
  refine divide (g := {6,3,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 61) node790 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node791 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node792 (by decide +kernel)

def selector794 : Fin 16 → Fin 99 := ![0,51,16,2,17,4,61,6,7,8,10,11,12,13,14,15]

def test794 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node794 : Proves ledger selector794 :=
  PaidTree.accepted (P := test794) (by decide +kernel)

def selector795 : Fin 16 → Fin 99 := ![0,51,16,61,17,4,5,6,7,8,10,11,12,13,14,15]

def test795 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node795 : Proves ledger selector795 :=
  PaidTree.accepted (P := test795) (by decide +kernel)

def selector796 : Fin 16 → Fin 99 := ![0,51,16,2,17,4,5,6,7,8,61,11,12,13,14,15]

def test796 : PaidTree.Plan ledger 16 :=
  (.endCut face343)

theorem node796 : Proves ledger selector796 :=
  PaidTree.accepted (P := test796) (by decide +kernel)

def selector797 : Fin 16 → Fin 99 := ![0,51,16,2,17,4,5,6,7,8,10,11,12,13,14,15]

theorem node797 : Proves ledger selector797 := by
  refine divide (g := {6,3,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 61) node794 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node795 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node796 (by decide +kernel)

def selector798 : Fin 16 → Fin 99 := ![0,51,1,2,17,4,24,16,7,8,10,11,12,13,14,15]

def test798 : PaidTree.Plan ledger 16 :=
  (.endCut face344)

theorem node798 : Proves ledger selector798 :=
  PaidTree.accepted (P := test798) (by decide +kernel)

def selector799 : Fin 16 → Fin 99 := ![0,51,1,22,32,4,5,16,7,8,10,11,12,13,14,15]

def test799 : PaidTree.Plan ledger 16 :=
  (.fork r5 3 15 (.fork r12 4 15 (.endCut face28) (.fork r31 1 15 (.fork r30 2 15 (.endCut face179) (.endCut face229)) (.endCut face229))) (.endCut face229))

theorem node799 : Proves ledger selector799 :=
  PaidTree.accepted (P := test799) (by decide +kernel)

def selector800 : Fin 16 → Fin 99 := ![0,51,1,24,32,4,5,16,7,8,22,11,12,13,14,15]

def test800 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node800 : Proves ledger selector800 :=
  PaidTree.accepted (P := test800) (by decide +kernel)

def selector801 : Fin 16 → Fin 99 := ![0,51,22,24,32,4,5,16,7,8,10,11,12,13,14,15]

def test801 : PaidTree.Plan ledger 16 :=
  (.fork r5 2 15 (.endCut face179) (.endCut face236))

theorem node801 : Proves ledger selector801 :=
  PaidTree.accepted (P := test801) (by decide +kernel)

def selector802 : Fin 16 → Fin 99 := ![0,51,1,24,32,4,5,16,7,22,10,11,12,13,14,15]

def test802 : PaidTree.Plan ledger 16 :=
  (.fork r5 9 15 (.endCut face175) (.endCut face117))

theorem node802 : Proves ledger selector802 :=
  PaidTree.accepted (P := test802) (by decide +kernel)

def selector803 : Fin 16 → Fin 99 := ![0,51,1,24,32,4,5,16,7,8,10,11,12,13,14,15]

theorem node803 : Proves ledger selector803 := by
  refine divide (g := {3,10,2,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 22) node799 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node800 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node801 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node802 (by decide +kernel)

def selector804 : Fin 16 → Fin 99 := ![0,51,1,29,17,4,32,16,7,8,22,11,12,13,14,66]

def test804 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node804 : Proves ledger selector804 :=
  PaidTree.accepted (P := test804) (by decide +kernel)

def selector805 : Fin 16 → Fin 99 := ![22,51,1,29,17,4,32,16,7,8,10,11,12,13,14,66]

def test805 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node805 : Proves ledger selector805 :=
  PaidTree.accepted (P := test805) (by decide +kernel)

def selector806 : Fin 16 → Fin 99 := ![0,51,1,29,17,4,32,16,7,22,10,11,12,13,14,66]

def test806 : PaidTree.Plan ledger 16 :=
  (.endCut face174)

theorem node806 : Proves ledger selector806 :=
  PaidTree.accepted (P := test806) (by decide +kernel)

def selector807 : Fin 16 → Fin 99 := ![0,51,22,29,17,4,32,16,7,8,10,11,12,13,14,66]

def test807 : PaidTree.Plan ledger 16 :=
  (.endCut face236)

theorem node807 : Proves ledger selector807 :=
  PaidTree.accepted (P := test807) (by decide +kernel)

def selector808 : Fin 16 → Fin 99 := ![0,51,1,29,22,4,32,16,7,8,10,11,12,13,14,66]

def test808 : PaidTree.Plan ledger 16 :=
  (.fork r6 6 3 (.endCut face28) (.endCut face229))

theorem node808 : Proves ledger selector808 :=
  PaidTree.accepted (P := test808) (by decide +kernel)

def selector809 : Fin 16 → Fin 99 := ![0,51,1,29,17,4,32,16,7,8,10,11,12,13,14,66]

theorem node809 : Proves ledger selector809 := by
  refine divide (g := {10,0,9,2,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node804 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node805 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node806 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node807 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node808 (by decide +kernel)

def selector810 : Fin 16 → Fin 99 := ![0,51,1,72,17,4,32,16,7,8,22,11,12,13,14,36]

def test810 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node810 : Proves ledger selector810 :=
  PaidTree.accepted (P := test810) (by decide +kernel)

def selector811 : Fin 16 → Fin 99 := ![0,51,1,72,17,4,32,16,7,22,10,11,12,13,14,36]

def test811 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node811 : Proves ledger selector811 :=
  PaidTree.accepted (P := test811) (by decide +kernel)

def selector812 : Fin 16 → Fin 99 := ![22,51,1,72,17,4,32,16,7,8,10,11,12,13,14,36]

def test812 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node812 : Proves ledger selector812 :=
  PaidTree.accepted (P := test812) (by decide +kernel)

def selector813 : Fin 16 → Fin 99 := ![33,51,1,72,22,4,32,16,7,8,10,11,12,13,14,36]

def test813 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node813 : Proves ledger selector813 :=
  PaidTree.accepted (P := test813) (by decide +kernel)

def selector814 : Fin 16 → Fin 99 := ![0,51,1,72,22,4,32,16,7,8,33,11,12,13,14,36]

def test814 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node814 : Proves ledger selector814 :=
  PaidTree.accepted (P := test814) (by decide +kernel)

def selector815 : Fin 16 → Fin 99 := ![0,51,1,72,22,4,32,16,7,33,10,11,12,13,14,36]

def test815 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node815 : Proves ledger selector815 :=
  PaidTree.accepted (P := test815) (by decide +kernel)

def selector816 : Fin 16 → Fin 99 := ![0,51,33,72,22,4,32,16,7,8,10,11,12,13,14,36]

def test816 : PaidTree.Plan ledger 16 :=
  (.endCut face236)

theorem node816 : Proves ledger selector816 :=
  PaidTree.accepted (P := test816) (by decide +kernel)

def selector817 : Fin 16 → Fin 99 := ![0,51,1,72,22,4,33,16,7,8,10,11,12,13,14,36]

def test817 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node817 : Proves ledger selector817 :=
  PaidTree.accepted (P := test817) (by decide +kernel)

def selector818 : Fin 16 → Fin 99 := ![0,51,1,72,22,4,32,16,7,8,10,11,12,13,14,36]

theorem node818 : Proves ledger selector818 := by
  refine divide (g := {0,10,9,2,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node813 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node814 (by decide +kernel)
  · exact take_child (i := 9) (t := 33) node815 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node816 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node817 (by decide +kernel)

def selector819 : Fin 16 → Fin 99 := ![0,51,22,72,17,4,32,16,7,8,10,11,12,13,14,36]

def test819 : PaidTree.Plan ledger 16 :=
  (.endCut face236)

theorem node819 : Proves ledger selector819 :=
  PaidTree.accepted (P := test819) (by decide +kernel)

def selector820 : Fin 16 → Fin 99 := ![0,51,1,72,17,4,32,16,7,8,10,11,12,13,14,36]

theorem node820 : Proves ledger selector820 := by
  refine divide (g := {10,9,0,4,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node810 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node811 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node812 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node818 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node819 (by decide +kernel)

def selector821 : Fin 16 → Fin 99 := ![0,51,1,24,17,4,5,16,7,8,10,11,12,13,14,15]

def test821 : PaidTree.Plan ledger 16 :=
  (.fork r14 4 6 (.proved selector803 node803) (.fork r10 3 15 (.fork r12 6 15 (.endCut face344) (.fork r30 2 15 (.endCut face179) (.proved selector809 node809))) (.fork r46 1 3 (.fork r45 1 15 (.fork r6 6 15 (.endCut face219) (.endCut face346)) (.endCut face347)) (.fork r6 6 15 (.endCut face344) (.proved selector820 node820)))))

theorem node821 : Proves ledger selector821 :=
  PaidTree.accepted (P := test821) (by decide +kernel)

def selector822 : Fin 16 → Fin 99 := ![24,51,1,2,17,4,85,16,7,8,10,11,12,13,14,15]

def test822 : PaidTree.Plan ledger 16 :=
  (.endCut face344)

theorem node822 : Proves ledger selector822 :=
  PaidTree.accepted (P := test822) (by decide +kernel)

def selector823 : Fin 16 → Fin 99 := ![22,51,1,85,17,4,5,16,7,8,10,11,12,13,14,15]

def test823 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node823 : Proves ledger selector823 :=
  PaidTree.accepted (P := test823) (by decide +kernel)

def selector824 : Fin 16 → Fin 99 := ![24,51,1,85,17,4,5,16,7,8,22,11,12,13,14,15]

def test824 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node824 : Proves ledger selector824 :=
  PaidTree.accepted (P := test824) (by decide +kernel)

def selector825 : Fin 16 → Fin 99 := ![24,51,22,85,17,4,5,16,7,8,10,11,12,13,14,15]

def test825 : PaidTree.Plan ledger 16 :=
  (.fork r5 2 15 (.endCut face179) (.endCut face236))

theorem node825 : Proves ledger selector825 :=
  PaidTree.accepted (P := test825) (by decide +kernel)

def selector826 : Fin 16 → Fin 99 := ![24,51,1,85,17,4,5,16,7,22,10,11,12,13,14,15]

def test826 : PaidTree.Plan ledger 16 :=
  (.fork r47 2 3 (.endCut face349) (.fork r5 9 15 (.endCut face350) (.endCut face351)))

theorem node826 : Proves ledger selector826 :=
  PaidTree.accepted (P := test826) (by decide +kernel)

def selector827 : Fin 16 → Fin 99 := ![24,51,1,85,17,4,5,16,7,8,10,11,12,13,14,15]

theorem node827 : Proves ledger selector827 := by
  refine divide (g := {0,10,2,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node823 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node824 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node825 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node826 (by decide +kernel)

def selector828 : Fin 16 → Fin 99 := ![24,51,1,2,17,4,5,16,7,85,10,11,12,13,14,15]

def test828 : PaidTree.Plan ledger 16 :=
  (.fork r10 0 15 (.endCut face352) (.fork r47 2 9 (.endCut face353) (.endCut face354)))

theorem node828 : Proves ledger selector828 :=
  PaidTree.accepted (P := test828) (by decide +kernel)

def selector829 : Fin 16 → Fin 99 := ![24,51,1,2,17,4,5,16,7,8,10,11,12,13,14,15]

theorem node829 : Proves ledger selector829 := by
  refine divide (g := {6,3,9}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 85) node822 (by decide +kernel)
  · exact take_child (i := 3) (t := 85) node827 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node828 (by decide +kernel)

def selector830 : Fin 16 → Fin 99 := ![0,51,1,2,17,4,5,16,7,8,10,11,12,13,14,15]

theorem node830 : Proves ledger selector830 := by
  refine divide (g := {6,3,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node798 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node821 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node829 (by decide +kernel)

def selector831 : Fin 16 → Fin 99 := ![0,51,1,2,3,17,61,16,7,8,10,11,12,13,14,15]

def test831 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node831 : Proves ledger selector831 :=
  PaidTree.accepted (P := test831) (by decide +kernel)

def selector832 : Fin 16 → Fin 99 := ![56,51,1,18,3,17,40,16,7,8,10,11,12,13,14,15]

def test832 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node832 : Proves ledger selector832 :=
  PaidTree.accepted (P := test832) (by decide +kernel)

def selector833 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,16,7,8,56,11,12,13,14,15]

def test833 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node833 : Proves ledger selector833 :=
  PaidTree.accepted (P := test833) (by decide +kernel)

def selector834 : Fin 16 → Fin 99 := ![0,51,56,18,3,17,40,16,7,8,10,11,12,13,14,15]

def test834 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node834 : Proves ledger selector834 :=
  PaidTree.accepted (P := test834) (by decide +kernel)

def selector835 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,16,7,56,10,11,12,13,14,15]

def test835 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node835 : Proves ledger selector835 :=
  PaidTree.accepted (P := test835) (by decide +kernel)

def selector836 : Fin 16 → Fin 99 := ![0,51,1,18,3,56,40,16,7,8,10,11,12,13,14,15]

def test836 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node836 : Proves ledger selector836 :=
  PaidTree.accepted (P := test836) (by decide +kernel)

def selector837 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,56,16,7,8,10,11,12,13,14,15]

def test837 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node837 : Proves ledger selector837 :=
  PaidTree.accepted (P := test837) (by decide +kernel)

def selector838 : Fin 16 → Fin 99 := ![22,51,1,18,3,17,40,56,7,8,10,11,12,13,14,15]

def test838 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node838 : Proves ledger selector838 :=
  PaidTree.accepted (P := test838) (by decide +kernel)

def selector839 : Fin 16 → Fin 99 := ![0,51,22,18,3,17,40,56,7,8,10,11,12,13,14,15]

def test839 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node839 : Proves ledger selector839 :=
  PaidTree.accepted (P := test839) (by decide +kernel)

def selector840 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,56,7,8,22,11,12,13,14,15]

def test840 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node840 : Proves ledger selector840 :=
  PaidTree.accepted (P := test840) (by decide +kernel)

def selector841 : Fin 16 → Fin 99 := ![0,51,1,18,3,22,40,56,7,8,10,11,12,13,14,15]

def test841 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node841 : Proves ledger selector841 :=
  PaidTree.accepted (P := test841) (by decide +kernel)

def selector842 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,56,7,22,10,11,12,13,14,15]

def test842 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node842 : Proves ledger selector842 :=
  PaidTree.accepted (P := test842) (by decide +kernel)

def selector843 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,56,7,8,10,11,12,13,14,15]

theorem node843 : Proves ledger selector843 := by
  refine divide (g := {0,2,10,5,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node838 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node839 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node840 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node841 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node842 (by decide +kernel)

def selector844 : Fin 16 → Fin 99 := ![45,56,1,18,3,17,40,16,7,8,10,11,12,13,14,15]

def test844 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node844 : Proves ledger selector844 :=
  PaidTree.accepted (P := test844) (by decide +kernel)

def selector845 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,16,7,8,45,11,12,13,14,15]

def test845 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node845 : Proves ledger selector845 :=
  PaidTree.accepted (P := test845) (by decide +kernel)

def selector846 : Fin 16 → Fin 99 := ![0,56,45,18,3,17,40,16,7,8,10,11,12,13,14,15]

def test846 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node846 : Proves ledger selector846 :=
  PaidTree.accepted (P := test846) (by decide +kernel)

def selector847 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,16,7,45,10,11,12,13,14,15]

def test847 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node847 : Proves ledger selector847 :=
  PaidTree.accepted (P := test847) (by decide +kernel)

def selector848 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,45,16,7,8,10,11,12,13,14,15]

def test848 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node848 : Proves ledger selector848 :=
  PaidTree.accepted (P := test848) (by decide +kernel)

def selector849 : Fin 16 → Fin 99 := ![0,56,1,18,3,45,40,16,7,8,10,11,12,13,14,15]

def test849 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node849 : Proves ledger selector849 :=
  PaidTree.accepted (P := test849) (by decide +kernel)

def selector850 : Fin 16 → Fin 99 := ![22,56,1,18,3,17,40,45,7,8,10,11,12,13,14,44]

def test850 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node850 : Proves ledger selector850 :=
  PaidTree.accepted (P := test850) (by decide +kernel)

def selector851 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,45,7,8,22,11,12,13,14,44]

def test851 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node851 : Proves ledger selector851 :=
  PaidTree.accepted (P := test851) (by decide +kernel)

def selector852 : Fin 16 → Fin 99 := ![0,56,22,18,3,17,40,45,7,8,10,11,12,13,14,44]

def test852 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node852 : Proves ledger selector852 :=
  PaidTree.accepted (P := test852) (by decide +kernel)

def selector853 : Fin 16 → Fin 99 := ![0,56,1,18,3,22,40,45,7,8,10,11,12,13,14,44]

def test853 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node853 : Proves ledger selector853 :=
  PaidTree.accepted (P := test853) (by decide +kernel)

def selector854 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,45,7,22,10,11,12,13,14,44]

def test854 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node854 : Proves ledger selector854 :=
  PaidTree.accepted (P := test854) (by decide +kernel)

def selector855 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,45,7,8,10,11,12,13,14,44]

theorem node855 : Proves ledger selector855 := by
  refine divide (g := {0,10,2,5,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node850 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node851 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node852 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node853 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node854 (by decide +kernel)

def selector856 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,45,7,8,10,11,12,13,14,15]

def test856 : PaidTree.Plan ledger 16 :=
  (.fork r13 6 15 (.endCut face63) (.proved selector855 node855))

theorem node856 : Proves ledger selector856 :=
  PaidTree.accepted (P := test856) (by decide +kernel)

def selector857 : Fin 16 → Fin 99 := ![0,56,1,18,3,17,40,16,7,8,10,11,12,13,14,15]

theorem node857 : Proves ledger selector857 := by
  refine divide (g := {0,10,2,9,6,5,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node844 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node845 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node846 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node847 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node848 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node849 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node856 (by decide +kernel)

def selector858 : Fin 16 → Fin 99 := ![0,51,1,18,3,17,40,16,7,8,10,11,12,13,14,15]

theorem node858 : Proves ledger selector858 := by
  refine divide (g := {0,10,2,9,5,6,7,1}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node832 (by decide +kernel)
  · exact take_child (i := 10) (t := 56) node833 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node834 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node835 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node836 (by decide +kernel)
  · exact take_child (i := 6) (t := 56) node837 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node843 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node857 (by decide +kernel)

def selector859 : Fin 16 → Fin 99 := ![56,51,1,18,40,17,42,16,7,8,10,11,12,13,14,15]

def test859 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node859 : Proves ledger selector859 :=
  PaidTree.accepted (P := test859) (by decide +kernel)

def selector860 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,16,7,8,56,11,12,13,14,15]

def test860 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node860 : Proves ledger selector860 :=
  PaidTree.accepted (P := test860) (by decide +kernel)

def selector861 : Fin 16 → Fin 99 := ![0,51,56,18,40,17,42,16,7,8,10,11,12,13,14,15]

def test861 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node861 : Proves ledger selector861 :=
  PaidTree.accepted (P := test861) (by decide +kernel)

def selector862 : Fin 16 → Fin 99 := ![0,51,1,18,40,56,42,16,7,8,10,11,12,13,14,15]

def test862 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node862 : Proves ledger selector862 :=
  PaidTree.accepted (P := test862) (by decide +kernel)

def selector863 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,16,7,56,10,11,12,13,14,15]

def test863 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node863 : Proves ledger selector863 :=
  PaidTree.accepted (P := test863) (by decide +kernel)

def selector864 : Fin 16 → Fin 99 := ![0,51,1,18,56,17,42,16,7,8,10,11,12,13,14,15]

def test864 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node864 : Proves ledger selector864 :=
  PaidTree.accepted (P := test864) (by decide +kernel)

def selector865 : Fin 16 → Fin 99 := ![22,51,1,18,40,17,42,56,7,8,10,11,12,13,14,15]

def test865 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node865 : Proves ledger selector865 :=
  PaidTree.accepted (P := test865) (by decide +kernel)

def selector866 : Fin 16 → Fin 99 := ![0,51,22,18,40,17,42,56,7,8,10,11,12,13,14,15]

def test866 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node866 : Proves ledger selector866 :=
  PaidTree.accepted (P := test866) (by decide +kernel)

def selector867 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,56,7,8,22,11,12,13,14,15]

def test867 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node867 : Proves ledger selector867 :=
  PaidTree.accepted (P := test867) (by decide +kernel)

def selector868 : Fin 16 → Fin 99 := ![0,51,1,18,40,22,42,56,7,8,10,11,12,13,14,15]

def test868 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node868 : Proves ledger selector868 :=
  PaidTree.accepted (P := test868) (by decide +kernel)

def selector869 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,56,7,22,10,11,12,13,14,15]

def test869 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node869 : Proves ledger selector869 :=
  PaidTree.accepted (P := test869) (by decide +kernel)

def selector870 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,56,7,8,10,11,12,13,14,15]

theorem node870 : Proves ledger selector870 := by
  refine divide (g := {0,2,10,5,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node865 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node866 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node867 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node868 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node869 (by decide +kernel)

def selector871 : Fin 16 → Fin 99 := ![45,56,1,18,40,17,42,16,7,8,10,11,12,13,14,15]

def test871 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node871 : Proves ledger selector871 :=
  PaidTree.accepted (P := test871) (by decide +kernel)

def selector872 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,16,7,8,45,11,12,13,14,15]

def test872 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node872 : Proves ledger selector872 :=
  PaidTree.accepted (P := test872) (by decide +kernel)

def selector873 : Fin 16 → Fin 99 := ![0,56,45,18,40,17,42,16,7,8,10,11,12,13,14,15]

def test873 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node873 : Proves ledger selector873 :=
  PaidTree.accepted (P := test873) (by decide +kernel)

def selector874 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,16,7,45,10,11,12,13,14,15]

def test874 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node874 : Proves ledger selector874 :=
  PaidTree.accepted (P := test874) (by decide +kernel)

def selector875 : Fin 16 → Fin 99 := ![0,56,1,18,40,45,42,16,7,8,10,11,12,13,14,15]

def test875 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node875 : Proves ledger selector875 :=
  PaidTree.accepted (P := test875) (by decide +kernel)

def selector876 : Fin 16 → Fin 99 := ![0,56,1,18,45,17,42,16,7,8,10,11,12,13,14,15]

def test876 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node876 : Proves ledger selector876 :=
  PaidTree.accepted (P := test876) (by decide +kernel)

def selector877 : Fin 16 → Fin 99 := ![0,56,22,18,40,17,42,45,7,8,10,11,12,13,14,15]

def test877 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node877 : Proves ledger selector877 :=
  PaidTree.accepted (P := test877) (by decide +kernel)

def selector878 : Fin 16 → Fin 99 := ![22,56,1,18,40,17,42,45,7,8,10,11,12,13,14,15]

def test878 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node878 : Proves ledger selector878 :=
  PaidTree.accepted (P := test878) (by decide +kernel)

def selector879 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,45,7,8,22,11,12,13,14,15]

def test879 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node879 : Proves ledger selector879 :=
  PaidTree.accepted (P := test879) (by decide +kernel)

def selector880 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,45,7,22,10,11,12,13,14,15]

def test880 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node880 : Proves ledger selector880 :=
  PaidTree.accepted (P := test880) (by decide +kernel)

def selector881 : Fin 16 → Fin 99 := ![0,56,1,18,40,22,42,45,7,8,10,11,12,13,14,15]

def test881 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node881 : Proves ledger selector881 :=
  PaidTree.accepted (P := test881) (by decide +kernel)

def selector882 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,45,7,8,10,11,12,13,14,15]

theorem node882 : Proves ledger selector882 := by
  refine divide (g := {2,0,10,9,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node877 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node878 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node879 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node880 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node881 (by decide +kernel)

def selector883 : Fin 16 → Fin 99 := ![0,56,1,18,40,17,42,16,7,8,10,11,12,13,14,15]

theorem node883 : Proves ledger selector883 := by
  refine divide (g := {0,10,2,9,5,4,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node871 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node872 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node873 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node874 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node875 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node876 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node882 (by decide +kernel)

def selector884 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,42,16,7,8,10,11,12,13,14,15]

theorem node884 : Proves ledger selector884 := by
  refine divide (g := {0,10,2,5,9,4,7,1}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node859 (by decide +kernel)
  · exact take_child (i := 10) (t := 56) node860 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node861 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node862 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node863 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node864 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node870 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node883 (by decide +kernel)

def selector885 : Fin 16 → Fin 99 := ![22,51,1,18,40,17,32,16,7,8,10,11,12,13,14,42]

def test885 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node885 : Proves ledger selector885 :=
  PaidTree.accepted (P := test885) (by decide +kernel)

def selector886 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,32,16,7,8,22,11,12,13,14,42]

def test886 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node886 : Proves ledger selector886 :=
  PaidTree.accepted (P := test886) (by decide +kernel)

def selector887 : Fin 16 → Fin 99 := ![0,51,22,18,40,17,32,16,7,8,10,11,12,13,14,42]

def test887 : PaidTree.Plan ledger 16 :=
  (.endCut face162)

theorem node887 : Proves ledger selector887 :=
  PaidTree.accepted (P := test887) (by decide +kernel)

def selector888 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,32,16,7,22,10,11,12,13,14,42]

def test888 : PaidTree.Plan ledger 16 :=
  (.endCut face163)

theorem node888 : Proves ledger selector888 :=
  PaidTree.accepted (P := test888) (by decide +kernel)

def selector889 : Fin 16 → Fin 99 := ![33,51,1,18,40,22,32,16,7,8,10,11,12,13,14,42]

def test889 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node889 : Proves ledger selector889 :=
  PaidTree.accepted (P := test889) (by decide +kernel)

def selector890 : Fin 16 → Fin 99 := ![0,51,1,18,40,22,32,16,7,33,10,11,12,13,14,42]

def test890 : PaidTree.Plan ledger 16 :=
  (.endCut face163)

theorem node890 : Proves ledger selector890 :=
  PaidTree.accepted (P := test890) (by decide +kernel)

def selector891 : Fin 16 → Fin 99 := ![0,51,1,18,40,22,32,16,7,8,33,11,12,13,14,42]

def test891 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node891 : Proves ledger selector891 :=
  PaidTree.accepted (P := test891) (by decide +kernel)

def selector892 : Fin 16 → Fin 99 := ![0,51,33,18,40,22,32,16,7,8,10,11,12,13,14,42]

def test892 : PaidTree.Plan ledger 16 :=
  (.endCut face357)

theorem node892 : Proves ledger selector892 :=
  PaidTree.accepted (P := test892) (by decide +kernel)

def selector893 : Fin 16 → Fin 99 := ![0,51,1,18,40,22,33,16,7,8,10,11,12,13,14,42]

def test893 : PaidTree.Plan ledger 16 :=
  (.endCut face358)

theorem node893 : Proves ledger selector893 :=
  PaidTree.accepted (P := test893) (by decide +kernel)

def selector894 : Fin 16 → Fin 99 := ![0,51,1,18,40,22,32,16,7,8,10,11,12,13,14,42]

theorem node894 : Proves ledger selector894 := by
  refine divide (g := {0,9,10,2,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node889 (by decide +kernel)
  · exact take_child (i := 9) (t := 33) node890 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node891 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node892 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node893 (by decide +kernel)

def selector895 : Fin 16 → Fin 99 := ![0,51,1,18,40,17,32,16,7,8,10,11,12,13,14,42]

theorem node895 : Proves ledger selector895 := by
  refine divide (g := {0,10,2,9,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node885 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node886 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node887 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node888 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node894 (by decide +kernel)

def selector896 : Fin 16 → Fin 99 := ![82,93,1,61,40,17,32,18,7,8,10,11,12,13,14,76]

def test896 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node896 : Proves ledger selector896 :=
  PaidTree.accepted (P := test896) (by decide +kernel)

def selector897 : Fin 16 → Fin 99 := ![0,93,1,61,40,17,32,18,7,82,10,11,12,13,14,76]

def test897 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node897 : Proves ledger selector897 :=
  PaidTree.accepted (P := test897) (by decide +kernel)

def selector898 : Fin 16 → Fin 99 := ![0,93,82,61,40,17,32,18,7,8,10,11,12,13,14,76]

def test898 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node898 : Proves ledger selector898 :=
  PaidTree.accepted (P := test898) (by decide +kernel)

def selector899 : Fin 16 → Fin 99 := ![0,93,1,61,40,17,32,18,7,8,82,11,12,13,14,76]

def test899 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node899 : Proves ledger selector899 :=
  PaidTree.accepted (P := test899) (by decide +kernel)

def selector900 : Fin 16 → Fin 99 := ![22,93,1,61,40,82,32,18,7,8,10,11,12,13,14,76]

def test900 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node900 : Proves ledger selector900 :=
  PaidTree.accepted (P := test900) (by decide +kernel)

def selector901 : Fin 16 → Fin 99 := ![0,93,1,61,40,82,32,18,7,22,10,11,12,13,14,76]

def test901 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node901 : Proves ledger selector901 :=
  PaidTree.accepted (P := test901) (by decide +kernel)

def selector902 : Fin 16 → Fin 99 := ![0,93,22,61,40,82,32,18,7,8,10,11,12,13,14,76]

def test902 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node902 : Proves ledger selector902 :=
  PaidTree.accepted (P := test902) (by decide +kernel)

def selector903 : Fin 16 → Fin 99 := ![0,93,1,22,40,82,32,18,7,8,10,11,12,13,14,76]

def test903 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node903 : Proves ledger selector903 :=
  PaidTree.accepted (P := test903) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
