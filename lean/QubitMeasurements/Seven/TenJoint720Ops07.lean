import QubitMeasurements.Seven.TenJoint720Ops06

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector782 : Fin 15 → Fin 191 := ![0,1,2,48,15,139,19,6,7,9,10,155,12,13,14]

theorem node782 : Proves ledger selector782 := by
  refine divide (g := {0,2,9,8,4}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node759 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node760 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node761 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node762 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node781 (by decide +kernel)

def selector783 : Fin 15 → Fin 191 := ![0,1,16,42,3,15,43,6,7,9,10,11,12,13,14]

def test783 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node783 : Proves ledger selector783 :=
  PaidTree.accepted (P := test783) (by decide +kernel)

def selector784 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,43,6,7,9,10,11,12,13,14]

def test784 : PaidTree.Plan ledger 15 :=
  (.endCut face93)

theorem node784 : Proves ledger selector784 :=
  PaidTree.accepted (P := test784) (by decide +kernel)

def selector785 : Fin 15 → Fin 191 := ![16,1,2,42,3,15,43,6,7,9,10,11,12,13,14]

def test785 : PaidTree.Plan ledger 15 :=
  (.endCut face493)

theorem node785 : Proves ledger selector785 :=
  PaidTree.accepted (P := test785) (by decide +kernel)

def selector786 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,6,7,16,10,11,12,13,14]

def test786 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node786 : Proves ledger selector786 :=
  PaidTree.accepted (P := test786) (by decide +kernel)

def selector787 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,6,16,9,10,11,12,13,14]

def test787 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node787 : Proves ledger selector787 :=
  PaidTree.accepted (P := test787) (by decide +kernel)

def selector788 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,6,7,9,10,11,12,13,14]

theorem node788 : Proves ledger selector788 := by
  refine divide (g := {2,5,0,9,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node783 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node784 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node785 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node786 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node787 (by decide +kernel)

def selector789 : Fin 15 → Fin 191 := ![20,1,2,79,3,19,5,6,7,9,10,11,12,13,14]

def test789 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node789 : Proves ledger selector789 :=
  PaidTree.accepted (P := test789) (by decide +kernel)

def selector790 : Fin 15 → Fin 191 := ![0,1,2,79,3,19,5,6,7,20,10,11,12,13,14]

def test790 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node790 : Proves ledger selector790 :=
  PaidTree.accepted (P := test790) (by decide +kernel)

def selector791 : Fin 15 → Fin 191 := ![0,1,20,79,3,19,5,6,7,9,10,11,12,13,14]

def test791 : PaidTree.Plan ledger 15 :=
  (.fork r1 2 13 (.endCut face192) (.endCut face103))

theorem node791 : Proves ledger selector791 :=
  PaidTree.accepted (P := test791) (by decide +kernel)

def selector792 : Fin 15 → Fin 191 := ![0,1,2,79,3,19,5,6,20,9,10,11,12,13,14]

def test792 : PaidTree.Plan ledger 15 :=
  (.fork r1 8 13 (.endCut face205) (.fork r2 8 13 (.endCut face205) (.endCut face6)))

theorem node792 : Proves ledger selector792 :=
  PaidTree.accepted (P := test792) (by decide +kernel)

def selector793 : Fin 15 → Fin 191 := ![0,1,2,79,3,20,5,6,7,9,10,11,12,13,14]

def test793 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r7 5 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r132 3 7 (.endCut face9) (.fork r38 2 13 (.endCut face192) (.endCut face505))))) (.fork r134 7 5 (.fork r133 5 13 (.endCut face505) (.fork r13 5 11 (.endCut face505) (.endCut face109))) (.fork r132 3 7 (.endCut face9) (.endCut face505)))))

theorem node793 : Proves ledger selector793 :=
  PaidTree.accepted (P := test793) (by decide +kernel)

def selector794 : Fin 15 → Fin 191 := ![0,1,2,79,3,19,5,6,7,9,10,11,12,13,14]

theorem node794 : Proves ledger selector794 := by
  refine divide (g := {0,9,2,8,5}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node789 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node790 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node791 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node792 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node793 (by decide +kernel)

def selector795 : Fin 15 → Fin 191 := ![49,1,2,48,79,19,5,6,7,9,10,11,12,13,14]

def test795 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node795 : Proves ledger selector795 :=
  PaidTree.accepted (P := test795) (by decide +kernel)

def selector796 : Fin 15 → Fin 191 := ![0,1,2,48,79,19,5,6,7,49,10,11,12,13,14]

def test796 : PaidTree.Plan ledger 15 :=
  (.endCut face501)

theorem node796 : Proves ledger selector796 :=
  PaidTree.accepted (P := test796) (by decide +kernel)

def selector797 : Fin 15 → Fin 191 := ![0,1,49,48,79,19,5,6,7,9,10,11,12,13,14]

def test797 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face192) (.fork r28 2 11 (.endCut face192) (.fork r29 2 1 (.endCut face192) (.endCut face503))))

theorem node797 : Proves ledger selector797 :=
  PaidTree.accepted (P := test797) (by decide +kernel)

def selector798 : Fin 15 → Fin 191 := ![0,1,2,48,79,19,5,6,49,9,10,11,12,13,14]

def test798 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 11 (.endCut face537) (.fork r51 8 13 (.endCut face537) (.fork r30 8 12 (.endCut face537) (.endCut face296))))

theorem node798 : Proves ledger selector798 :=
  PaidTree.accepted (P := test798) (by decide +kernel)

def selector799 : Fin 15 → Fin 191 := ![20,1,2,49,79,19,5,6,7,9,10,11,12,13,14]

def test799 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node799 : Proves ledger selector799 :=
  PaidTree.accepted (P := test799) (by decide +kernel)

def selector800 : Fin 15 → Fin 191 := ![0,1,2,49,79,19,5,6,7,20,10,11,12,13,14]

def test800 : PaidTree.Plan ledger 15 :=
  (.endCut face501)

theorem node800 : Proves ledger selector800 :=
  PaidTree.accepted (P := test800) (by decide +kernel)

def selector801 : Fin 15 → Fin 191 := ![0,1,20,49,79,19,5,6,7,9,10,11,12,13,14]

def test801 : PaidTree.Plan ledger 15 :=
  (.fork r67 2 1 (.fork r51 3 13 (.endCut face192) (.fork r71 1 3 (.endCut face503) (.endCut face192))) (.fork r1 2 13 (.endCut face503) (.endCut face504)))

theorem node801 : Proves ledger selector801 :=
  PaidTree.accepted (P := test801) (by decide +kernel)

def selector802 : Fin 15 → Fin 191 := ![0,1,2,49,79,19,5,6,20,9,10,11,12,13,14]

def test802 : PaidTree.Plan ledger 15 :=
  (.fork r1 8 13 (.fork r28 3 11 (.endCut face537) (.fork r51 3 13 (.endCut face537) (.fork r30 3 12 (.endCut face537) (.endCut face296)))) (.fork r30 3 12 (.endCut face128) (.fork r28 3 11 (.endCut face128) (.endCut face186))))

theorem node802 : Proves ledger selector802 :=
  PaidTree.accepted (P := test802) (by decide +kernel)

def selector803 : Fin 15 → Fin 191 := ![0,1,2,49,79,20,5,6,7,9,10,11,12,13,14]

def test803 : PaidTree.Plan ledger 15 :=
  (.fork r51 3 13 (.fork r4 0 13 (.endCut face465) (.fork r7 5 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r52 0 3 (.endCut face465) (.fork r132 4 7 (.endCut face9) (.fork r38 2 13 (.endCut face192) (.endCut face505)))))) (.fork r136 5 7 (.fork r132 4 7 (.endCut face9) (.fork r52 0 3 (.endCut face465) (.endCut face505))) (.fork r135 5 3 (.fork r52 0 3 (.endCut face465) (.endCut face505)) (.fork r13 5 11 (.endCut face505) (.fork r133 5 13 (.endCut face505) (.endCut face109))))))) (.fork r29 3 1 (.fork r135 5 13 (.fork r132 4 7 (.endCut face9) (.fork r52 0 13 (.endCut face465) (.endCut face505))) (.fork r132 4 7 (.endCut face203) (.fork r13 5 11 (.endCut face505) (.endCut face109)))) (.fork r28 3 11 (.fork r135 5 13 (.fork r132 4 7 (.endCut face9) (.fork r52 0 13 (.endCut face465) (.endCut face505))) (.fork r132 4 7 (.endCut face203) (.fork r13 5 11 (.endCut face505) (.endCut face109)))) (.fork r138 7 3 (.fork r54 3 13 (.fork r135 5 13 (.fork r52 0 13 (.endCut face465) (.endCut face505)) (.endCut face109)) (.fork r30 3 12 (.endCut face109) (.fork r34 3 14 (.endCut face109) (.fork r137 3 13 (.endCut face109) (.endCut face183))))) (.fork r136 5 7 (.fork r132 4 7 (.endCut face9) (.fork r52 0 13 (.endCut face465) (.endCut face505))) (.fork r52 0 13 (.endCut face465) (.endCut face513)))))))

theorem node803 : Proves ledger selector803 :=
  PaidTree.accepted (P := test803) (by decide +kernel)

def selector804 : Fin 15 → Fin 191 := ![0,1,2,49,79,19,5,6,7,9,10,11,12,13,14]

theorem node804 : Proves ledger selector804 := by
  refine divide (g := {0,9,2,8,5}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node799 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node800 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node801 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node802 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node803 (by decide +kernel)

def selector805 : Fin 15 → Fin 191 := ![0,1,2,48,79,19,5,6,7,9,10,11,12,13,14]

theorem node805 : Proves ledger selector805 := by
  refine divide (g := {0,9,2,8,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node795 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node796 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node797 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node798 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node804 (by decide +kernel)

def selector806 : Fin 15 → Fin 191 := ![16,1,2,79,3,15,19,6,7,9,10,11,12,18,14]

def test806 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node806 : Proves ledger selector806 :=
  PaidTree.accepted (P := test806) (by decide +kernel)

def selector807 : Fin 15 → Fin 191 := ![0,1,16,79,3,15,19,6,7,9,10,11,12,18,14]

def test807 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node807 : Proves ledger selector807 :=
  PaidTree.accepted (P := test807) (by decide +kernel)

def selector808 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,6,7,16,10,11,12,18,14]

def test808 : PaidTree.Plan ledger 15 :=
  (.endCut face514)

theorem node808 : Proves ledger selector808 :=
  PaidTree.accepted (P := test808) (by decide +kernel)

def selector809 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,6,16,9,10,11,12,18,14]

def test809 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.fork r94 0 11 (.endCut face465) (.fork r139 8 11 (.endCut face29) (.fork r6 8 13 (.endCut face29) (.fork r9 8 14 (.endCut face29) (.fork r10 8 7 (.endCut face29) (.fork r8 8 12 (.endCut face29) (.endCut face121))))))))

theorem node809 : Proves ledger selector809 :=
  PaidTree.accepted (P := test809) (by decide +kernel)

def selector810 : Fin 15 → Fin 191 := ![20,1,2,79,3,16,19,6,7,9,10,11,12,18,14]

def test810 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node810 : Proves ledger selector810 :=
  PaidTree.accepted (P := test810) (by decide +kernel)

def selector811 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,6,7,20,10,11,12,18,14]

def test811 : PaidTree.Plan ledger 15 :=
  (.endCut face515)

theorem node811 : Proves ledger selector811 :=
  PaidTree.accepted (P := test811) (by decide +kernel)

def selector812 : Fin 15 → Fin 191 := ![0,1,20,79,3,16,19,6,7,9,10,11,12,18,14]

def test812 : PaidTree.Plan ledger 15 :=
  (.fork r67 2 1 (.endCut face101) (.endCut face19))

theorem node812 : Proves ledger selector812 :=
  PaidTree.accepted (P := test812) (by decide +kernel)

def selector813 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,20,6,7,9,10,11,12,18,14]

def test813 : PaidTree.Plan ledger 15 :=
  (.fork r7 6 13 (.fork r3 0 13 (.endCut face465) (.fork r140 7 5 (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r132 3 7 (.endCut face9) (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505)))))) (.fork r140 7 5 (.fork r13 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r133 6 13 (.endCut face627) (.fork r127 6 14 (.endCut face627) (.fork r0 6 12 (.endCut face627) (.endCut face176))))) (.fork r132 3 7 (.endCut face203) (.fork r13 6 11 (.endCut face505) (.endCut face521)))))

theorem node813 : Proves ledger selector813 :=
  PaidTree.accepted (P := test813) (by decide +kernel)

def selector814 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,6,20,9,10,11,12,18,14]

def test814 : PaidTree.Plan ledger 15 :=
  (.fork r145 6 5 (.fork r144 6 13 (.fork r7 8 13 (.fork r5 5 1 (.endCut face29) (.endCut face222)) (.fork r13 8 11 (.endCut face524) (.fork r142 5 2 (.fork r141 5 1 (.endCut face6) (.endCut face526)) (.endCut face527)))) (.fork r143 6 11 (.fork r13 8 11 (.endCut face524) (.fork r127 8 14 (.endCut face524) (.fork r5 5 1 (.endCut face6) (.fork r136 8 7 (.endCut face222) (.endCut face167))))) (.fork r43 6 14 (.fork r127 8 14 (.endCut face524) (.fork r5 5 1 (.endCut face6) (.fork r136 8 7 (.endCut face222) (.endCut face167)))) (.fork r42 6 12 (.fork r0 8 12 (.endCut face524) (.endCut face529)) (.fork r10 5 7 (.fork r44 4 6 (.endCut face534) (.endCut face534)) (.endCut face531)))))) (.fork r144 5 13 (.fork r7 8 13 (.endCut face29) (.endCut face6)) (.fork r143 5 11 (.endCut face6) (.fork r42 5 12 (.endCut face6) (.endCut face534)))))

theorem node814 : Proves ledger selector814 :=
  PaidTree.accepted (P := test814) (by decide +kernel)

def selector815 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,6,7,9,10,11,12,18,14]

theorem node815 : Proves ledger selector815 := by
  refine divide (g := {0,9,2,6,8}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node810 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node811 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node812 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node813 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node814 (by decide +kernel)

def selector816 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,6,7,9,10,11,12,18,14]

theorem node816 : Proves ledger selector816 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node806 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node807 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node808 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node809 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node815 (by decide +kernel)

def selector817 : Fin 15 → Fin 191 := ![16,1,2,48,79,15,19,6,7,9,10,11,12,13,14]

def test817 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node817 : Proves ledger selector817 :=
  PaidTree.accepted (P := test817) (by decide +kernel)

def selector818 : Fin 15 → Fin 191 := ![0,1,16,48,79,15,19,6,7,9,10,11,12,13,14]

def test818 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node818 : Proves ledger selector818 :=
  PaidTree.accepted (P := test818) (by decide +kernel)

def selector819 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,6,7,16,10,11,12,13,14]

def test819 : PaidTree.Plan ledger 15 :=
  (.fork r5 9 1 (.endCut face694) (.endCut face535))

theorem node819 : Proves ledger selector819 :=
  PaidTree.accepted (P := test819) (by decide +kernel)

def selector820 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,6,16,9,10,11,12,13,14]

def test820 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.fork r11 8 11 (.endCut face29) (.fork r18 1 14 (.fork r15 8 13 (.endCut face29) (.endCut face171)) (.fork r20 1 13 (.fork r15 8 13 (.endCut face29) (.endCut face171)) (.endCut face171)))))

theorem node820 : Proves ledger selector820 :=
  PaidTree.accepted (P := test820) (by decide +kernel)

def selector821 : Fin 15 → Fin 191 := ![49,1,2,48,79,16,19,6,7,9,10,11,12,18,14]

def test821 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node821 : Proves ledger selector821 :=
  PaidTree.accepted (P := test821) (by decide +kernel)

def selector822 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,6,7,49,10,11,12,18,14]

def test822 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node822 : Proves ledger selector822 :=
  PaidTree.accepted (P := test822) (by decide +kernel)

def selector823 : Fin 15 → Fin 191 := ![0,1,49,48,79,16,19,6,7,9,10,11,12,18,14]

def test823 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face101) (.fork r147 2 5 (.fork r146 2 1 (.endCut face101) (.endCut face294)) (.fork r71 1 2 (.endCut face294) (.fork r146 5 1 (.endCut face101) (.endCut face294)))))

theorem node823 : Proves ledger selector823 :=
  PaidTree.accepted (P := test823) (by decide +kernel)

def selector824 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,6,49,9,10,11,12,18,14]

def test824 : PaidTree.Plan ledger 15 :=
  (.fork r149 5 3 (.fork r148 5 11 (.fork r28 8 11 (.endCut face29) (.fork r30 8 12 (.endCut face29) (.endCut face296))) (.fork r30 8 12 (.endCut face537) (.endCut face296))) (.fork r28 8 11 (.fork r11 5 11 (.endCut face537) (.fork r5 5 1 (.endCut face537) (.endCut face174))) (.fork r5 5 1 (.fork r30 8 12 (.endCut face537) (.endCut face296)) (.endCut face174))))

theorem node824 : Proves ledger selector824 :=
  PaidTree.accepted (P := test824) (by decide +kernel)

def selector825 : Fin 15 → Fin 191 := ![20,1,2,49,79,16,19,6,7,9,10,11,12,26,14]

def test825 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node825 : Proves ledger selector825 :=
  PaidTree.accepted (P := test825) (by decide +kernel)

def selector826 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,6,7,20,10,11,12,26,14]

def test826 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node826 : Proves ledger selector826 :=
  PaidTree.accepted (P := test826) (by decide +kernel)

def selector827 : Fin 15 → Fin 191 := ![0,1,20,49,79,16,19,6,7,9,10,11,12,26,14]

def test827 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.fork r30 3 12 (.endCut face103) (.endCut face127)) (.endCut face477))

theorem node827 : Proves ledger selector827 :=
  PaidTree.accepted (P := test827) (by decide +kernel)

def selector828 : Fin 15 → Fin 191 := ![85,1,2,50,79,65,162,6,7,9,10,11,12,26,14]

def test828 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node828 : Proves ledger selector828 :=
  PaidTree.accepted (P := test828) (by decide +kernel)

def selector829 : Fin 15 → Fin 191 := ![0,1,2,50,79,65,162,6,7,85,10,11,12,26,14]

def test829 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node829 : Proves ledger selector829 :=
  PaidTree.accepted (P := test829) (by decide +kernel)

def selector830 : Fin 15 → Fin 191 := ![0,1,85,50,79,65,162,6,7,9,10,11,12,26,14]

def test830 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node830 : Proves ledger selector830 :=
  PaidTree.accepted (P := test830) (by decide +kernel)

def selector831 : Fin 15 → Fin 191 := ![0,1,2,50,85,65,162,6,7,9,10,11,12,26,14]

def test831 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node831 : Proves ledger selector831 :=
  PaidTree.accepted (P := test831) (by decide +kernel)

def selector832 : Fin 15 → Fin 191 := ![0,1,2,50,79,65,162,6,85,9,10,11,12,26,14]

def test832 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node832 : Proves ledger selector832 :=
  PaidTree.accepted (P := test832) (by decide +kernel)

def selector833 : Fin 15 → Fin 191 := ![0,1,2,50,79,65,162,6,7,9,10,11,12,26,14]

theorem node833 : Proves ledger selector833 := by
  refine divide (g := {0,9,2,4,8}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node828 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node829 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node830 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node831 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node832 (by decide +kernel)

def selector834 : Fin 15 → Fin 191 := ![85,166,2,52,79,16,83,162,7,9,10,11,12,26,14]

def test834 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node834 : Proves ledger selector834 :=
  PaidTree.accepted (P := test834) (by decide +kernel)

def selector835 : Fin 15 → Fin 191 := ![0,166,85,52,79,16,83,162,7,9,10,11,12,26,14]

def test835 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node835 : Proves ledger selector835 :=
  PaidTree.accepted (P := test835) (by decide +kernel)

def selector836 : Fin 15 → Fin 191 := ![0,166,2,52,79,16,83,162,7,85,10,11,12,26,14]

def test836 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node836 : Proves ledger selector836 :=
  PaidTree.accepted (P := test836) (by decide +kernel)

def selector837 : Fin 15 → Fin 191 := ![0,166,2,52,85,16,83,162,7,9,10,11,12,26,14]

def test837 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node837 : Proves ledger selector837 :=
  PaidTree.accepted (P := test837) (by decide +kernel)

def selector838 : Fin 15 → Fin 191 := ![0,166,2,52,79,16,83,162,85,9,10,11,12,26,14]

def test838 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node838 : Proves ledger selector838 :=
  PaidTree.accepted (P := test838) (by decide +kernel)

def selector839 : Fin 15 → Fin 191 := ![0,166,2,52,79,16,83,162,7,9,10,11,12,26,14]

theorem node839 : Proves ledger selector839 := by
  refine divide (g := {0,2,9,4,8}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node834 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node835 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node836 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node837 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node838 (by decide +kernel)

def selector840 : Fin 15 → Fin 191 := ![85,50,2,154,79,28,162,6,7,9,10,52,12,26,14]

def test840 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node840 : Proves ledger selector840 :=
  PaidTree.accepted (P := test840) (by decide +kernel)

def selector841 : Fin 15 → Fin 191 := ![0,50,2,154,79,28,162,6,7,85,10,52,12,26,14]

def test841 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node841 : Proves ledger selector841 :=
  PaidTree.accepted (P := test841) (by decide +kernel)

def selector842 : Fin 15 → Fin 191 := ![0,50,85,154,79,28,162,6,7,9,10,52,12,26,14]

def test842 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node842 : Proves ledger selector842 :=
  PaidTree.accepted (P := test842) (by decide +kernel)

def selector843 : Fin 15 → Fin 191 := ![0,50,2,154,79,28,162,6,85,9,10,52,12,26,14]

def test843 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node843 : Proves ledger selector843 :=
  PaidTree.accepted (P := test843) (by decide +kernel)

def selector844 : Fin 15 → Fin 191 := ![0,50,2,154,85,28,162,6,7,9,10,52,12,26,14]

def test844 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node844 : Proves ledger selector844 :=
  PaidTree.accepted (P := test844) (by decide +kernel)

def selector845 : Fin 15 → Fin 191 := ![0,50,2,154,79,28,162,6,7,9,10,52,12,26,14]

theorem node845 : Proves ledger selector845 := by
  refine divide (g := {0,9,2,8,4}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node840 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node841 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node842 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node843 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node844 (by decide +kernel)

def selector846 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,20,6,7,9,10,11,12,26,14]

def test846 : PaidTree.Plan ledger 15 :=
  (.fork r29 3 1 (.fork r136 6 7 (.fork r40 5 13 (.proved selector833 node833) (.fork r140 7 5 (.fork r47 1 5 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face505)) (.fork r132 4 7 (.endCut face9) (.endCut face505)))) (.fork r41 6 13 (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r13 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r127 6 14 (.endCut face627) (.fork r0 6 12 (.endCut face627) (.endCut face176)))))) (.fork r28 3 11 (.fork r134 7 6 (.fork r41 6 13 (.fork r150 13 1 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.proved selector839 node839)) (.fork r13 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r151 2 13 (.endCut face167) (.endCut face167)))) (.fork r63 2 5 (.endCut face549) (.fork r132 4 7 (.endCut face478) (.fork r39 0 13 (.endCut face465) (.endCut face550))))) (.fork r122 3 7 (.fork r134 7 6 (.fork r41 6 13 (.fork r152 1 13 (.fork r39 0 13 (.endCut face465) (.endCut face663)) (.endCut face627)) (.endCut face167)) (.fork r140 7 5 (.fork r150 13 1 (.endCut face627) (.fork r39 0 13 (.endCut face465) (.endCut face663))) (.proved selector845 node845))) (.fork r152 1 13 (.fork r48 3 13 (.fork r41 6 13 (.fork r39 0 13 (.endCut face465) (.endCut face663)) (.endCut face167)) (.fork r30 3 12 (.endCut face167) (.fork r34 3 14 (.endCut face167) (.endCut face154)))) (.fork r34 3 14 (.endCut face167) (.endCut face154))))))

theorem node846 : Proves ledger selector846 :=
  PaidTree.accepted (P := test846) (by decide +kernel)

def selector847 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,6,20,9,10,11,12,26,14]

def test847 : PaidTree.Plan ledger 15 :=
  (.fork r13 8 11 (.fork r11 5 11 (.fork r28 3 11 (.endCut face29) (.fork r30 3 12 (.endCut face29) (.endCut face296))) (.fork r5 5 1 (.fork r30 3 12 (.endCut face29) (.endCut face296)) (.endCut face174))) (.fork r5 5 1 (.fork r30 3 12 (.endCut face128) (.endCut face186)) (.endCut face554)))

theorem node847 : Proves ledger selector847 :=
  PaidTree.accepted (P := test847) (by decide +kernel)

def selector848 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,6,7,9,10,11,12,26,14]

theorem node848 : Proves ledger selector848 := by
  refine divide (g := {0,9,2,6,8}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node825 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node826 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node827 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node846 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node847 (by decide +kernel)

def selector849 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,6,7,9,10,11,12,18,14]

def test849 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.proved selector848 node848))

theorem node849 : Proves ledger selector849 :=
  PaidTree.accepted (P := test849) (by decide +kernel)

def selector850 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,6,7,9,10,11,12,18,14]

theorem node850 : Proves ledger selector850 := by
  refine divide (g := {0,9,2,8,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node821 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node822 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node823 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node824 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node849 (by decide +kernel)

def selector851 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,6,7,9,10,11,12,13,14]

def test851 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector850 node850))

theorem node851 : Proves ledger selector851 :=
  PaidTree.accepted (P := test851) (by decide +kernel)

def selector852 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,6,7,9,10,11,12,13,14]

theorem node852 : Proves ledger selector852 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node817 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node818 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node819 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node820 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node851 (by decide +kernel)

def selector853 : Fin 15 → Fin 191 := ![168,1,2,43,3,15,79,6,7,9,10,11,12,13,14]

def test853 : PaidTree.Plan ledger 15 :=
  (.endCut face493)

theorem node853 : Proves ledger selector853 :=
  PaidTree.accepted (P := test853) (by decide +kernel)

def selector854 : Fin 15 → Fin 191 := ![0,1,168,43,3,15,79,6,7,9,10,11,12,13,14]

def test854 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node854 : Proves ledger selector854 :=
  PaidTree.accepted (P := test854) (by decide +kernel)

def selector855 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,6,7,168,10,11,12,13,14]

def test855 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node855 : Proves ledger selector855 :=
  PaidTree.accepted (P := test855) (by decide +kernel)

def selector856 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,6,168,9,10,11,12,13,14]

def test856 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node856 : Proves ledger selector856 :=
  PaidTree.accepted (P := test856) (by decide +kernel)

def selector857 : Fin 15 → Fin 191 := ![0,1,16,43,3,15,168,6,7,9,10,11,12,13,14]

def test857 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node857 : Proves ledger selector857 :=
  PaidTree.accepted (P := test857) (by decide +kernel)

def selector858 : Fin 15 → Fin 191 := ![0,1,2,43,3,16,168,6,7,9,10,11,12,13,14]

def test858 : PaidTree.Plan ledger 15 :=
  (.endCut face93)

theorem node858 : Proves ledger selector858 :=
  PaidTree.accepted (P := test858) (by decide +kernel)

def selector859 : Fin 15 → Fin 191 := ![16,1,2,43,3,15,168,6,7,9,10,11,12,13,14]

def test859 : PaidTree.Plan ledger 15 :=
  (.endCut face493)

theorem node859 : Proves ledger selector859 :=
  PaidTree.accepted (P := test859) (by decide +kernel)

def selector860 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,168,6,7,16,10,11,12,13,14]

def test860 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node860 : Proves ledger selector860 :=
  PaidTree.accepted (P := test860) (by decide +kernel)

def selector861 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,168,6,16,9,10,11,12,13,14]

def test861 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node861 : Proves ledger selector861 :=
  PaidTree.accepted (P := test861) (by decide +kernel)

def selector862 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,168,6,7,9,10,11,12,13,14]

theorem node862 : Proves ledger selector862 := by
  refine divide (g := {2,5,0,9,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node857 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node858 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node859 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node860 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node861 (by decide +kernel)

def selector863 : Fin 15 → Fin 191 := ![16,1,2,168,3,15,79,6,7,9,10,11,12,13,14]

def test863 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node863 : Proves ledger selector863 :=
  PaidTree.accepted (P := test863) (by decide +kernel)

def selector864 : Fin 15 → Fin 191 := ![0,1,16,168,3,15,79,6,7,9,10,11,12,13,14]

def test864 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node864 : Proves ledger selector864 :=
  PaidTree.accepted (P := test864) (by decide +kernel)

def selector865 : Fin 15 → Fin 191 := ![0,1,2,168,3,15,79,6,7,16,10,11,12,13,14]

def test865 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node865 : Proves ledger selector865 :=
  PaidTree.accepted (P := test865) (by decide +kernel)

def selector866 : Fin 15 → Fin 191 := ![0,1,2,168,3,15,79,6,16,9,10,11,12,13,14]

def test866 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.fork r15 8 13 (.endCut face29) (.endCut face222)))

theorem node866 : Proves ledger selector866 :=
  PaidTree.accepted (P := test866) (by decide +kernel)

def selector867 : Fin 15 → Fin 191 := ![0,1,2,168,3,16,79,6,7,9,10,11,12,13,14]

def test867 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r154 13 5 (.fork r140 7 5 (.fork r94 0 11 (.endCut face465) (.fork r153 5 13 (.fork r78 0 13 (.endCut face465) (.endCut face505)) (.endCut face627))) (.fork r132 6 7 (.endCut face9) (.fork r78 0 13 (.endCut face465) (.endCut face505)))) (.fork r3 0 13 (.endCut face465) (.fork r132 6 7 (.endCut face9) (.fork r39 0 13 (.endCut face465) (.fork r78 0 5 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))))))))

theorem node867 : Proves ledger selector867 :=
  PaidTree.accepted (P := test867) (by decide +kernel)

def selector868 : Fin 15 → Fin 191 := ![0,1,2,168,3,15,79,6,7,9,10,11,12,13,14]

theorem node868 : Proves ledger selector868 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node863 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node864 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node865 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node866 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node867 (by decide +kernel)

def selector869 : Fin 15 → Fin 191 := ![0,168,16,43,3,15,161,6,7,9,10,11,12,13,14]

def test869 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node869 : Proves ledger selector869 :=
  PaidTree.accepted (P := test869) (by decide +kernel)

def selector870 : Fin 15 → Fin 191 := ![16,168,2,43,3,15,161,6,7,9,10,11,12,13,14]

def test870 : PaidTree.Plan ledger 15 :=
  (.endCut face493)

theorem node870 : Proves ledger selector870 :=
  PaidTree.accepted (P := test870) (by decide +kernel)

def selector871 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,161,6,7,16,10,11,12,13,14]

def test871 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node871 : Proves ledger selector871 :=
  PaidTree.accepted (P := test871) (by decide +kernel)

def selector872 : Fin 15 → Fin 191 := ![0,168,45,43,3,16,161,6,7,9,10,11,12,13,14]

def test872 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node872 : Proves ledger selector872 :=
  PaidTree.accepted (P := test872) (by decide +kernel)

def selector873 : Fin 15 → Fin 191 := ![45,168,2,43,3,16,161,6,7,9,10,11,12,13,14]

def test873 : PaidTree.Plan ledger 15 :=
  (.endCut face493)

theorem node873 : Proves ledger selector873 :=
  PaidTree.accepted (P := test873) (by decide +kernel)

def selector874 : Fin 15 → Fin 191 := ![0,168,2,43,3,16,161,6,7,45,10,11,12,13,14]

def test874 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node874 : Proves ledger selector874 :=
  PaidTree.accepted (P := test874) (by decide +kernel)

def selector875 : Fin 15 → Fin 191 := ![0,168,2,43,3,16,161,6,45,9,10,11,12,13,14]

def test875 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node875 : Proves ledger selector875 :=
  PaidTree.accepted (P := test875) (by decide +kernel)

def selector876 : Fin 15 → Fin 191 := ![0,168,2,45,3,16,161,6,7,9,10,11,12,13,14]

def test876 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node876 : Proves ledger selector876 :=
  PaidTree.accepted (P := test876) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
