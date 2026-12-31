import QubitMeasurements.Seven.TenJoint2745Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector132 : Fin 15 → Fin 81 := ![0,1,2,54,41,5,48,7,50,9,10,11,12,13,14]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {7,0,6,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node128 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node129 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node130 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node131 (by decide +kernel)

def selector133 : Fin 15 → Fin 81 := ![0,54,2,18,41,5,48,7,50,9,10,11,12,13,14]

def test133 : PaidTree.Plan ledger 15 :=
  (.endCut face73)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 15 → Fin 81 := ![0,1,2,18,41,5,48,7,50,9,10,11,12,13,14]

theorem node134 : Proves ledger selector134 := by
  refine divide (g := {7,9,0,2,3,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 54) node120 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node125 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node126 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node127 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node132 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node133 (by decide +kernel)

def selector135 : Fin 15 → Fin 81 := ![0,1,41,18,34,5,48,7,50,9,10,11,12,13,14]

def test135 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 15 → Fin 81 := ![0,1,2,18,34,5,48,7,50,9,10,11,12,13,14]

theorem node136 : Proves ledger selector136 := by
  refine divide (g := {7,4,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 41) node119 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node134 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node135 (by decide +kernel)

def selector137 : Fin 15 → Fin 81 := ![0,1,2,18,48,5,6,54,50,9,10,11,12,13,14]

def test137 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 15 → Fin 81 := ![54,1,2,18,48,5,6,7,50,9,10,11,12,13,14]

def test138 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 15 → Fin 81 := ![0,1,2,18,48,5,6,7,50,54,10,11,12,13,14]

def test139 : PaidTree.Plan ledger 15 :=
  (.fork r30 10 4 (.fork r29 12 4 (.endCut face75) (.endCut face121)) (.endCut face121))

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 15 → Fin 81 := ![0,1,54,18,48,5,6,7,50,9,10,11,12,13,14]

def test140 : PaidTree.Plan ledger 15 :=
  (.endCut face25)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 15 → Fin 81 := ![0,1,2,54,48,5,6,19,50,9,10,11,12,13,14]

def test141 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 15 → Fin 81 := ![19,1,2,54,48,5,6,7,50,9,10,11,12,13,14]

def test142 : PaidTree.Plan ledger 15 :=
  (.endCut face74)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 15 → Fin 81 := ![0,1,2,54,19,5,6,7,50,9,10,11,12,13,14]

def test143 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 15 → Fin 81 := ![0,1,19,54,48,5,6,7,50,9,10,11,12,13,14]

def test144 : PaidTree.Plan ledger 15 :=
  (.fork r31 12 2 (.endCut face140) (.endCut face25))

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 15 → Fin 81 := ![0,1,2,54,48,5,6,7,50,9,10,11,12,13,14]

theorem node145 : Proves ledger selector145 := by
  refine divide (g := {7,0,4,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node141 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node142 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node143 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node144 (by decide +kernel)

def selector146 : Fin 15 → Fin 81 := ![0,54,2,18,48,5,6,7,50,9,10,11,12,13,14]

def test146 : PaidTree.Plan ledger 15 :=
  (.endCut face73)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 15 → Fin 81 := ![0,1,2,18,48,5,6,7,50,9,10,11,12,13,14]

theorem node147 : Proves ledger selector147 := by
  refine divide (g := {7,0,9,2,3,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 54) node137 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node138 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node139 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node140 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node145 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node146 (by decide +kernel)

def selector148 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,50,40,49,9,10,11,12,13,14]

def test148 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 15 → Fin 81 := ![0,1,40,15,34,5,50,7,49,9,10,11,12,13,14]

def test149 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 15 → Fin 81 := ![40,1,2,15,34,5,50,7,49,9,10,11,12,13,14]

def test150 : PaidTree.Plan ledger 15 :=
  (.endCut face78)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 15 → Fin 81 := ![0,1,2,40,34,5,50,41,49,9,10,11,12,13,14]

def test151 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 15 → Fin 81 := ![0,1,2,40,41,5,50,7,49,9,10,11,12,13,14]

def test152 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 15 → Fin 81 := ![0,1,41,40,34,5,50,7,49,9,10,11,12,13,14]

def test153 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 15 → Fin 81 := ![0,1,2,40,34,5,50,7,49,9,10,11,12,13,14]

theorem node154 : Proves ledger selector154 := by
  refine divide (g := {7,4,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 41) node151 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node152 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node153 (by decide +kernel)

def selector155 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,50,7,49,9,10,11,12,13,14]

theorem node155 : Proves ledger selector155 := by
  refine divide (g := {7,2,0,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 40) node148 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node149 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node150 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node154 (by decide +kernel)

def selector156 : Fin 15 → Fin 81 := ![0,1,47,15,49,5,6,7,8,9,10,11,12,13,14]

def test156 : PaidTree.Plan ledger 15 :=
  (.endCut face25)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 15 → Fin 81 := ![0,1,2,47,49,5,6,7,8,9,10,11,12,13,14]

def test157 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 15 → Fin 81 := ![47,1,2,15,49,5,6,7,8,9,10,11,12,13,14]

def test158 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,47,8,9,10,11,12,13,14]

def test159 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 15 → Fin 81 := ![0,1,2,16,49,5,6,7,47,9,10,11,12,13,14]

def test160 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,60,47,17,10,11,12,13,14]

def test161 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 15 → Fin 81 := ![0,1,60,15,49,5,6,7,47,17,10,11,12,13,14]

def test162 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 15 → Fin 81 := ![60,1,2,15,49,5,6,7,47,17,10,11,12,13,14]

def test163 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 15 → Fin 81 := ![0,1,2,60,49,5,6,7,47,17,10,11,12,13,14]

def test164 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 15 → Fin 81 := ![0,1,2,15,60,5,6,7,47,17,10,11,12,13,14]

def test165 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,7,47,17,10,11,12,13,14]

theorem node166 : Proves ledger selector166 := by
  refine divide (g := {7,2,0,3,4}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 60) node161 (by decide +kernel)
  · exact take_child (i := 2) (t := 60) node162 (by decide +kernel)
  · exact take_child (i := 0) (t := 60) node163 (by decide +kernel)
  · exact take_child (i := 3) (t := 60) node164 (by decide +kernel)
  · exact take_child (i := 4) (t := 60) node165 (by decide +kernel)

def selector167 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,7,47,16,10,11,12,13,14]

def test167 : PaidTree.Plan ledger 15 :=
  (.fork r3 9 1 (.proved selector166 node166) (.fork r2 9 1 (.endCut face121) (.endCut face145)))

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,16,47,9,10,11,12,13,14]

def test168 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 15 → Fin 81 := ![16,1,2,15,49,5,6,7,47,9,10,11,12,13,14]

def test169 : PaidTree.Plan ledger 15 :=
  (.fork r32 7 0 (.endCut face82) (.endCut face83))

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 15 → Fin 81 := ![0,1,16,15,49,5,6,7,47,9,10,11,12,13,14]

def test170 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 1 (.endCut face25) (.fork r34 12 2 (.fork r33 5 2 (.endCut face97) (.fork r11 6 3 (.endCut face70) (.endCut face97))) (.endCut face25)))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,7,47,9,10,11,12,13,14]

theorem node171 : Proves ledger selector171 := by
  refine divide (g := {3,9,7,0,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 16) node160 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node167 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node168 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node169 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node170 (by decide +kernel)

def selector172 : Fin 15 → Fin 81 := ![0,1,2,15,49,5,6,7,8,9,10,11,12,13,14]

theorem node172 : Proves ledger selector172 := by
  refine divide (g := {2,3,0,7,8}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 47) node156 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node157 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node158 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node159 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node171 (by decide +kernel)

def selector173 : Fin 15 → Fin 81 := ![0,1,2,15,34,5,6,7,8,9,10,11,12,13,14]

def test173 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 4 (.fork r24 8 6 (.fork r11 6 3 (.proved selector118 node118) (.fork r27 6 4 (.proved selector136 node136) (.proved selector147 node147))) (.proved selector155 node155)) (.proved selector172 node172))

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 15 → Fin 81 := ![16,1,2,15,4,40,6,7,49,34,10,11,12,13,14]

def test174 : PaidTree.Plan ledger 15 :=
  (.endCut face49)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 15 → Fin 81 := ![16,1,40,15,4,36,6,7,49,34,10,11,12,13,14]

def test175 : PaidTree.Plan ledger 15 :=
  (.fork r15 1 0 (.endCut face58) (.endCut face85))

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 15 → Fin 81 := ![16,1,2,15,4,36,6,40,49,34,10,11,12,13,14]

def test176 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 1 (.fork r21 7 1 (.endCut face0) (.fork r25 13 1 (.endCut face54) (.endCut face59))) (.endCut face59))

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 15 → Fin 81 := ![16,1,2,15,4,36,6,7,49,34,10,11,12,13,14]

theorem node177 : Proves ledger selector177 := by
  refine divide (g := {5,2,7}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 40) node174 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node175 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node176 (by decide +kernel)

def selector178 : Fin 15 → Fin 81 := ![0,1,2,15,4,36,6,7,49,16,10,11,12,13,14]

def test178 : PaidTree.Plan ledger 15 :=
  (.fork r3 9 1 (.endCut face60) (.endCut face61))

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 15 → Fin 81 := ![0,1,2,15,4,36,6,16,49,34,10,11,12,13,14]

def test179 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.endCut face0) (.endCut face59))

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 15 → Fin 81 := ![0,1,16,15,4,36,6,7,49,34,10,11,12,13,14]

def test180 : PaidTree.Plan ledger 15 :=
  (.fork r34 12 2 (.fork r3 2 1 (.endCut face50) (.endCut face58)) (.endCut face52))

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 15 → Fin 81 := ![0,1,2,15,4,36,6,7,49,34,10,11,12,13,14]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {0,9,7,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node177 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node178 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node179 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node180 (by decide +kernel)

def selector182 : Fin 15 → Fin 81 := ![0,1,2,15,4,36,6,7,8,34,10,11,12,13,14]

def test182 : PaidTree.Plan ledger 15 :=
  (.fork r35 9 8 (.endCut face60) (.proved selector181 node181))

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 15 → Fin 81 := ![0,1,2,15,36,5,6,17,8,34,10,11,12,13,14]

def test183 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 15 → Fin 81 := ![0,1,2,15,36,5,6,7,8,17,10,11,12,13,14]

def test184 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 15 → Fin 81 := ![17,1,2,15,36,5,6,41,8,34,10,11,12,13,14]

def test185 : PaidTree.Plan ledger 15 :=
  (.endCut face86)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 15 → Fin 81 := ![17,1,2,15,36,5,6,7,8,41,10,11,12,13,14]

def test186 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 15 → Fin 81 := ![17,1,41,15,36,5,6,7,8,34,10,11,12,13,14]

def test187 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 15 → Fin 81 := ![17,1,2,15,36,5,6,7,8,34,10,11,12,13,14]

theorem node188 : Proves ledger selector188 := by
  refine divide (g := {7,9,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 41) node185 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node186 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node187 (by decide +kernel)

def selector189 : Fin 15 → Fin 81 := ![0,1,17,15,36,5,6,7,8,34,10,11,12,13,14]

def test189 : PaidTree.Plan ledger 15 :=
  (.endCut face25)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 15 → Fin 81 := ![0,17,2,15,36,5,6,7,8,34,10,11,12,13,14]

def test190 : PaidTree.Plan ledger 15 :=
  (.fork r37 9 6 (.endCut face145) (.fork r36 8 6 (.endCut face71) (.endCut face89)))

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 15 → Fin 81 := ![0,1,2,15,36,5,6,7,8,34,10,11,12,13,14]

theorem node191 : Proves ledger selector191 := by
  refine divide (g := {7,9,0,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 17) node183 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node184 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node188 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node189 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node190 (by decide +kernel)

def selector192 : Fin 15 → Fin 81 := ![36,1,2,15,4,33,6,7,8,37,10,11,12,13,14]

def test192 : PaidTree.Plan ledger 15 :=
  (.endCut face46)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 15 → Fin 81 := ![37,1,2,15,4,33,6,7,8,34,10,11,12,13,14]

def test193 : PaidTree.Plan ledger 15 :=
  (.endCut face90)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 15 → Fin 81 := ![36,1,37,15,4,33,6,7,8,34,10,11,12,13,14]

def test194 : PaidTree.Plan ledger 15 :=
  (.fork r38 8 2 (.endCut face85) (.endCut face52))

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 15 → Fin 81 := ![36,1,2,15,4,33,6,37,8,34,10,11,12,13,14]

def test195 : PaidTree.Plan ledger 15 :=
  (.endCut face91)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 15 → Fin 81 := ![36,1,2,15,4,33,6,7,8,34,10,11,12,13,14]

theorem node196 : Proves ledger selector196 := by
  refine divide (g := {9,0,2,7}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node192 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node193 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node194 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node195 (by decide +kernel)

def selector197 : Fin 15 → Fin 81 := ![36,1,35,15,4,18,6,33,8,34,10,11,12,13,14]

def test197 : PaidTree.Plan ledger 15 :=
  (.endCut face91)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 15 → Fin 81 := ![36,1,35,15,18,5,6,33,8,34,10,11,12,13,14]

def test198 : PaidTree.Plan ledger 15 :=
  (.endCut face92)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 15 → Fin 81 := ![36,1,35,15,4,5,18,33,8,34,10,11,12,13,14]

def test199 : PaidTree.Plan ledger 15 :=
  (.endCut face48)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 15 → Fin 81 := ![36,1,35,15,4,5,6,33,8,34,10,11,12,13,14]

theorem node200 : Proves ledger selector200 := by
  refine divide (g := {5,4,6}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node197 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node198 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node199 (by decide +kernel)

def selector201 : Fin 15 → Fin 81 := ![36,1,2,15,35,5,6,33,8,34,10,11,12,13,14]

def test201 : PaidTree.Plan ledger 15 :=
  (.endCut face92)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 15 → Fin 81 := ![36,1,2,15,4,35,6,33,8,34,10,11,12,13,14]

def test202 : PaidTree.Plan ledger 15 :=
  (.endCut face91)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 15 → Fin 81 := ![36,1,2,15,4,5,6,33,8,34,10,11,12,13,14]

theorem node203 : Proves ledger selector203 := by
  refine divide (g := {2,4,5}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 35) node200 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node201 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node202 (by decide +kernel)

def selector204 : Fin 15 → Fin 81 := ![36,1,62,15,33,5,6,7,8,34,10,11,12,13,14]

def test204 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 15 → Fin 81 := ![36,1,2,15,33,5,6,7,8,62,10,11,12,13,14]

def test205 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 15 → Fin 81 := ![36,62,2,15,33,5,6,7,8,34,10,11,12,13,14]

def test206 : PaidTree.Plan ledger 15 :=
  (.fork r35 9 8 (.endCut face93) (.endCut face94))

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 15 → Fin 81 := ![36,1,2,15,33,5,6,7,8,34,10,11,12,13,14]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {2,9,1}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 62) node204 (by decide +kernel)
  · exact take_child (i := 9) (t := 62) node205 (by decide +kernel)
  · exact take_child (i := 1) (t := 62) node206 (by decide +kernel)

def selector208 : Fin 15 → Fin 81 := ![36,1,2,15,4,5,6,7,8,34,10,11,12,13,14]

theorem node208 : Proves ledger selector208 := by
  refine divide (g := {5,7,4}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 33) node196 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node203 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node207 (by decide +kernel)

def selector209 : Fin 15 → Fin 81 := ![0,1,2,15,4,5,6,7,8,34,10,11,12,13,14]

theorem node209 : Proves ledger selector209 := by
  refine divide (g := {5,4,0}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 36) node182 (by decide +kernel)
  · exact take_child (i := 4) (t := 36) node191 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node208 (by decide +kernel)

def selector210 : Fin 15 → Fin 81 := ![0,1,2,15,4,5,6,7,8,9,10,11,12,13,14]

theorem node210 : Proves ledger selector210 := by
  refine divide (g := {5,4,9}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 34) node100 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node173 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node209 (by decide +kernel)

def selector211 : Fin 15 → Fin 81 := ![0,1,2,38,4,5,6,7,8,9,10,11,12,13,14]

def test211 : PaidTree.Plan ledger 15 :=
  (.fork r39 6 3 (.proved selector72 node72) (.proved selector210 node210))

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 15 → Fin 81 := ![0,1,2,38,3,5,41,7,8,9,10,11,12,13,14]

def test212 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 15 → Fin 81 := ![0,1,2,38,3,5,15,41,8,9,10,11,12,13,14]

def test213 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 15 → Fin 81 := ![0,1,2,38,3,5,15,7,8,41,10,11,12,13,14]

def test214 : PaidTree.Plan ledger 15 :=
  (.fork r17 9 1 (.endCut face31) (.endCut face32))

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 15 → Fin 81 := ![0,1,41,38,3,5,15,7,8,9,10,11,12,13,14]

def test215 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 15 → Fin 81 := ![0,1,2,38,3,5,15,7,8,9,10,11,12,13,14]

theorem node216 : Proves ledger selector216 := by
  refine divide (g := {6,7,9,2}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 41) node212 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node213 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node214 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node215 (by decide +kernel)

def selector217 : Fin 15 → Fin 81 := ![0,1,2,16,3,5,6,7,8,9,10,11,12,13,14]

def test217 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 15 → Fin 81 := ![0,1,2,15,3,5,6,16,8,9,10,11,12,13,14]

def test218 : PaidTree.Plan ledger 15 :=
  (.fork r3 7 1 (.endCut face22) (.fork r14 11 7 (.fork r0 8 7 (.endCut face138) (.endCut face22)) (.endCut face22)))

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 15 → Fin 81 := ![0,1,2,15,3,5,6,7,8,16,10,11,12,13,14]

def test219 : PaidTree.Plan ledger 15 :=
  (.fork r13 9 8 (.endCut face121) (.fork r3 9 1 (.endCut face121) (.fork r14 11 9 (.endCut face145) (.endCut face121))))

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 15 → Fin 81 := ![16,1,2,15,3,5,6,7,8,9,10,11,12,13,14]

def test220 : PaidTree.Plan ledger 15 :=
  (.fork r15 1 0 (.endCut face24) (.endCut face83))

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 15 → Fin 81 := ![0,1,16,15,3,5,6,7,8,9,10,11,12,13,14]

def test221 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 1 (.endCut face25) (.endCut face97))

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 15 → Fin 81 := ![0,1,2,15,3,5,6,7,8,9,10,11,12,13,14]

theorem node222 : Proves ledger selector222 := by
  refine divide (g := {3,7,9,0,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 16) node217 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node218 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node219 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node220 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node221 (by decide +kernel)

def selector223 : Fin 15 → Fin 81 := ![0,1,2,38,3,5,6,7,8,9,10,11,12,13,14]

def test223 : PaidTree.Plan ledger 15 :=
  (.fork r39 6 3 (.proved selector216 node216) (.proved selector222 node222))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 15 → Fin 81 := ![0,1,2,38,3,36,5,15,8,9,10,11,12,13,14]

def test224 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,36,15,8,9,10,11,12,13,14]

def test225 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 15 → Fin 81 := ![36,1,2,38,3,35,5,15,8,9,10,11,12,13,14]

def test226 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 15 → Fin 81 := ![36,1,2,38,3,4,35,15,8,9,10,11,12,13,14]

def test227 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 15 → Fin 81 := ![36,1,35,38,3,4,5,15,8,9,10,11,12,13,14]

def test228 : PaidTree.Plan ledger 15 :=
  (.endCut face48)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 15 → Fin 81 := ![36,1,2,38,3,4,5,15,8,9,10,11,12,13,14]

theorem node229 : Proves ledger selector229 := by
  refine divide (g := {5,6,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node226 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node227 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node228 (by decide +kernel)

def selector230 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,5,15,8,9,10,11,12,13,14]

theorem node230 : Proves ledger selector230 := by
  refine divide (g := {5,6,0}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 36) node224 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node225 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node229 (by decide +kernel)

def selector231 : Fin 15 → Fin 81 := ![0,1,2,15,3,36,5,6,8,9,10,11,12,13,14]

def test231 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 15 → Fin 81 := ![0,1,2,15,3,4,36,6,8,9,10,11,12,13,14]

def test232 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 15 → Fin 81 := ![36,1,2,15,3,35,5,6,8,9,10,11,12,13,14]

def test233 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 15 → Fin 81 := ![36,1,2,15,3,4,35,6,8,9,10,11,12,13,14]

def test234 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 15 → Fin 81 := ![36,1,35,15,3,4,5,6,8,9,10,11,12,13,14]

def test235 : PaidTree.Plan ledger 15 :=
  (.endCut face99)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 15 → Fin 81 := ![36,1,2,15,3,4,5,6,8,9,10,11,12,13,14]

theorem node236 : Proves ledger selector236 := by
  refine divide (g := {5,6,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node233 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node234 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node235 (by decide +kernel)

def selector237 : Fin 15 → Fin 81 := ![0,1,2,15,3,4,5,6,8,9,10,11,12,13,14]

theorem node237 : Proves ledger selector237 := by
  refine divide (g := {5,6,0}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 36) node231 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node232 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node236 (by decide +kernel)

def selector238 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,5,6,8,9,10,11,12,13,14]

def test238 : PaidTree.Plan ledger 15 :=
  (.fork r39 7 3 (.proved selector230 node230) (.proved selector237 node237))

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,15,68,46,9,10,11,12,13,14]

def test239 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 15 → Fin 81 := ![0,1,46,38,3,4,15,68,7,9,10,11,12,13,14]

def test240 : PaidTree.Plan ledger 15 :=
  (.endCut face44)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 15 → Fin 81 := ![46,1,2,38,3,4,15,68,7,9,10,11,12,13,14]

def test241 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,46,68,7,9,10,11,12,13,14]

def test242 : PaidTree.Plan ledger 15 :=
  (.endCut face102)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 15 → Fin 81 := ![0,46,2,38,3,4,15,68,7,9,10,11,12,13,14]

def test243 : PaidTree.Plan ledger 15 :=
  (.endCut face112)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,15,68,7,9,10,11,12,13,14]

theorem node244 : Proves ledger selector244 := by
  refine divide (g := {8,2,0,6,1}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 46) node239 (by decide +kernel)
  · exact take_child (i := 2) (t := 46) node240 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node241 (by decide +kernel)
  · exact take_child (i := 6) (t := 46) node242 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node243 (by decide +kernel)

def selector245 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,15,36,7,9,10,11,12,13,14]

def test245 : PaidTree.Plan ledger 15 :=
  (.fork r40 7 1 (.proved selector244 node244) (.endCut face112))

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 15 → Fin 81 := ![69,1,2,68,3,4,15,18,7,9,10,11,12,13,14]

def test246 : PaidTree.Plan ledger 15 :=
  (.fork r41 5 3 (.endCut face104) (.endCut face8))

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,15,18,7,69,10,11,12,13,14]

def test247 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 15 → Fin 81 := ![0,1,69,68,3,4,15,18,7,9,10,11,12,13,14]

def test248 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,15,18,69,9,10,11,12,13,14]

def test249 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,69,18,7,17,10,11,12,13,14]

def test250 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,69,18,17,9,10,11,12,13,14]

def test251 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 15 → Fin 81 := ![0,1,17,68,3,4,69,18,7,9,10,11,12,13,14]

def test252 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 15 → Fin 81 := ![19,1,2,17,3,21,69,18,7,9,10,11,12,20,14]

def test253 : PaidTree.Plan ledger 15 :=
  (.endCut face104)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 15 → Fin 81 := ![0,1,2,17,3,21,69,18,7,19,10,11,12,20,14]

def test254 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 15 → Fin 81 := ![0,1,2,17,3,21,69,18,19,9,10,11,12,20,14]

def test255 : PaidTree.Plan ledger 15 :=
  (.endCut face108)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 15 → Fin 81 := ![0,1,2,17,3,21,69,19,7,9,10,11,12,20,14]

def test256 : PaidTree.Plan ledger 15 :=
  (.endCut face109)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 15 → Fin 81 := ![0,1,19,17,3,21,69,18,7,9,10,11,12,20,14]

def test257 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 15 → Fin 81 := ![0,1,2,17,3,21,69,18,7,9,10,11,12,20,14]

theorem node258 : Proves ledger selector258 := by
  refine divide (g := {0,9,8,7,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node253 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node254 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node255 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node256 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node257 (by decide +kernel)

def selector259 : Fin 15 → Fin 81 := ![0,1,2,17,3,4,69,18,7,9,10,11,12,13,14]

def test259 : PaidTree.Plan ledger 15 :=
  (.fork r10 7 5 (.fork r42 13 2 (.endCut face106) (.endCut face11)) (.fork r4 13 1 (.proved selector258 node258) (.endCut face113)))

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,69,18,7,9,10,11,12,13,14]

theorem node260 : Proves ledger selector260 := by
  refine divide (g := {9,8,2,3}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node250 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node251 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node252 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node259 (by decide +kernel)

def selector261 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,15,69,46,9,10,11,12,13,14]

def test261 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 15 → Fin 81 := ![0,1,46,68,3,4,15,69,7,9,10,11,12,13,14]

def test262 : PaidTree.Plan ledger 15 :=
  (.endCut face53)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 15 → Fin 81 := ![46,1,2,68,3,4,15,69,7,9,10,11,12,13,14]

def test263 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,46,69,7,9,10,11,12,13,14]

def test264 : PaidTree.Plan ledger 15 :=
  (.fork r43 13 7 (.endCut face114) (.endCut face102))

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 15 → Fin 81 := ![0,46,2,68,3,4,15,69,7,9,10,11,12,13,14]

def test265 : PaidTree.Plan ledger 15 :=
  (.endCut face112)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
