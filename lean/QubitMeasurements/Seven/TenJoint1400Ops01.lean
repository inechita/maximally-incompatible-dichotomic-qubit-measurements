import QubitMeasurements.Seven.TenJoint1400Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector137 : Fin 14 → Fin 50 := ![33,0,2,3,4,5,6,7,8,9,10,11,12,13]

def test137 : PaidTree.Plan ledger 14 :=
  (.fork r15 5 3 (.fork r1 1 13 (.proved selector113 node113) (.fork r5 1 11 (.proved selector117 node117) (.proved selector121 node121))) (.fork r1 1 13 (.proved selector128 node128) (.fork r5 1 11 (.proved selector132 node132) (.proved selector136 node136))))

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 14 → Fin 50 := ![33,21,14,15,4,5,16,7,8,9,10,11,12,13]

def test138 : PaidTree.Plan ledger 14 :=
  (.endCut face79)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 14 → Fin 50 := ![33,21,16,15,4,5,6,7,8,9,10,11,12,13]

def test139 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face62) (.endCut face74))

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 14 → Fin 50 := ![33,21,14,15,4,5,6,7,16,9,10,11,12,13]

def test140 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r13 6 11 (.endCut face79) (.endCut face133)) (.endCut face26))

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 14 → Fin 50 := ![33,21,14,15,4,5,6,7,8,9,10,11,12,13]

theorem node141 : Proves ledger selector141 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node138 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node139 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node140 (by decide +kernel)

def selector142 : Fin 14 → Fin 50 := ![33,0,14,15,4,5,16,7,8,9,10,21,12,13]

def test142 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 14 → Fin 50 := ![33,0,16,15,4,5,6,7,8,9,10,21,12,13]

def test143 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 14 → Fin 50 := ![33,0,14,15,4,5,6,7,16,9,10,21,12,13]

def test144 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 14 → Fin 50 := ![33,0,14,15,4,5,6,7,8,9,10,21,12,13]

theorem node145 : Proves ledger selector145 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node142 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node143 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node144 (by decide +kernel)

def selector146 : Fin 14 → Fin 50 := ![33,14,1,15,4,5,16,7,39,9,10,11,12,13]

def test146 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 14 → Fin 50 := ![33,14,1,15,39,5,16,7,8,9,10,11,12,13]

def test147 : PaidTree.Plan ledger 14 :=
  (.endCut face82)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 14 → Fin 50 := ![33,39,1,15,4,5,16,7,8,9,10,11,12,13]

def test148 : PaidTree.Plan ledger 14 :=
  (.endCut face77)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 14 → Fin 50 := ![33,14,1,15,4,5,16,39,8,9,10,11,12,13]

def test149 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 14 → Fin 50 := ![33,14,1,39,4,5,16,7,8,9,10,11,12,13]

def test150 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.endCut face77) (.endCut face78))

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 14 → Fin 50 := ![33,14,1,15,4,5,16,7,8,9,10,11,12,13]

theorem node151 : Proves ledger selector151 := by
  refine divide (g := {8,4,1,7,3}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 39) node146 (by decide +kernel)
  · exact take_child (i := 4) (t := 39) node147 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node148 (by decide +kernel)
  · exact take_child (i := 7) (t := 39) node149 (by decide +kernel)
  · exact take_child (i := 3) (t := 39) node150 (by decide +kernel)

def selector152 : Fin 14 → Fin 50 := ![33,14,1,15,4,5,6,7,16,9,10,11,12,13]

def test152 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r13 6 11 (.endCut face81) (.endCut face133)) (.endCut face85))

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 14 → Fin 50 := ![33,16,1,15,4,5,6,7,8,9,10,11,12,13]

def test153 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.fork r13 6 11 (.endCut face77) (.endCut face87)) (.endCut face87))

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 14 → Fin 50 := ![33,14,1,15,4,5,6,7,8,9,10,11,12,13]

theorem node154 : Proves ledger selector154 := by
  refine divide (g := {6,8,1}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node151 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node152 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node153 (by decide +kernel)

def selector155 : Fin 14 → Fin 50 := ![33,0,1,2,4,5,6,7,8,9,10,11,12,13]

def test155 : PaidTree.Plan ledger 14 :=
  (.fork r8 6 3 (.fork r12 2 1 (.fork r1 1 13 (.fork r0 2 13 (.fork r9 5 13 (.endCut face61) (.endCut face76)) (.endCut face78)) (.endCut face5)) (.fork r0 1 13 (.fork r16 13 5 (.endCut face76) (.fork r14 3 13 (.endCut face77) (.endCut face76))) (.endCut face78))) (.fork r12 2 1 (.fork r5 1 11 (.proved selector141 node141) (.proved selector145 node145)) (.proved selector154 node154)))

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 14 → Fin 50 := ![33,0,14,2,15,5,24,7,8,9,10,11,12,13]

def test156 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r0 2 13 (.fork r9 5 13 (.endCut face61) (.endCut face76)) (.endCut face78)) (.endCut face5))

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 14 → Fin 50 := ![33,21,14,24,15,18,16,7,8,9,10,11,12,13]

def test157 : PaidTree.Plan ledger 14 :=
  (.endCut face79)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 14 → Fin 50 := ![33,21,16,24,15,18,6,7,8,9,10,11,12,13]

def test158 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 14 → Fin 50 := ![33,21,14,24,15,18,6,7,16,9,10,11,12,13]

def test159 : PaidTree.Plan ledger 14 :=
  (.endCut face88)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 14 → Fin 50 := ![33,21,14,24,15,18,6,7,8,9,10,11,12,13]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node157 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node158 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node159 (by decide +kernel)

def selector161 : Fin 14 → Fin 50 := ![33,21,14,24,15,5,16,7,8,9,10,18,12,13]

def test161 : PaidTree.Plan ledger 14 :=
  (.endCut face79)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 14 → Fin 50 := ![33,21,16,24,15,5,6,7,8,9,10,18,12,13]

def test162 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 14 → Fin 50 := ![33,21,14,24,15,5,6,7,16,9,10,18,12,13]

def test163 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 14 → Fin 50 := ![33,21,14,24,15,5,6,7,8,9,10,18,12,13]

theorem node164 : Proves ledger selector164 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node161 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node162 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node163 (by decide +kernel)

def selector165 : Fin 14 → Fin 50 := ![33,0,14,24,15,5,16,7,8,9,10,21,12,13]

def test165 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 14 → Fin 50 := ![33,0,16,24,15,5,6,7,8,9,10,21,12,13]

def test166 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 14 → Fin 50 := ![33,0,14,24,15,5,6,7,16,9,10,21,12,13]

def test167 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 14 → Fin 50 := ![33,0,14,24,15,5,6,7,8,9,10,21,12,13]

theorem node168 : Proves ledger selector168 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node165 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node166 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node167 (by decide +kernel)

def selector169 : Fin 14 → Fin 50 := ![33,0,14,24,15,5,6,7,8,9,10,11,12,13]

def test169 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 11 (.fork r4 5 11 (.proved selector160 node160) (.proved selector164 node164)) (.proved selector168 node168))

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 14 → Fin 50 := ![33,20,24,38,15,5,6,7,8,9,10,11,12,13]

def test170 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face62) (.endCut face87))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 14 → Fin 50 := ![33,20,24,2,15,5,38,7,8,9,10,11,12,13]

def test171 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.endCut face61) (.endCut face76))

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 14 → Fin 50 := ![38,20,24,2,15,5,36,7,8,9,10,11,12,13]

def test172 : PaidTree.Plan ledger 14 :=
  (.endCut face3)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 14 → Fin 50 := ![38,20,24,36,15,5,6,7,8,9,10,11,12,13]

def test173 : PaidTree.Plan ledger 14 :=
  (.endCut face58)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 14 → Fin 50 := ![38,20,24,2,15,36,6,7,8,9,10,11,12,13]

def test174 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.fork r13 6 11 (.endCut face78) (.endCut face72)) (.fork r14 3 13 (.endCut face87) (.endCut face72)))

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 14 → Fin 50 := ![38,20,24,2,15,5,6,7,8,9,10,11,12,13]

theorem node175 : Proves ledger selector175 := by
  refine divide (g := {6,3,5}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 36) node172 (by decide +kernel)
  · exact take_child (i := 3) (t := 36) node173 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node174 (by decide +kernel)

def selector176 : Fin 14 → Fin 50 := ![33,20,24,2,15,5,6,7,8,9,10,11,12,13]

theorem node176 : Proves ledger selector176 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node170 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node171 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node175 (by decide +kernel)

def selector177 : Fin 14 → Fin 50 := ![33,21,24,2,15,5,38,7,8,9,10,34,12,20]

def test177 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 14 → Fin 50 := ![33,21,24,38,15,5,6,7,8,9,10,34,12,20]

def test178 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 14 → Fin 50 := ![38,21,24,2,15,5,6,7,8,9,10,34,12,20]

def test179 : PaidTree.Plan ledger 14 :=
  (.endCut face72)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 14 → Fin 50 := ![33,21,24,2,15,5,6,7,8,9,10,34,12,20]

theorem node180 : Proves ledger selector180 := by
  refine divide (g := {6,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node177 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node178 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node179 (by decide +kernel)

def selector181 : Fin 14 → Fin 50 := ![33,0,24,2,15,5,6,7,8,9,10,11,12,13]

def test181 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.proved selector176 node176) (.fork r5 1 11 (.fork r13 6 11 (.endCut face78) (.proved selector180 node180)) (.fork r17 6 11 (.endCut face5) (.endCut face101))))

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 14 → Fin 50 := ![33,20,14,23,15,5,6,7,24,9,10,22,12,19]

def test182 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 14 → Fin 50 := ![33,20,14,2,15,5,23,7,24,9,10,22,12,19]

def test183 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 14 → Fin 50 := ![33,20,23,2,15,5,6,7,24,9,10,22,12,19]

def test184 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 14 → Fin 50 := ![33,20,14,2,15,5,6,7,24,9,10,22,12,19]

theorem node185 : Proves ledger selector185 := by
  refine divide (g := {3,6,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 23) node182 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node183 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node184 (by decide +kernel)

def selector186 : Fin 14 → Fin 50 := ![33,29,14,2,15,5,36,7,24,9,10,22,12,20]

def test186 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 14 → Fin 50 := ![33,29,14,36,15,5,6,7,24,9,10,22,12,20]

def test187 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 14 → Fin 50 := ![33,29,14,38,15,36,6,7,24,9,10,22,12,20]

def test188 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 14 → Fin 50 := ![33,29,14,2,15,36,38,7,24,9,10,22,12,20]

def test189 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 14 → Fin 50 := ![38,29,14,2,15,36,6,7,24,9,10,22,12,20]

def test190 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 14 → Fin 50 := ![33,29,14,2,15,36,6,7,24,9,10,22,12,20]

theorem node191 : Proves ledger selector191 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node188 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node189 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node190 (by decide +kernel)

def selector192 : Fin 14 → Fin 50 := ![33,29,14,2,15,5,6,7,24,9,10,22,12,20]

theorem node192 : Proves ledger selector192 := by
  refine divide (g := {6,3,5}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 36) node186 (by decide +kernel)
  · exact take_child (i := 3) (t := 36) node187 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node191 (by decide +kernel)

def selector193 : Fin 14 → Fin 50 := ![33,43,14,38,15,40,6,7,24,9,10,18,12,22]

def test193 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 14 → Fin 50 := ![33,43,14,2,15,40,38,7,24,9,10,18,12,22]

def test194 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 14 → Fin 50 := ![38,43,14,2,15,40,6,7,24,9,10,18,12,22]

def test195 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 14 → Fin 50 := ![33,43,14,2,15,40,6,7,24,9,10,18,12,22]

theorem node196 : Proves ledger selector196 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node193 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node194 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node195 (by decide +kernel)

def selector197 : Fin 14 → Fin 50 := ![33,29,14,2,15,40,38,7,24,9,10,43,12,22]

def test197 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 14 → Fin 50 := ![33,29,14,38,15,40,6,7,24,9,10,43,12,22]

def test198 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 14 → Fin 50 := ![38,29,14,2,15,40,6,7,24,9,10,43,12,22]

def test199 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 14 → Fin 50 := ![33,29,14,2,15,40,6,7,24,9,10,43,12,22]

theorem node200 : Proves ledger selector200 := by
  refine divide (g := {6,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node197 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node198 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node199 (by decide +kernel)

def selector201 : Fin 14 → Fin 50 := ![33,0,14,2,15,5,6,7,24,9,10,11,12,13]

def test201 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r1 1 13 (.fork r0 2 13 (.fork r9 5 13 (.fork r14 3 13 (.endCut face133) (.endCut face91)) (.endCut face91)) (.proved selector185 node185)) (.fork r6 1 11 (.proved selector192 node192) (.endCut face93))) (.fork r5 1 11 (.fork r4 5 11 (.fork r13 6 11 (.endCut face78) (.fork r17 6 1 (.endCut face78) (.fork r18 2 13 (.endCut face91) (.endCut face94)))) (.fork r21 5 1 (.fork r17 6 1 (.endCut face78) (.fork r19 13 10 (.endCut face95) (.fork r18 2 13 (.endCut face91) (.endCut face95)))) (.fork r20 5 13 (.proved selector196 node196) (.endCut face95)))) (.fork r6 1 13 (.fork r21 5 11 (.fork r17 6 11 (.endCut face78) (.fork r18 2 13 (.endCut face91) (.endCut face95))) (.fork r20 5 13 (.proved selector200 node200) (.endCut face95))) (.fork r17 6 11 (.endCut face5) (.endCut face93)))))

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 14 → Fin 50 := ![33,0,14,2,15,5,6,7,8,9,10,11,12,13]

theorem node202 : Proves ledger selector202 := by
  refine divide (g := {6,3,2,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node156 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node169 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node181 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node201 (by decide +kernel)

def selector203 : Fin 14 → Fin 50 := ![33,0,14,2,3,15,24,7,8,9,10,11,12,13]

def test203 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r0 2 13 (.endCut face61) (.endCut face98)) (.endCut face98))

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 14 → Fin 50 := ![33,0,14,24,3,15,16,7,8,9,10,11,12,13]

def test204 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.endCut face99) (.endCut face98))

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 14 → Fin 50 := ![33,0,16,24,3,15,6,7,8,9,10,11,12,13]

def test205 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 11 (.endCut face62) (.endCut face66))

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 14 → Fin 50 := ![33,0,14,24,3,15,6,7,16,9,10,11,12,13]

def test206 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 11 (.endCut face88) (.endCut face100))

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 14 → Fin 50 := ![33,0,14,24,3,15,6,7,8,9,10,11,12,13]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {6,2,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node204 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node205 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node206 (by decide +kernel)

def selector208 : Fin 14 → Fin 50 := ![33,45,14,38,3,15,6,7,24,9,10,34,12,22]

def test208 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 14 → Fin 50 := ![33,45,14,2,3,15,38,7,24,9,10,34,12,22]

def test209 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 14 → Fin 50 := ![38,45,14,2,3,15,6,7,24,9,10,34,12,22]

def test210 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 14 → Fin 50 := ![33,45,14,2,3,15,6,7,24,9,10,34,12,22]

theorem node211 : Proves ledger selector211 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node208 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node209 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node210 (by decide +kernel)

def selector212 : Fin 14 → Fin 50 := ![33,29,14,23,3,15,6,7,24,9,10,45,12,22]

def test212 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 14 → Fin 50 := ![33,29,14,2,3,15,23,7,24,9,10,45,12,22]

def test213 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 14 → Fin 50 := ![33,29,23,2,3,15,6,7,24,9,10,45,12,22]

def test214 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 14 → Fin 50 := ![33,29,14,2,3,15,6,7,24,9,10,45,12,22]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {3,6,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 23) node212 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node213 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node214 (by decide +kernel)

def selector216 : Fin 14 → Fin 50 := ![33,20,14,38,3,15,6,7,24,9,42,22,12,19]

def test216 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 14 → Fin 50 := ![33,20,14,2,3,15,38,7,24,9,42,22,12,19]

def test217 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 14 → Fin 50 := ![38,20,14,2,3,15,6,7,24,9,42,22,12,19]

def test218 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 14 → Fin 50 := ![33,20,14,2,3,15,6,7,24,9,42,22,12,19]

theorem node219 : Proves ledger selector219 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node216 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node217 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node218 (by decide +kernel)

def selector220 : Fin 14 → Fin 50 := ![33,29,14,38,3,15,6,7,24,9,42,22,12,20]

def test220 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 14 → Fin 50 := ![33,29,14,2,3,15,38,7,24,9,42,22,12,20]

def test221 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 14 → Fin 50 := ![38,29,14,2,3,15,6,7,24,9,42,22,12,20]

def test222 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 14 → Fin 50 := ![33,29,14,2,3,15,6,7,24,9,42,22,12,20]

theorem node223 : Proves ledger selector223 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node220 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node221 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node222 (by decide +kernel)

def selector224 : Fin 14 → Fin 50 := ![33,0,14,2,3,15,6,7,24,9,10,11,12,13]

def test224 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.fork r5 1 11 (.fork r13 6 11 (.endCut face140) (.fork r17 6 1 (.endCut face140) (.proved selector211 node211))) (.fork r6 1 13 (.fork r17 6 11 (.endCut face140) (.proved selector215 node215)) (.fork r17 6 11 (.endCut face98) (.endCut face93)))) (.fork r1 1 13 (.fork r0 2 13 (.fork r14 3 13 (.endCut face133) (.endCut face91)) (.fork r22 10 11 (.proved selector219 node219) (.endCut face95))) (.fork r6 1 11 (.fork r19 11 10 (.endCut face95) (.proved selector223 node223)) (.endCut face93))))

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 14 → Fin 50 := ![33,20,24,2,3,15,38,7,8,9,10,11,12,13]

def test225 : PaidTree.Plan ledger 14 :=
  (.endCut face61)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 14 → Fin 50 := ![33,20,24,38,3,15,6,7,8,9,10,11,12,13]

def test226 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 14 → Fin 50 := ![38,20,24,2,3,15,6,7,8,9,10,11,12,13]

def test227 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.fork r13 6 11 (.endCut face61) (.endCut face72)) (.fork r14 3 13 (.endCut face62) (.endCut face72)))

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 14 → Fin 50 := ![33,20,24,2,3,15,6,7,8,9,10,11,12,13]

theorem node228 : Proves ledger selector228 := by
  refine divide (g := {6,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node225 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node226 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node227 (by decide +kernel)

def selector229 : Fin 14 → Fin 50 := ![33,21,24,2,3,15,38,7,8,9,10,11,12,20]

def test229 : PaidTree.Plan ledger 14 :=
  (.endCut face61)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 14 → Fin 50 := ![33,21,24,38,3,15,6,7,8,9,10,11,12,20]

def test230 : PaidTree.Plan ledger 14 :=
  (.endCut face62)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 14 → Fin 50 := ![38,21,24,2,3,15,6,7,8,9,10,11,12,20]

def test231 : PaidTree.Plan ledger 14 :=
  (.fork r13 6 11 (.endCut face61) (.endCut face72))

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 14 → Fin 50 := ![33,21,24,2,3,15,6,7,8,9,10,11,12,20]

theorem node232 : Proves ledger selector232 := by
  refine divide (g := {6,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node229 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node230 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node231 (by decide +kernel)

def selector233 : Fin 14 → Fin 50 := ![33,0,24,2,3,15,6,7,8,9,10,11,12,13]

def test233 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.proved selector228 node228) (.fork r5 1 11 (.proved selector232 node232) (.fork r17 6 11 (.endCut face98) (.endCut face101))))

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 14 → Fin 50 := ![33,0,14,2,3,15,6,7,8,9,10,11,12,13]

theorem node234 : Proves ledger selector234 := by
  refine divide (g := {6,3,8,2}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node203 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node207 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node224 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node233 (by decide +kernel)

def selector235 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,24,7,8,9,10,11,12,13]

def test235 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.endCut face102) (.endCut face97))

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 14 → Fin 50 := ![33,14,1,24,3,15,16,7,8,9,10,11,12,13]

def test236 : PaidTree.Plan ledger 14 :=
  (.endCut face99)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 14 → Fin 50 := ![33,16,1,24,3,15,6,7,8,9,10,11,12,13]

def test237 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 14 → Fin 50 := ![33,14,1,24,3,15,6,7,16,9,10,11,12,13]

def test238 : PaidTree.Plan ledger 14 :=
  (.endCut face88)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 14 → Fin 50 := ![33,14,1,24,3,15,6,7,8,9,10,11,12,13]

theorem node239 : Proves ledger selector239 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node236 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node237 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node238 (by decide +kernel)

def selector240 : Fin 14 → Fin 50 := ![33,19,1,32,3,15,6,7,24,9,10,22,12,35]

def test240 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 14 → Fin 50 := ![33,19,1,2,3,15,32,7,24,9,10,22,12,35]

def test241 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 14 → Fin 50 := ![33,19,32,2,3,15,6,7,24,9,10,22,12,35]

def test242 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 14 → Fin 50 := ![33,19,1,2,3,15,6,7,24,9,10,22,12,35]

theorem node243 : Proves ledger selector243 := by
  refine divide (g := {3,6,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 32) node240 (by decide +kernel)
  · exact take_child (i := 6) (t := 32) node241 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node242 (by decide +kernel)

def selector244 : Fin 14 → Fin 50 := ![33,14,1,23,3,15,6,7,24,9,44,22,12,19]

def test244 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,23,7,24,9,44,22,12,19]

def test245 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 14 → Fin 50 := ![33,23,1,2,3,15,6,7,24,9,44,22,12,19]

def test246 : PaidTree.Plan ledger 14 :=
  (.endCut face109)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,6,7,24,9,44,22,12,19]

theorem node247 : Proves ledger selector247 := by
  refine divide (g := {3,6,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 23) node244 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node245 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node246 (by decide +kernel)

def selector248 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,32,7,24,9,10,34,12,22]

def test248 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 14 → Fin 50 := ![33,14,1,32,3,15,6,7,24,9,10,34,12,22]

def test249 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 14 → Fin 50 := ![33,14,32,2,3,15,38,7,24,9,10,34,12,22]

def test250 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 14 → Fin 50 := ![33,14,32,38,3,15,6,7,24,9,10,34,12,22]

def test251 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 14 → Fin 50 := ![38,14,32,2,3,15,6,7,24,9,10,34,12,22]

def test252 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 14 → Fin 50 := ![33,14,32,2,3,15,6,7,24,9,10,34,12,22]

theorem node253 : Proves ledger selector253 := by
  refine divide (g := {6,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node250 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node251 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node252 (by decide +kernel)

def selector254 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,6,7,24,9,10,34,12,22]

theorem node254 : Proves ledger selector254 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node248 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node249 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node253 (by decide +kernel)

def selector255 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,6,7,24,9,10,11,12,13]

def test255 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r0 1 13 (.fork r14 3 13 (.endCut face133) (.proved selector243 node243)) (.fork r24 6 10 (.endCut face140) (.proved selector247 node247))) (.fork r13 6 11 (.endCut face140) (.proved selector254 node254)))

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,31,7,8,9,10,11,12,13]

def test256 : PaidTree.Plan ledger 14 :=
  (.endCut face102)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 14 → Fin 50 := ![33,24,1,31,3,15,6,7,8,9,10,11,12,13]

def test257 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 14 → Fin 50 := ![33,24,1,38,3,15,6,7,31,9,10,22,12,13]

def test258 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,38,7,31,9,10,22,12,13]

def test259 : PaidTree.Plan ledger 14 :=
  (.endCut face102)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 14 → Fin 50 := ![38,24,1,2,3,15,6,7,31,9,10,22,12,13]

def test260 : PaidTree.Plan ledger 14 :=
  (.fork r10 10 13 (.endCut face105) (.endCut face106))

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,6,7,31,9,10,22,12,13]

theorem node261 : Proves ledger selector261 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node258 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node259 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node260 (by decide +kernel)

def selector262 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,32,7,31,9,10,34,12,22]

def test262 : PaidTree.Plan ledger 14 :=
  (.endCut face102)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 14 → Fin 50 := ![33,24,1,32,3,15,6,7,31,9,10,34,12,22]

def test263 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 14 → Fin 50 := ![33,24,32,2,3,15,6,7,31,9,10,34,12,22]

def test264 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,6,7,31,9,10,34,12,22]

theorem node265 : Proves ledger selector265 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node262 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node263 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node264 (by decide +kernel)

def selector266 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,6,7,31,9,10,11,12,13]

def test266 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.proved selector261 node261) (.fork r13 6 11 (.endCut face102) (.proved selector265 node265)))

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 14 → Fin 50 := ![33,24,1,2,3,15,6,7,8,9,10,11,12,13]

theorem node267 : Proves ledger selector267 := by
  refine divide (g := {6,3,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 31) node256 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node257 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node266 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
