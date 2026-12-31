import QubitMeasurements.Seven.TenJoint2143Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector131 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,6,7,18,9,35,11,12,13]

theorem node131 : Proves ledger selector131 := by
  refine divide (g := {0,5,7,6}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 43) node127 (by decide +kernel)
  · exact take_child (i := 5) (t := 43) node128 (by decide +kernel)
  · exact take_child (i := 7) (t := 43) node129 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node130 (by decide +kernel)

def selector132 : Fin 14 → Fin 59 := ![15,34,1,3,42,5,6,7,8,9,35,11,12,13]

theorem node132 : Proves ledger selector132 := by
  refine divide (g := {5,0,9,6,7,8}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node122 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node123 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node124 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node125 (by decide +kernel)
  · exact take_child (i := 7) (t := 18) node126 (by decide +kernel)
  · exact take_child (i := 8) (t := 18) node131 (by decide +kernel)

def selector133 : Fin 14 → Fin 59 := ![15,34,1,3,16,5,6,7,8,9,35,11,12,13]

theorem node133 : Proves ledger selector133 := by
  refine divide (g := {0,5,9,7,6,4}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 42) node117 (by decide +kernel)
  · exact take_child (i := 5) (t := 42) node118 (by decide +kernel)
  · exact take_child (i := 9) (t := 42) node119 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node120 (by decide +kernel)
  · exact take_child (i := 6) (t := 42) node121 (by decide +kernel)
  · exact take_child (i := 4) (t := 42) node132 (by decide +kernel)

def selector134 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,6,7,8,38,35,11,12,13]

def test134 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 14 → Fin 59 := ![38,34,16,3,4,5,6,7,8,9,35,11,12,13]

def test135 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,38,7,8,9,35,11,12,13]

def test136 : PaidTree.Plan ledger 14 :=
  (.fork r16 6 3 (.fork r0 11 8 (.endCut face124) (.endCut face124)) (.endCut face92))

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 14 → Fin 59 := ![15,34,16,3,4,38,6,7,8,9,35,11,12,13]

def test137 : PaidTree.Plan ledger 14 :=
  (.fork r17 5 4 (.endCut face66) (.endCut face93))

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 14 → Fin 59 := ![36,34,16,3,4,5,6,7,38,9,35,11,12,13]

def test138 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,6,36,38,9,35,11,12,13]

def test139 : PaidTree.Plan ledger 14 :=
  (.endCut face128)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,6,7,38,36,35,11,12,13]

def test140 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 14 → Fin 59 := ![15,34,16,3,4,36,6,7,38,9,35,11,12,13]

def test141 : PaidTree.Plan ledger 14 :=
  (.fork r17 8 4 (.endCut face94) (.endCut face95))

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,36,7,38,9,35,11,12,13]

def test142 : PaidTree.Plan ledger 14 :=
  (.fork r17 8 4 (.endCut face124) (.endCut face85))

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 14 → Fin 59 := ![15,34,16,3,36,51,6,7,38,9,35,11,12,13]

def test143 : PaidTree.Plan ledger 14 :=
  (.endCut face95)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 14 → Fin 59 := ![51,34,16,3,36,5,6,7,38,9,35,11,12,13]

def test144 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 14 → Fin 59 := ![15,34,16,3,36,5,6,51,38,9,35,11,12,13]

def test145 : PaidTree.Plan ledger 14 :=
  (.endCut face128)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 14 → Fin 59 := ![15,34,16,3,36,5,6,7,38,51,35,11,12,13]

def test146 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 14 → Fin 59 := ![15,34,16,3,36,5,51,7,38,9,35,11,12,13]

def test147 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 14 → Fin 59 := ![15,51,16,3,36,5,6,7,38,9,35,11,12,13]

def test148 : PaidTree.Plan ledger 14 :=
  (.fork r18 8 2 (.endCut face96) (.fork r16 8 3 (.endCut face96) (.endCut face97)))

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 14 → Fin 59 := ![15,34,16,51,36,5,6,7,38,9,35,11,12,13]

def test149 : PaidTree.Plan ledger 14 :=
  (.endCut face98)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 14 → Fin 59 := ![15,34,51,3,36,48,6,7,38,9,35,11,12,13]

def test150 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 14 → Fin 59 := ![48,34,51,3,36,5,6,7,38,9,35,11,12,13]

def test151 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 14 → Fin 59 := ![15,34,51,3,36,5,6,48,38,9,35,11,12,13]

def test152 : PaidTree.Plan ledger 14 :=
  (.endCut face128)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 14 → Fin 59 := ![15,34,51,3,36,5,6,7,38,48,35,11,12,13]

def test153 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 14 → Fin 59 := ![15,34,51,3,36,5,48,7,38,9,35,11,12,13]

def test154 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 14 → Fin 59 := ![24,48,51,3,36,5,6,7,38,9,35,11,12,13]

def test155 : PaidTree.Plan ledger 14 :=
  (.fork r19 5 0 (.endCut face99) (.endCut face86))

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 14 → Fin 59 := ![15,48,51,3,36,24,6,7,38,9,35,11,12,13]

def test156 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 14 → Fin 59 := ![15,48,51,3,36,5,24,7,38,9,35,11,12,13]

def test157 : PaidTree.Plan ledger 14 :=
  (.endCut face89)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 14 → Fin 59 := ![15,48,51,3,36,5,6,7,38,9,35,11,12,13]

theorem node158 : Proves ledger selector158 := by
  refine divide (g := {0,5,6}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 24) node155 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node156 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node157 (by decide +kernel)

def selector159 : Fin 14 → Fin 59 := ![15,34,51,48,36,5,6,7,38,9,35,11,12,13]

def test159 : PaidTree.Plan ledger 14 :=
  (.endCut face98)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 14 → Fin 59 := ![15,34,51,3,36,5,6,7,38,9,35,11,12,13]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {5,0,7,9,6,1,3}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 48) node150 (by decide +kernel)
  · exact take_child (i := 0) (t := 48) node151 (by decide +kernel)
  · exact take_child (i := 7) (t := 48) node152 (by decide +kernel)
  · exact take_child (i := 9) (t := 48) node153 (by decide +kernel)
  · exact take_child (i := 6) (t := 48) node154 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node158 (by decide +kernel)
  · exact take_child (i := 3) (t := 48) node159 (by decide +kernel)

def selector161 : Fin 14 → Fin 59 := ![15,34,16,3,36,5,6,7,38,9,35,11,12,13]

theorem node161 : Proves ledger selector161 := by
  refine divide (g := {5,0,7,9,6,1,3,2}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 51) node143 (by decide +kernel)
  · exact take_child (i := 0) (t := 51) node144 (by decide +kernel)
  · exact take_child (i := 7) (t := 51) node145 (by decide +kernel)
  · exact take_child (i := 9) (t := 51) node146 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node147 (by decide +kernel)
  · exact take_child (i := 1) (t := 51) node148 (by decide +kernel)
  · exact take_child (i := 3) (t := 51) node149 (by decide +kernel)
  · exact take_child (i := 2) (t := 51) node160 (by decide +kernel)

def selector162 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,6,7,38,9,35,11,12,13]

theorem node162 : Proves ledger selector162 := by
  refine divide (g := {0,7,9,5,6,4}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 36) node138 (by decide +kernel)
  · exact take_child (i := 7) (t := 36) node139 (by decide +kernel)
  · exact take_child (i := 9) (t := 36) node140 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node141 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node142 (by decide +kernel)
  · exact take_child (i := 4) (t := 36) node161 (by decide +kernel)

def selector163 : Fin 14 → Fin 59 := ![15,34,16,3,4,5,6,7,8,9,35,11,12,13]

theorem node163 : Proves ledger selector163 := by
  refine divide (g := {9,0,6,5,8}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 38) node134 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node135 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node136 (by decide +kernel)
  · exact take_child (i := 5) (t := 38) node137 (by decide +kernel)
  · exact take_child (i := 8) (t := 38) node162 (by decide +kernel)

def selector164 : Fin 14 → Fin 59 := ![14,34,1,3,4,5,6,7,8,9,35,11,12,13]

def test164 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.proved selector116 node116) (.fork r4 4 2 (.proved selector133 node133) (.proved selector163 node163)))

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 14 → Fin 59 := ![14,34,15,2,4,5,6,7,8,23,35,11,12,13]

def test165 : PaidTree.Plan ledger 14 :=
  (.endCut face100)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 14 → Fin 59 := ![14,34,23,2,4,5,6,7,8,9,35,11,12,13]

def test166 : PaidTree.Plan ledger 14 :=
  (.endCut face101)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 14 → Fin 59 := ![14,34,15,2,4,5,6,23,8,9,35,11,12,13]

def test167 : PaidTree.Plan ledger 14 :=
  (.endCut face102)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 14 → Fin 59 := ![14,34,15,2,23,5,6,7,8,9,35,11,12,13]

def test168 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 14 → Fin 59 := ![14,34,15,2,4,5,6,7,8,9,35,11,12,13]

theorem node169 : Proves ledger selector169 := by
  refine divide (g := {9,2,7,4}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 23) node165 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node166 (by decide +kernel)
  · exact take_child (i := 7) (t := 23) node167 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node168 (by decide +kernel)

def selector170 : Fin 14 → Fin 59 := ![15,34,1,2,16,54,6,7,8,9,35,11,12,13]

def test170 : PaidTree.Plan ledger 14 :=
  (.fork r20 1 0 (.endCut face122) (.endCut face122))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 14 → Fin 59 := ![54,34,1,2,16,5,6,7,8,9,35,11,12,13]

def test171 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 14 → Fin 59 := ![15,34,1,2,54,5,6,7,8,9,35,11,12,13]

def test172 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 14 → Fin 59 := ![15,34,1,2,16,5,6,54,8,9,35,11,12,13]

def test173 : PaidTree.Plan ledger 14 :=
  (.endCut face108)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 14 → Fin 59 := ![15,34,1,2,16,5,6,7,8,54,35,11,12,13]

def test174 : PaidTree.Plan ledger 14 :=
  (.endCut face109)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 14 → Fin 59 := ![15,34,1,2,16,5,6,7,8,9,35,11,12,13]

theorem node175 : Proves ledger selector175 := by
  refine divide (g := {5,0,4,7,9}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 54) node170 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node171 (by decide +kernel)
  · exact take_child (i := 4) (t := 54) node172 (by decide +kernel)
  · exact take_child (i := 7) (t := 54) node173 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node174 (by decide +kernel)

def selector176 : Fin 14 → Fin 59 := ![15,34,16,2,4,5,6,7,8,57,35,11,12,13]

def test176 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 14 → Fin 59 := ![57,34,16,2,4,5,6,58,8,9,35,11,12,13]

def test177 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 14 → Fin 59 := ![57,34,16,2,4,58,6,7,8,9,35,11,12,13]

def test178 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 14 → Fin 59 := ![57,58,16,2,4,5,6,7,8,9,35,11,12,13]

def test179 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 14 → Fin 59 := ![57,34,16,2,4,5,6,7,58,9,35,11,12,13]

def test180 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 14 → Fin 59 := ![57,34,16,2,4,5,6,7,8,9,35,11,12,13]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {7,5,1,8}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 58) node177 (by decide +kernel)
  · exact take_child (i := 5) (t := 58) node178 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node179 (by decide +kernel)
  · exact take_child (i := 8) (t := 58) node180 (by decide +kernel)

def selector182 : Fin 14 → Fin 59 := ![15,34,16,2,4,5,6,57,8,9,35,11,12,13]

def test182 : PaidTree.Plan ledger 14 :=
  (.endCut face115)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 14 → Fin 59 := ![15,34,16,2,4,57,6,7,8,9,35,11,12,13]

def test183 : PaidTree.Plan ledger 14 :=
  (.endCut face116)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 14 → Fin 59 := ![15,34,16,2,4,5,57,7,8,9,35,11,12,13]

def test184 : PaidTree.Plan ledger 14 :=
  (.endCut face92)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 14 → Fin 59 := ![55,57,16,2,4,5,6,7,8,9,35,11,12,13]

def test185 : PaidTree.Plan ledger 14 :=
  (.endCut face117)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 14 → Fin 59 := ![15,57,16,2,4,55,6,7,8,9,35,11,12,13]

def test186 : PaidTree.Plan ledger 14 :=
  (.endCut face118)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 14 → Fin 59 := ![15,57,16,2,55,5,6,7,8,9,35,11,12,13]

def test187 : PaidTree.Plan ledger 14 :=
  (.endCut face119)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 14 → Fin 59 := ![15,57,16,2,4,5,6,7,8,55,35,11,12,13]

def test188 : PaidTree.Plan ledger 14 :=
  (.endCut face46)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 14 → Fin 59 := ![15,57,16,2,4,5,6,7,8,9,35,11,12,13]

theorem node189 : Proves ledger selector189 := by
  refine divide (g := {0,5,4,9}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 55) node185 (by decide +kernel)
  · exact take_child (i := 5) (t := 55) node186 (by decide +kernel)
  · exact take_child (i := 4) (t := 55) node187 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node188 (by decide +kernel)

def selector190 : Fin 14 → Fin 59 := ![53,34,57,2,4,5,6,7,8,9,35,11,12,13]

def test190 : PaidTree.Plan ledger 14 :=
  (.endCut face101)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 14 → Fin 59 := ![15,34,57,2,4,5,6,7,8,53,35,11,12,13]

def test191 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 14 → Fin 59 := ![15,34,57,2,4,5,6,53,8,9,35,11,12,13]

def test192 : PaidTree.Plan ledger 14 :=
  (.endCut face115)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 14 → Fin 59 := ![15,34,57,2,4,53,6,7,8,9,35,11,12,13]

def test193 : PaidTree.Plan ledger 14 :=
  (.endCut face121)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 14 → Fin 59 := ![15,34,57,2,53,5,6,7,8,9,35,11,12,13]

def test194 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 14 → Fin 59 := ![15,34,57,2,4,5,6,7,8,9,35,11,12,13]

theorem node195 : Proves ledger selector195 := by
  refine divide (g := {0,9,7,5,4}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 53) node190 (by decide +kernel)
  · exact take_child (i := 9) (t := 53) node191 (by decide +kernel)
  · exact take_child (i := 7) (t := 53) node192 (by decide +kernel)
  · exact take_child (i := 5) (t := 53) node193 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node194 (by decide +kernel)

def selector196 : Fin 14 → Fin 59 := ![15,34,16,2,57,5,6,54,8,9,35,11,12,13]

def test196 : PaidTree.Plan ledger 14 :=
  (.endCut face115)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 14 → Fin 59 := ![15,34,16,2,57,54,6,7,8,9,35,11,12,13]

def test197 : PaidTree.Plan ledger 14 :=
  (.endCut face122)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 14 → Fin 59 := ![54,34,16,2,57,5,6,7,8,9,35,11,12,13]

def test198 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 14 → Fin 59 := ![15,34,16,2,57,5,6,7,8,54,35,11,12,13]

def test199 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 14 → Fin 59 := ![15,34,54,2,57,5,6,7,8,9,35,11,12,13]

def test200 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 14 → Fin 59 := ![15,34,16,2,57,5,6,7,8,9,35,11,12,13]

theorem node201 : Proves ledger selector201 := by
  refine divide (g := {7,5,0,9,2}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 54) node196 (by decide +kernel)
  · exact take_child (i := 5) (t := 54) node197 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node198 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node199 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node200 (by decide +kernel)

def selector202 : Fin 14 → Fin 59 := ![15,34,16,2,4,5,6,7,8,9,35,11,12,13]

theorem node202 : Proves ledger selector202 := by
  refine divide (g := {9,0,7,5,6,1,2,4}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 57) node176 (by decide +kernel)
  · exact take_child (i := 0) (t := 57) node181 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node182 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node183 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node184 (by decide +kernel)
  · exact take_child (i := 1) (t := 57) node189 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node195 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node201 (by decide +kernel)

def selector203 : Fin 14 → Fin 59 := ![14,34,1,2,4,5,6,7,8,9,35,11,12,13]

def test203 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.proved selector169 node169) (.fork r4 4 2 (.proved selector175 node175) (.proved selector202 node202)))

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 14 → Fin 59 := ![14,34,1,2,3,4,5,7,8,9,35,11,12,13]

def test204 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face92) (.endCut face124)) (.fork r4 5 2 (.fork r6 4 3 (.endCut face125) (.endCut face85)) (.fork r6 4 3 (.endCut face92) (.endCut face124))))

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 14 → Fin 59 := ![14,34,1,2,3,4,5,6,8,9,35,11,12,13]

def test205 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face115) (.endCut face128)) (.fork r6 4 3 (.fork r4 5 2 (.endCut face108) (.endCut face115)) (.fork r4 5 2 (.endCut face84) (.endCut face128))))

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 14 → Fin 59 := ![14,34,1,2,3,4,5,6,7,8,35,11,12,13]

def test206 : PaidTree.Plan ledger 14 :=
  (.fork r5 2 0 (.fork r6 4 3 (.endCut face110) (.endCut face90)) (.fork r6 4 3 (.fork r4 5 2 (.endCut face109) (.endCut face110)) (.fork r4 5 2 (.endCut face83) (.endCut face90))))

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
