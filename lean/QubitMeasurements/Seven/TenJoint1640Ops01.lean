import QubitMeasurements.Seven.TenJoint1640Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector138 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,6,7,8,68,11,12,13,14]

def test138 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 14 → Fin 176 := ![0,76,18,3,4,68,6,7,8,9,11,12,13,14]

def test139 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 14 → Fin 176 := ![0,76,18,3,4,69,68,7,8,9,11,12,13,14]

def test140 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,68,7,8,69,11,12,13,14]

def test141 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 14 → Fin 176 := ![0,76,18,3,69,5,68,7,8,9,11,12,13,14]

def test142 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,68,69,8,9,11,12,13,14]

def test143 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 14 → Fin 176 := ![0,76,18,69,4,5,68,7,8,9,11,12,13,14]

def test144 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,68,7,8,9,11,12,13,14]

theorem node145 : Proves ledger selector145 := by
  refine divide (g := {5,9,4,7,3}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 69) node140 (by decide +kernel)
  · exact take_child (i := 9) (t := 69) node141 (by decide +kernel)
  · exact take_child (i := 4) (t := 69) node142 (by decide +kernel)
  · exact take_child (i := 7) (t := 69) node143 (by decide +kernel)
  · exact take_child (i := 3) (t := 69) node144 (by decide +kernel)

def selector146 : Fin 14 → Fin 176 := ![0,76,68,3,4,5,6,7,8,9,11,12,13,14]

def test146 : PaidTree.Plan ledger 14 :=
  (.endCut face8)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 14 → Fin 176 := ![0,76,18,3,68,5,6,7,8,9,11,12,13,14]

def test147 : PaidTree.Plan ledger 14 :=
  (.endCut face42)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 14 → Fin 176 := ![0,76,18,3,4,71,6,68,8,9,11,12,13,14]

def test148 : PaidTree.Plan ledger 14 :=
  (.fork r45 5 1 (.endCut face139) (.fork r44 11 1 (.fork r43 5 3 (.endCut face139) (.endCut face15)) (.endCut face139)))

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,6,68,8,71,11,12,13,14]

def test149 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,71,68,8,9,11,12,13,14]

def test150 : PaidTree.Plan ledger 14 :=
  (.fork r46 12 6 (.fork r43 6 3 (.endCut face55) (.endCut face15)) (.endCut face55))

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 14 → Fin 176 := ![0,76,71,3,4,5,6,68,8,9,11,12,13,14]

def test151 : PaidTree.Plan ledger 14 :=
  (.fork r47 3 2 (.endCut face15) (.endCut face8))

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 14 → Fin 176 := ![0,76,18,3,71,5,6,68,8,9,11,12,13,14]

def test152 : PaidTree.Plan ledger 14 :=
  (.endCut face74)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,6,68,8,9,11,12,13,14]

theorem node153 : Proves ledger selector153 := by
  refine divide (g := {5,9,6,2,4}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 71) node148 (by decide +kernel)
  · exact take_child (i := 9) (t := 71) node149 (by decide +kernel)
  · exact take_child (i := 6) (t := 71) node150 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node151 (by decide +kernel)
  · exact take_child (i := 4) (t := 71) node152 (by decide +kernel)

def selector154 : Fin 14 → Fin 176 := ![0,76,18,68,4,5,6,7,8,9,11,12,13,14]

def test154 : PaidTree.Plan ledger 14 :=
  (.endCut face15)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 14 → Fin 176 := ![0,76,18,3,4,5,6,7,8,9,11,12,13,14]

theorem node155 : Proves ledger selector155 := by
  refine divide (g := {9,5,6,2,4,7,3}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 68) node138 (by decide +kernel)
  · exact take_child (i := 5) (t := 68) node139 (by decide +kernel)
  · exact take_child (i := 6) (t := 68) node145 (by decide +kernel)
  · exact take_child (i := 2) (t := 68) node146 (by decide +kernel)
  · exact take_child (i := 4) (t := 68) node147 (by decide +kernel)
  · exact take_child (i := 7) (t := 68) node153 (by decide +kernel)
  · exact take_child (i := 3) (t := 68) node154 (by decide +kernel)

def selector156 : Fin 14 → Fin 176 := ![0,75,18,3,4,5,6,76,8,67,11,12,13,14]

def test156 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 14 → Fin 176 := ![0,75,18,3,4,5,67,76,8,9,11,12,13,14]

def test157 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 14 → Fin 176 := ![0,75,18,3,4,67,6,76,8,9,11,12,13,14]

def test158 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 14 → Fin 176 := ![0,75,18,3,67,5,6,76,8,9,11,12,13,14]

def test159 : PaidTree.Plan ledger 14 :=
  (.fork r57 5 4 (.fork r51 7 5 (.fork r50 5 1 (.fork r49 7 5 (.fork r48 7 5 (.endCut face135) (.endCut face135)) (.endCut face135)) (.endCut face42)) (.endCut face135)) (.fork r56 4 2 (.fork r55 7 4 (.fork r54 10 4 (.fork r53 8 7 (.endCut face135) (.fork r52 8 4 (.endCut face135) (.endCut face135))) (.endCut face135)) (.endCut face135)) (.endCut face135)))

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 14 → Fin 176 := ![0,75,67,3,4,5,6,76,8,9,11,12,13,14]

def test160 : PaidTree.Plan ledger 14 :=
  (.endCut face51)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 14 → Fin 176 := ![0,75,18,67,4,5,6,76,8,9,11,12,13,14]

def test161 : PaidTree.Plan ledger 14 :=
  (.endCut face70)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 14 → Fin 176 := ![0,75,18,3,4,5,6,76,8,9,11,12,13,14]

theorem node162 : Proves ledger selector162 := by
  refine divide (g := {9,6,5,4,2,3}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 67) node156 (by decide +kernel)
  · exact take_child (i := 6) (t := 67) node157 (by decide +kernel)
  · exact take_child (i := 5) (t := 67) node158 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node159 (by decide +kernel)
  · exact take_child (i := 2) (t := 67) node160 (by decide +kernel)
  · exact take_child (i := 3) (t := 67) node161 (by decide +kernel)

def selector163 : Fin 14 → Fin 176 := ![0,73,18,3,4,5,6,76,8,9,11,12,13,14]

def test163 : PaidTree.Plan ledger 14 :=
  (.fork r58 2 1 (.endCut face51) (.proved selector162 node162))

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 14 → Fin 176 := ![0,73,18,3,4,5,6,7,8,9,11,12,13,14]

theorem node164 : Proves ledger selector164 := by
  refine divide (g := {6,9,5,4,2,3,1,7}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 76) node125 (by decide +kernel)
  · exact take_child (i := 9) (t := 76) node126 (by decide +kernel)
  · exact take_child (i := 5) (t := 76) node127 (by decide +kernel)
  · exact take_child (i := 4) (t := 76) node128 (by decide +kernel)
  · exact take_child (i := 2) (t := 76) node136 (by decide +kernel)
  · exact take_child (i := 3) (t := 76) node137 (by decide +kernel)
  · exact take_child (i := 1) (t := 76) node155 (by decide +kernel)
  · exact take_child (i := 7) (t := 76) node163 (by decide +kernel)

def selector165 : Fin 14 → Fin 176 := ![18,73,15,3,4,5,41,7,8,9,11,12,13,14]

def test165 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 14 → Fin 176 := ![18,73,15,3,4,5,6,7,8,41,11,12,13,14]

def test166 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 14 → Fin 176 := ![18,73,15,3,41,5,6,7,8,9,11,12,13,14]

def test167 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.endCut face56) (.endCut face42))

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 14 → Fin 176 := ![18,73,15,3,4,41,6,7,8,9,11,12,13,14]

def test168 : PaidTree.Plan ledger 14 :=
  (.fork r59 2 1 (.endCut face40) (.endCut face57))

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 14 → Fin 176 := ![18,73,41,3,4,5,6,7,8,68,11,12,13,14]

def test169 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 14 → Fin 176 := ![18,73,41,3,4,5,68,7,8,9,11,12,13,14]

def test170 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 14 → Fin 176 := ![18,73,41,3,4,68,6,7,8,9,11,12,13,14]

def test171 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 14 → Fin 176 := ![18,73,41,3,68,5,6,7,8,9,11,12,13,14]

def test172 : PaidTree.Plan ledger 14 :=
  (.endCut face58)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 14 → Fin 176 := ![68,73,41,3,4,5,6,7,8,9,11,12,13,14]

def test173 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 14 → Fin 176 := ![18,73,41,68,4,5,6,7,8,9,11,12,13,14]

def test174 : PaidTree.Plan ledger 14 :=
  (.endCut face48)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 14 → Fin 176 := ![18,75,41,3,4,5,67,68,8,9,11,12,13,14]

def test175 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 14 → Fin 176 := ![18,75,41,3,4,5,6,68,8,67,11,12,13,14]

def test176 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 14 → Fin 176 := ![18,75,41,3,4,67,6,68,8,9,11,12,13,14]

def test177 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 14 → Fin 176 := ![18,75,41,3,67,5,6,68,8,9,11,12,13,14]

def test178 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 14 → Fin 176 := ![18,75,41,67,4,5,6,68,8,9,11,12,13,14]

def test179 : PaidTree.Plan ledger 14 :=
  (.endCut face70)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 14 → Fin 176 := ![67,75,41,3,4,5,6,68,8,9,11,12,13,14]

def test180 : PaidTree.Plan ledger 14 :=
  (.endCut face51)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 14 → Fin 176 := ![18,75,41,3,4,5,6,68,8,9,11,12,13,14]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {6,9,5,4,3,0}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 67) node175 (by decide +kernel)
  · exact take_child (i := 9) (t := 67) node176 (by decide +kernel)
  · exact take_child (i := 5) (t := 67) node177 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node178 (by decide +kernel)
  · exact take_child (i := 3) (t := 67) node179 (by decide +kernel)
  · exact take_child (i := 0) (t := 67) node180 (by decide +kernel)

def selector182 : Fin 14 → Fin 176 := ![18,73,41,3,4,5,6,68,8,9,11,12,13,14]

def test182 : PaidTree.Plan ledger 14 :=
  (.fork r60 1 0 (.proved selector181 node181) (.endCut face51))

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 14 → Fin 176 := ![18,73,41,3,4,5,6,7,8,9,11,12,13,14]

theorem node183 : Proves ledger selector183 := by
  refine divide (g := {9,6,5,4,0,3,7}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 68) node169 (by decide +kernel)
  · exact take_child (i := 6) (t := 68) node170 (by decide +kernel)
  · exact take_child (i := 5) (t := 68) node171 (by decide +kernel)
  · exact take_child (i := 4) (t := 68) node172 (by decide +kernel)
  · exact take_child (i := 0) (t := 68) node173 (by decide +kernel)
  · exact take_child (i := 3) (t := 68) node174 (by decide +kernel)
  · exact take_child (i := 7) (t := 68) node182 (by decide +kernel)

def selector184 : Fin 14 → Fin 176 := ![18,73,15,41,4,5,6,7,8,9,11,12,13,14]

def test184 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.fork r61 8 7 (.endCut face125) (.fork r60 1 0 (.fork r42 12 11 (.endCut face125) (.endCut face125)) (.fork r59 2 1 (.endCut face125) (.endCut face125)))) (.endCut face15))

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 14 → Fin 176 := ![41,73,16,3,4,5,6,7,8,9,11,12,13,14]

def test185 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 14 → Fin 176 := ![41,73,15,3,16,5,6,7,8,9,11,12,13,14]

def test186 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.endCut face56) (.endCut face22))

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 14 → Fin 176 := ![41,73,15,3,4,5,16,7,8,9,11,12,13,14]

def test187 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 14 → Fin 176 := ![41,73,15,3,4,5,6,7,8,16,11,12,13,14]

def test188 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 14 → Fin 176 := ![41,73,15,3,4,16,6,7,8,9,11,12,13,14]

def test189 : PaidTree.Plan ledger 14 :=
  (.fork r16 7 5 (.fork r59 2 1 (.endCut face83) (.endCut face139)) (.fork r59 2 1 (.endCut face40) (.endCut face57)))

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 14 → Fin 176 := ![41,74,15,16,4,5,98,17,99,9,11,12,13,14]

def test190 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 14 → Fin 176 := ![41,74,15,16,4,5,6,17,99,98,11,12,13,14]

def test191 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 14 → Fin 176 := ![41,74,15,16,98,5,6,17,99,9,11,12,13,14]

def test192 : PaidTree.Plan ledger 14 :=
  (.fork r62 4 0 (.endCut face135) (.endCut face141))

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 14 → Fin 176 := ![41,98,15,16,4,5,6,17,99,9,11,12,13,14]

def test193 : PaidTree.Plan ledger 14 :=
  (.endCut face114)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 14 → Fin 176 := ![41,74,15,16,4,98,6,17,99,9,11,12,13,14]

def test194 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 14 → Fin 176 := ![41,74,98,16,4,5,6,17,99,9,11,12,13,14]

def test195 : PaidTree.Plan ledger 14 :=
  (.endCut face114)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 14 → Fin 176 := ![41,74,15,16,4,5,6,17,99,9,11,12,13,14]

theorem node196 : Proves ledger selector196 := by
  refine divide (g := {6,9,4,1,5,2}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 98) node190 (by decide +kernel)
  · exact take_child (i := 9) (t := 98) node191 (by decide +kernel)
  · exact take_child (i := 4) (t := 98) node192 (by decide +kernel)
  · exact take_child (i := 1) (t := 98) node193 (by decide +kernel)
  · exact take_child (i := 5) (t := 98) node194 (by decide +kernel)
  · exact take_child (i := 2) (t := 98) node195 (by decide +kernel)

def selector197 : Fin 14 → Fin 176 := ![41,73,15,16,4,5,6,7,8,9,11,12,13,14]

def test197 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.fork r59 2 1 (.endCut face64) (.fork r16 7 3 (.fork r64 8 0 (.proved selector196 node196) (.fork r63 8 3 (.endCut face114) (.endCut face114))) (.endCut face125))) (.endCut face15))

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 14 → Fin 176 := ![41,73,15,3,4,5,6,7,8,9,11,12,13,14]

theorem node198 : Proves ledger selector198 := by
  refine divide (g := {2,4,6,9,5,3}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node185 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node186 (by decide +kernel)
  · exact take_child (i := 6) (t := 16) node187 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node188 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node189 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node197 (by decide +kernel)

def selector199 : Fin 14 → Fin 176 := ![18,75,15,86,4,5,6,41,8,101,11,12,13,14]

def test199 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 14 → Fin 176 := ![18,75,15,86,4,5,101,41,8,9,11,12,13,14]

def test200 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 14 → Fin 176 := ![18,75,15,86,4,101,6,41,8,9,11,12,13,14]

def test201 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 14 → Fin 176 := ![18,75,15,86,101,5,6,41,8,9,11,12,13,14]

def test202 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 14 → Fin 176 := ![18,75,101,86,4,5,6,41,8,9,11,12,13,14]

def test203 : PaidTree.Plan ledger 14 :=
  (.fork r65 6 3 (.endCut face55) (.endCut face70))

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 14 → Fin 176 := ![18,75,15,101,4,5,6,41,8,9,11,12,13,14]

def test204 : PaidTree.Plan ledger 14 :=
  (.endCut face71)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 14 → Fin 176 := ![18,75,15,86,4,5,6,41,8,9,11,12,13,14]

theorem node205 : Proves ledger selector205 := by
  refine divide (g := {9,6,5,4,2,3}) (t := 101) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 101) node199 (by decide +kernel)
  · exact take_child (i := 6) (t := 101) node200 (by decide +kernel)
  · exact take_child (i := 5) (t := 101) node201 (by decide +kernel)
  · exact take_child (i := 4) (t := 101) node202 (by decide +kernel)
  · exact take_child (i := 2) (t := 101) node203 (by decide +kernel)
  · exact take_child (i := 3) (t := 101) node204 (by decide +kernel)

def selector206 : Fin 14 → Fin 176 := ![18,86,15,3,4,5,6,41,8,66,11,12,13,14]

def test206 : PaidTree.Plan ledger 14 :=
  (.fork r36 9 3 (.endCut face39) (.endCut face131))

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 14 → Fin 176 := ![18,86,15,3,4,66,6,41,8,9,11,12,13,14]

def test207 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 14 → Fin 176 := ![18,86,15,3,4,5,66,41,8,9,11,12,13,14]

def test208 : PaidTree.Plan ledger 14 :=
  (.fork r36 6 3 (.endCut face55) (.fork r67 6 1 (.endCut face55) (.fork r66 6 3 (.endCut face55) (.endCut face71))))

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 14 → Fin 176 := ![18,105,15,16,72,5,6,41,8,9,11,12,13,14]

def test209 : PaidTree.Plan ledger 14 :=
  (.endCut face11)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 14 → Fin 176 := ![72,105,15,16,66,5,6,41,8,9,11,12,13,14]

def test210 : PaidTree.Plan ledger 14 :=
  (.endCut face136)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 14 → Fin 176 := ![18,105,15,16,66,72,6,41,8,9,11,12,13,14]

def test211 : PaidTree.Plan ledger 14 :=
  (.endCut face136)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 14 → Fin 176 := ![18,105,15,16,66,5,6,41,8,9,11,12,13,14]

theorem node212 : Proves ledger selector212 := by
  refine divide (g := {4,0,5}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 72) node209 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node210 (by decide +kernel)
  · exact take_child (i := 5) (t := 72) node211 (by decide +kernel)

def selector213 : Fin 14 → Fin 176 := ![18,86,15,3,66,5,6,41,8,9,11,12,13,14]

def test213 : PaidTree.Plan ledger 14 :=
  (.fork r67 4 1 (.endCut face135) (.fork r36 4 3 (.endCut face135) (.fork r68 4 1 (.endCut face135) (.proved selector212 node212))))

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 14 → Fin 176 := ![18,86,66,3,4,5,6,41,8,9,11,12,13,14]

def test214 : PaidTree.Plan ledger 14 :=
  (.fork r67 2 1 (.fork r65 6 1 (.endCut face55) (.fork r69 9 1 (.endCut face39) (.endCut face74))) (.endCut face75))

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 14 → Fin 176 := ![18,86,15,3,4,5,6,41,8,9,11,12,13,14]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {9,5,6,4,2}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 66) node206 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node207 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node208 (by decide +kernel)
  · exact take_child (i := 4) (t := 66) node213 (by decide +kernel)
  · exact take_child (i := 2) (t := 66) node214 (by decide +kernel)

def selector216 : Fin 14 → Fin 176 := ![75,73,15,86,4,5,6,41,8,66,11,12,13,14]

def test216 : PaidTree.Plan ledger 14 :=
  (.endCut face131)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 14 → Fin 176 := ![75,73,15,86,4,5,66,41,8,9,11,12,13,14]

def test217 : PaidTree.Plan ledger 14 :=
  (.fork r67 6 3 (.endCut face55) (.endCut face77))

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 14 → Fin 176 := ![75,73,15,86,66,5,6,41,8,9,11,12,13,14]

def test218 : PaidTree.Plan ledger 14 :=
  (.fork r67 4 3 (.fork r71 8 7 (.endCut face135) (.endCut face135)) (.fork r72 8 4 (.fork r68 4 3 (.endCut face135) (.endCut face125)) (.endCut face135)))

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 14 → Fin 176 := ![75,73,15,86,4,66,6,41,8,9,11,12,13,14]

def test219 : PaidTree.Plan ledger 14 :=
  (.fork r67 5 3 (.endCut face137) (.fork r73 8 3 (.endCut face79) (.fork r72 8 5 (.endCut face125) (.endCut face137))))

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 14 → Fin 176 := ![75,73,66,86,4,5,6,41,8,9,11,12,13,14]

def test220 : PaidTree.Plan ledger 14 :=
  (.endCut face80)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 14 → Fin 176 := ![75,73,15,86,4,5,6,41,8,9,11,12,13,14]

theorem node221 : Proves ledger selector221 := by
  refine divide (g := {9,6,4,5,2}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 66) node216 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node217 (by decide +kernel)
  · exact take_child (i := 4) (t := 66) node218 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node219 (by decide +kernel)
  · exact take_child (i := 2) (t := 66) node220 (by decide +kernel)

def selector222 : Fin 14 → Fin 176 := ![86,73,15,3,4,5,66,41,8,9,11,12,13,14]

def test222 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 14 → Fin 176 := ![86,73,15,3,66,5,6,41,8,9,11,12,13,14]

def test223 : PaidTree.Plan ledger 14 :=
  (.fork r67 4 0 (.endCut face135) (.fork r36 4 3 (.endCut face135) (.fork r72 8 4 (.endCut face141) (.endCut face135))))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 14 → Fin 176 := ![86,73,15,3,4,5,6,41,8,66,11,12,13,14]

def test224 : PaidTree.Plan ledger 14 :=
  (.fork r36 9 3 (.endCut face107) (.endCut face131))

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 14 → Fin 176 := ![86,73,15,3,4,66,6,41,8,9,11,12,13,14]

def test225 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 14 → Fin 176 := ![86,73,66,3,4,5,6,41,8,9,11,12,13,14]

def test226 : PaidTree.Plan ledger 14 :=
  (.endCut face84)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 14 → Fin 176 := ![86,73,15,3,4,5,6,41,8,9,11,12,13,14]

theorem node227 : Proves ledger selector227 := by
  refine divide (g := {6,4,9,5,2}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 66) node222 (by decide +kernel)
  · exact take_child (i := 4) (t := 66) node223 (by decide +kernel)
  · exact take_child (i := 9) (t := 66) node224 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node225 (by decide +kernel)
  · exact take_child (i := 2) (t := 66) node226 (by decide +kernel)

def selector228 : Fin 14 → Fin 176 := ![18,73,15,3,4,5,6,41,8,9,11,12,13,14]

def test228 : PaidTree.Plan ledger 14 :=
  (.fork r60 1 0 (.fork r70 3 1 (.proved selector205 node205) (.proved selector215 node215)) (.fork r70 3 0 (.proved selector221 node221) (.proved selector227 node227)))

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 14 → Fin 176 := ![18,73,15,3,4,5,6,7,8,9,11,12,13,14]

theorem node229 : Proves ledger selector229 := by
  refine divide (g := {6,9,4,5,2,3,0,7}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 41) node165 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node166 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node167 (by decide +kernel)
  · exact take_child (i := 5) (t := 41) node168 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node183 (by decide +kernel)
  · exact take_child (i := 3) (t := 41) node184 (by decide +kernel)
  · exact take_child (i := 0) (t := 41) node198 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node228 (by decide +kernel)

def selector230 : Fin 14 → Fin 176 := ![117,73,2,3,46,123,6,7,119,113,120,12,13,14]

def test230 : PaidTree.Plan ledger 14 :=
  (.fork r74 1 0 (.endCut face106) (.endCut face106))

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 14 → Fin 176 := ![117,73,2,3,46,5,123,7,119,113,120,12,13,14]

def test231 : PaidTree.Plan ledger 14 :=
  (.fork r80 8 0 (.fork r79 13 0 (.fork r78 9 0 (.fork r77 4 0 (.fork r76 13 4 (.fork r75 13 4 (.endCut face106) (.endCut face106)) (.endCut face106)) (.endCut face106)) (.endCut face106)) (.endCut face106)) (.endCut face106))

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 14 → Fin 176 := ![117,73,2,3,46,5,6,123,119,113,120,12,13,14]

def test232 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 14 → Fin 176 := ![117,123,2,3,46,5,6,7,119,113,120,12,13,14]

def test233 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 14 → Fin 176 := ![117,73,2,3,46,5,6,7,119,113,120,12,13,14]

theorem node234 : Proves ledger selector234 := by
  refine divide (g := {5,6,7,1}) (t := 123) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 123) node230 (by decide +kernel)
  · exact take_child (i := 6) (t := 123) node231 (by decide +kernel)
  · exact take_child (i := 7) (t := 123) node232 (by decide +kernel)
  · exact take_child (i := 1) (t := 123) node233 (by decide +kernel)

def selector235 : Fin 14 → Fin 176 := ![117,73,2,3,46,5,6,7,96,112,11,12,13,14]

def test235 : PaidTree.Plan ledger 14 :=
  (.fork r83 10 0 (.fork r82 8 1 (.fork r81 9 0 (.proved selector234 node234) (.endCut face106)) (.endCut face106)) (.endCut face106))

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 14 → Fin 176 := ![111,73,2,3,46,5,117,7,130,112,11,12,13,14]

def test236 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 14 → Fin 176 := ![15,73,2,3,46,111,117,7,130,112,11,12,13,14]

def test237 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 14 → Fin 176 := ![133,73,2,3,46,5,117,7,131,132,11,12,13,14]

def test238 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 14 → Fin 176 := ![15,73,2,3,133,5,117,7,131,132,11,12,13,14]

def test239 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,117,7,133,132,11,12,13,14]

def test240 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,117,7,131,132,11,12,13,14]

theorem node241 : Proves ledger selector241 := by
  refine divide (g := {0,4,8}) (t := 133) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 133) node238 (by decide +kernel)
  · exact take_child (i := 4) (t := 133) node239 (by decide +kernel)
  · exact take_child (i := 8) (t := 133) node240 (by decide +kernel)

def selector242 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,117,7,130,111,11,12,13,14]

def test242 : PaidTree.Plan ledger 14 :=
  (.fork r85 8 5 (.fork r84 9 0 (.proved selector241 node241) (.endCut face106)) (.endCut face107))

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,117,7,130,112,11,12,13,14]

theorem node243 : Proves ledger selector243 := by
  refine divide (g := {0,5,9}) (t := 111) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 111) node236 (by decide +kernel)
  · exact take_child (i := 5) (t := 111) node237 (by decide +kernel)
  · exact take_child (i := 9) (t := 111) node242 (by decide +kernel)

def selector244 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,117,7,96,112,11,12,13,14]

def test244 : PaidTree.Plan ledger 14 :=
  (.fork r86 8 2 (.proved selector243 node243) (.endCut face55))

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 14 → Fin 176 := ![15,73,2,3,46,117,6,7,96,112,11,12,13,14]

def test245 : PaidTree.Plan ledger 14 :=
  (.fork r87 4 1 (.endCut face107) (.endCut face107))

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,6,117,96,112,11,12,13,14]

def test246 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 14 → Fin 176 := ![15,73,2,117,46,5,6,7,96,112,11,12,13,14]

def test247 : PaidTree.Plan ledger 14 :=
  (.fork r88 9 0 (.endCut face107) (.endCut face106))

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 14 → Fin 176 := ![15,73,2,3,46,5,6,7,96,112,11,12,13,14]

theorem node248 : Proves ledger selector248 := by
  refine divide (g := {0,6,5,7,3}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 117) node235 (by decide +kernel)
  · exact take_child (i := 6) (t := 117) node244 (by decide +kernel)
  · exact take_child (i := 5) (t := 117) node245 (by decide +kernel)
  · exact take_child (i := 7) (t := 117) node246 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node247 (by decide +kernel)

def selector249 : Fin 14 → Fin 176 := ![134,73,2,3,124,123,139,7,136,9,121,12,13,135]

def test249 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 14 → Fin 176 := ![134,73,2,3,139,123,6,7,136,9,121,12,13,135]

def test250 : PaidTree.Plan ledger 14 :=
  (.fork r93 10 5 (.fork r92 5 0 (.fork r91 4 0 (.fork r90 2 0 (.endCut face106) (.fork r89 13 4 (.endCut face106) (.endCut face106))) (.endCut face106)) (.endCut face106)) (.endCut face106))

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 14 → Fin 176 := ![134,139,2,3,124,123,6,7,136,9,121,12,13,135]

def test251 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 14 → Fin 176 := ![134,73,2,3,124,123,6,7,136,9,121,12,13,135]

theorem node252 : Proves ledger selector252 := by
  refine divide (g := {6,4,1}) (t := 139) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 139) node249 (by decide +kernel)
  · exact take_child (i := 4) (t := 139) node250 (by decide +kernel)
  · exact take_child (i := 1) (t := 139) node251 (by decide +kernel)

def selector253 : Fin 14 → Fin 176 := ![134,73,2,3,124,5,123,7,136,9,121,12,13,135]

def test253 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 14 → Fin 176 := ![134,73,2,3,124,5,6,123,136,9,121,12,13,135]

def test254 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 14 → Fin 176 := ![134,123,2,3,124,5,6,7,136,9,121,12,13,135]

def test255 : PaidTree.Plan ledger 14 :=
  (.fork r95 10 6 (.fork r94 13 5 (.endCut face106) (.endCut face106)) (.endCut face106))

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
