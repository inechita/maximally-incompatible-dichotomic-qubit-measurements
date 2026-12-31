import QubitMeasurements.Seven.TenA10FastTree739Part00

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem node739A_125 : Proves book739 ![0,1,2,22,5,6,12,13,23,10,11] :=
  thin safe739_6 ![0,1,2,13,4,5,8,9,14,6,7] (by decide +kernel)

theorem node739A_126 : Proves book739 ![0,1,2,23,5,6,12,13,9,10,24] :=
  thin safe739_2 ![0,1,2,10,4,5,8,9,6,7,11] (by decide +kernel)

theorem node739A_127 : Proves book739 ![33,1,2,24,5,6,12,13,9,10,11] :=
  thin safe739_10 ![10,0,1,9,2,3,7,8,4,5,6] (by decide +kernel)

theorem node739A_128 : Proves book739 ![0,35,2,33,5,6,12,13,9,14,11] :=
  thin safe739_12 ![0,15,1,13,3,4,8,9,5,10,7] (by decide +kernel)

theorem node739A_129 : Proves book739 ![0,1,2,35,18,6,19,13,9,14,11] :=
  thin safe739_14 ![0,1,2,10,8,3,9,6,4,7,5] (by decide +kernel)

theorem node739A_130 : Proves book739 ![0,1,2,35,18,6,12,19,9,14,11] :=
  thin safe739_15 ![0,1,2,10,8,3,6,9,4,7,5] (by decide +kernel)

theorem node739A_131 : Proves book739 ![0,1,2,35,18,6,12,13,9,14,11] :=
  by_pair 6 7 pair739_10 node739A_129 node739A_130 (by decide +kernel)

theorem node739A_132 : Proves book739 ![0,1,2,35,5,6,12,18,9,14,11] :=
  thin safe739_13 ![0,1,2,10,3,4,7,9,5,8,6] (by decide +kernel)

theorem node739A_133 : Proves book739 ![0,1,2,35,5,6,12,13,9,14,11] :=
  by_pair 4 7 pair739_23 node739A_131 node739A_132 (by decide +kernel)

theorem node739A_134 : Proves book739 ![0,1,2,33,5,6,12,13,9,14,11] :=
  by_pair 1 3 pair739_15 node739A_128 node739A_133 (by decide +kernel)

theorem node739A_135 : Proves book739 ![0,1,2,33,5,6,12,14,9,10,11] :=
  thin safe739_11 ![0,1,2,10,3,4,8,9,5,6,7] (by decide +kernel)

theorem node739A_136 : Proves book739 ![0,1,2,33,5,6,12,13,9,10,11] :=
  by_pair 9 7 pair739_9 node739A_134 node739A_135 (by decide +kernel)

theorem node739A_137 : Proves book739 ![0,1,2,24,5,6,12,13,9,10,11] :=
  by_pair 0 3 pair739_14 node739A_127 node739A_136 (by decide +kernel)

theorem node739A_138 : Proves book739 ![0,1,2,23,5,6,12,13,9,10,11] :=
  by_pair 10 3 pair739_13 node739A_126 node739A_137 (by decide +kernel)

theorem node739A_139 : Proves book739 ![0,1,2,22,5,6,12,13,9,10,11] :=
  by_pair 8 3 pair739_12 node739A_125 node739A_138 (by decide +kernel)

theorem node739A_140 : Proves book739 ![0,1,2,3,5,6,12,22,23,10,11] :=
  thin safe739_6 ![0,1,2,3,4,5,8,13,14,6,7] (by decide +kernel)

theorem node739A_141 : Proves book739 ![0,1,2,3,5,6,12,23,9,10,24] :=
  thin safe739_2 ![0,1,2,3,4,5,8,10,6,7,11] (by decide +kernel)

theorem node739A_142 : Proves book739 ![33,1,2,3,17,6,12,24,9,10,11] :=
  thin safe739_25 ![12,0,1,2,8,3,7,9,4,5,6] (by decide +kernel)

theorem node739A_143 : Proves book739 ![0,1,2,20,17,6,12,33,21,10,11] :=
  thin safe739_6 ![0,1,2,11,10,5,8,17,12,6,7] (by decide +kernel)

theorem node739A_144 : Proves book739 ![0,1,2,21,17,6,12,33,9,10,11] :=
  thin safe739_28 ![0,1,2,11,10,4,8,12,5,6,7] (by decide +kernel)

theorem node739A_145 : Proves book739 ![0,1,2,20,17,6,12,33,9,10,11] :=
  by_pair 8 3 pair739_17 node739A_143 node739A_144 (by decide +kernel)

theorem node739A_146 : Proves book739 ![0,1,2,3,17,6,20,33,9,10,11] :=
  thin safe739_80 ![0,1,2,3,10,6,11,12,7,8,9] (by decide +kernel)

theorem node739A_147 : Proves book739 ![0,1,2,3,17,6,12,33,9,10,11] :=
  by_pair 3 6 pair739_16 node739A_145 node739A_146 (by decide +kernel)

theorem node739A_148 : Proves book739 ![0,1,2,3,17,6,12,24,9,10,11] :=
  by_pair 0 7 pair739_14 node739A_142 node739A_147 (by decide +kernel)

theorem node739A_149 : Proves book739 ![0,1,2,3,5,6,17,24,9,10,11] :=
  thin safe739_3 ![0,1,2,3,4,5,9,10,6,7,8] (by decide +kernel)

theorem node739A_150 : Proves book739 ![0,1,2,3,5,6,12,24,9,10,11] :=
  by_pair 4 6 pair739_24 node739A_148 node739A_149 (by decide +kernel)

theorem node739A_151 : Proves book739 ![0,1,2,3,5,6,12,23,9,10,11] :=
  by_pair 10 7 pair739_13 node739A_141 node739A_150 (by decide +kernel)

theorem node739A_152 : Proves book739 ![0,1,2,3,5,6,12,22,9,10,11] :=
  by_pair 8 7 pair739_12 node739A_140 node739A_151 (by decide +kernel)

theorem node739A_153 : Proves book739 ![0,1,2,3,5,6,12,13,9,10,11] :=
  by_pair 3 7 pair739_11 node739A_139 node739A_152 (by decide +kernel)

theorem node739A_154 : Proves book739 ![0,1,2,3,5,6,13,8,9,10,11] :=
  thin safe739_0 ![0,1,2,3,4,5,10,6,7,8,9] (by decide +kernel)

theorem node739A_155 : Proves book739 ![0,1,2,3,5,6,12,8,9,10,11] :=
  by_pair 7 6 pair739_1 node739A_153 node739A_154 (by decide +kernel)

theorem node739A_156 : Proves book739 ![0,1,2,3,5,6,7,8,9,10,11] :=
  by_pair 4 6 pair739_0 node739A_124 node739A_155 (by decide +kernel)

theorem face739A : Bounded source739 ((Finset.univ : Finset (Fin 12)).erase 4) :=
  from_selector (![0,1,2,3,0,4,5,6,7,8,9,10] : Fin 12 → Fin 11)
    (by decide +kernel) (by decide +kernel) payable739 node739A_156

theorem node739B_158 : Proves book739 ![0,1,2,25,4,12,6,15,9,10,26] :=
  thin safe739_57 ![0,1,2,12,4,9,5,10,7,8,13] (by decide +kernel)

theorem node739B_159 : Proves book739 ![0,1,2,26,4,12,6,15,9,10,11] :=
  thin safe739_58 ![0,1,2,10,3,8,4,9,5,6,7] (by decide +kernel)

theorem node739B_160 : Proves book739 ![0,1,2,25,4,12,6,15,9,10,11] :=
  by_pair 10 3 pair739_22 node739B_158 node739B_159 (by decide +kernel)

theorem node739B_161 : Proves book739 ![0,1,2,3,4,12,6,25,9,10,26] :=
  thin safe739_57 ![0,1,2,3,4,9,5,12,7,8,13] (by decide +kernel)

theorem node739B_162 : Proves book739 ![0,1,2,20,4,12,6,26,21,10,11] :=
  thin safe739_81 ![0,1,2,9,3,7,4,11,10,5,6] (by decide +kernel)

theorem node739B_163 : Proves book739 ![0,1,2,21,4,12,6,26,9,10,11] :=
  thin safe739_62 ![0,1,2,9,3,8,4,10,5,6,7] (by decide +kernel)

theorem node739B_164 : Proves book739 ![0,1,2,20,4,12,6,26,9,10,11] :=
  by_pair 8 3 pair739_17 node739B_162 node739B_163 (by decide +kernel)

theorem node739B_165 : Proves book739 ![0,1,2,3,4,20,6,26,9,10,11] :=
  thin safe739_87 ![0,1,2,3,4,9,5,10,6,7,8] (by decide +kernel)

theorem node739B_166 : Proves book739 ![0,1,2,3,4,12,6,26,9,10,11] :=
  by_pair 3 5 pair739_16 node739B_164 node739B_165 (by decide +kernel)

theorem node739B_167 : Proves book739 ![0,1,2,3,4,12,6,25,9,10,11] :=
  by_pair 10 7 pair739_22 node739B_161 node739B_166 (by decide +kernel)

theorem node739B_168 : Proves book739 ![0,1,2,3,4,12,6,15,9,10,11] :=
  by_pair 3 7 pair739_21 node739B_160 node739B_167 (by decide +kernel)

theorem node739B_169 : Proves book739 ![0,1,2,3,4,15,6,7,9,10,11] :=
  thin safe739_83 ![0,1,2,3,4,10,5,6,7,8,9] (by decide +kernel)

theorem node739B_170 : Proves book739 ![0,1,2,3,4,12,6,7,9,10,11] :=
  by_pair 7 5 pair739_18 node739B_168 node739B_169 (by decide +kernel)

theorem node739B_171 : Proves book739 ![0,1,2,20,4,17,6,12,21,10,11] :=
  thin safe739_81 ![0,1,2,9,3,8,4,7,10,5,6] (by decide +kernel)

theorem node739B_172 : Proves book739 ![0,1,2,21,4,17,6,12,9,10,11] :=
  thin safe739_28 ![0,1,2,11,3,10,4,8,5,6,7] (by decide +kernel)

theorem node739B_173 : Proves book739 ![0,1,2,20,4,17,6,12,9,10,11] :=
  by_pair 8 3 pair739_17 node739B_171 node739B_172 (by decide +kernel)

theorem node739B_174 : Proves book739 ![0,1,2,3,4,17,6,20,9,10,11] :=
  thin safe739_80 ![0,1,2,3,4,10,6,11,7,8,9] (by decide +kernel)

theorem node739B_175 : Proves book739 ![0,1,2,3,4,17,6,12,9,10,11] :=
  by_pair 3 7 pair739_16 node739B_173 node739B_174 (by decide +kernel)

theorem node739B_176 : Proves book739 ![0,1,2,3,4,5,6,17,9,10,11] :=
  thin safe739_80 ![0,1,2,3,4,5,6,10,7,8,9] (by decide +kernel)

theorem node739B_177 : Proves book739 ![0,1,2,3,4,5,6,12,9,10,11] :=
  by_pair 5 7 pair739_24 node739B_175 node739B_176 (by decide +kernel)

theorem node739B_178 : Proves book739 ![0,1,2,3,4,5,6,7,9,10,11] :=
  by_pair 5 7 pair739_0 node739B_170 node739B_177 (by decide +kernel)

theorem face739B : Bounded source739 ((Finset.univ : Finset (Fin 12)).erase 8) :=
  from_selector (![0,1,2,3,4,5,6,7,0,8,9,10] : Fin 12 → Fin 11)
    (by decide +kernel) (by decide +kernel) payable739 node739B_178

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
