import QubitMeasurements.Seven.TenJoint1947AltOps00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector110 : Fin 13 → Fin 217 := ![171,172,173,174,175,176,177,178,179,9,10,11,12]

def test110 : PaidTree.Plan ledger 13 :=
  (.fork r154 3 6 (.fork r150 8 11 (.endCut face333) (.fork r149 8 10 (.endCut face333) (.fork r148 1 12 (.endCut face335) (.fork r147 3 6 (.endCut face336) (.fork r146 9 1 (.fork r145 6 4 (.endCut face337) (.endCut face338)) (.endCut face339)))))) (.fork r153 0 10 (.endCut face340) (.fork r152 1 11 (.endCut face341) (.fork r148 1 12 (.endCut face341) (.fork r151 1 9 (.endCut face341) (.endCut face342))))))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 10 → Fin 217 := ![14,15,16,23,43,190,19,42,21,22]

def test111 : PaidTree.Plan ledger 10 :=
  (.fork r17 0 4 (.fork r16 1 0 (.endCut face354) (.endCut face348)) (.fork r16 1 4 (.endCut face356) (.fork r159 7 4 (.endCut face357) (.fork r158 8 4 (.endCut face358) (.endCut face359)))))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 10 → Fin 217 := ![14,15,42,23,43,190,19,20,21,22]

def test112 : PaidTree.Plan ledger 10 :=
  (.fork r17 0 4 (.endCut face360) (.fork r16 1 4 (.endCut face361) (.fork r15 3 6 (.fork r159 2 4 (.endCut face362) (.endCut face363)) (.fork r159 2 4 (.endCut face365) (.fork r162 2 7 (.endCut face365) (.fork r161 3 7 (.endCut face366) (.fork r158 8 4 (.endCut face367) (.fork r160 2 3 (.endCut face368) (.endCut face369)))))))))

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 10 → Fin 217 := ![14,15,16,42,43,190,19,20,21,22]

def test113 : PaidTree.Plan ledger 10 :=
  (.fork r17 0 4 (.fork r16 1 0 (.endCut face372) (.endCut face348)) (.fork r16 1 4 (.endCut face372) (.endCut face373)))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 10 → Fin 217 := ![14,15,16,23,43,190,19,20,21,22]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {7,2,3}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 42) node111 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node112 (by decide +kernel)
  · exact take_child (i := 3) (t := 42) node113 (by decide +kernel)

def selector115 : Fin 10 → Fin 217 := ![14,15,16,17,48,189,36,20,198,22]

def test115 : PaidTree.Plan ledger 10 :=
  (.endCut face376)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 10 → Fin 217 := ![198,15,16,17,48,189,36,20,21,22]

def test116 : PaidTree.Plan ledger 10 :=
  (.endCut face377)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 10 → Fin 217 := ![14,15,16,17,48,189,198,20,21,22]

def test117 : PaidTree.Plan ledger 10 :=
  (.endCut face383)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 10 → Fin 217 := ![14,15,16,17,48,189,36,198,21,22]

def test118 : PaidTree.Plan ledger 10 :=
  (.endCut face379)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 10 → Fin 217 := ![14,15,16,17,48,189,36,20,21,22]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {8,0,6,7}) (t := 198) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 198) node115 (by decide +kernel)
  · exact take_child (i := 0) (t := 198) node116 (by decide +kernel)
  · exact take_child (i := 6) (t := 198) node117 (by decide +kernel)
  · exact take_child (i := 7) (t := 198) node118 (by decide +kernel)

def selector120 : Fin 10 → Fin 217 := ![14,15,16,199,201,189,42,20,21,22]

def test120 : PaidTree.Plan ledger 10 :=
  (.endCut face402)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 10 → Fin 217 := ![14,15,42,199,201,189,23,20,21,22]

def test121 : PaidTree.Plan ledger 10 :=
  (.endCut face403)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 10 → Fin 217 := ![14,15,16,199,201,189,23,42,21,22]

def test122 : PaidTree.Plan ledger 10 :=
  (.endCut face436)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 10 → Fin 217 := ![14,15,16,199,201,189,23,20,21,22]

theorem node123 : Proves ledger selector123 := by
  refine divide (g := {6,2,7}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 42) node120 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node121 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node122 (by decide +kernel)

def selector124 : Fin 10 → Fin 217 := ![14,15,16,36,201,199,42,20,21,22]

def test124 : PaidTree.Plan ledger 10 :=
  (.fork r182 3 4 (.endCut face402) (.endCut face435))

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 10 → Fin 217 := ![14,15,42,36,201,199,23,20,21,22]

def test125 : PaidTree.Plan ledger 10 :=
  (.endCut face87)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 10 → Fin 217 := ![14,15,16,36,201,199,23,42,21,22]

def test126 : PaidTree.Plan ledger 10 :=
  (.endCut face436)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 10 → Fin 217 := ![14,15,16,36,201,199,23,20,21,22]

theorem node127 : Proves ledger selector127 := by
  refine divide (g := {6,2,7}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 42) node124 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node125 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node126 (by decide +kernel)

def selector128 : Fin 10 → Fin 217 := ![14,15,16,36,18,189,23,20,21,22]

def test128 : PaidTree.Plan ledger 10 :=
  (.fork r183 3 5 (.fork r18 6 4 (.fork r17 0 6 (.fork r16 1 0 (.endCut face387) (.endCut face385)) (.fork r16 1 6 (.endCut face387) (.endCut face383))) (.fork r17 0 4 (.fork r16 1 0 (.endCut face384) (.endCut face385)) (.fork r16 1 4 (.fork r5 6 1 (.endCut face387) (.fork r3 6 1 (.endCut face387) (.fork r2 2 1 (.endCut face388) (.endCut face19)))) (.fork r5 6 4 (.fork r164 1 6 (.endCut face430) (.endCut face391)) (.fork r164 1 4 (.fork r171 0 1 (.endCut face392) (.fork r170 6 1 (.endCut face394) (.fork r169 6 1 (.fork r166 6 3 (.endCut face394) (.fork r165 2 3 (.endCut face388) (.endCut face432))) (.fork r168 2 1 (.endCut face388) (.fork r167 7 1 (.endCut face66) (.fork r3 6 4 (.endCut face387) (.fork r2 2 4 (.endCut face388) (.endCut face433)))))))) (.proved selector123 node123)))))) (.fork r18 6 4 (.fork r17 0 6 (.fork r16 1 0 (.endCut face414) (.endCut face413)) (.fork r16 1 6 (.endCut face414) (.fork r31 3 4 (.fork r23 2 3 (.endCut face374) (.endCut face383)) (.fork r23 2 4 (.endCut face374) (.fork r42 7 4 (.fork r172 6 7 (.endCut face52) (.endCut face52)) (.fork r173 3 6 (.endCut face383) (.endCut face411))))))) (.fork r17 0 4 (.fork r16 1 0 (.endCut face412) (.endCut face413)) (.fork r16 1 4 (.fork r5 6 1 (.endCut face414) (.fork r175 1 3 (.fork r174 2 1 (.endCut face388) (.endCut face416)) (.fork r174 2 3 (.endCut face388) (.fork r3 6 1 (.endCut face387) (.fork r2 2 1 (.endCut face388) (.endCut face428)))))) (.fork r5 6 4 (.fork r177 2 6 (.endCut face44) (.fork r176 7 6 (.endCut face420) (.fork r173 3 4 (.endCut face391) (.endCut face421)))) (.fork r164 1 4 (.fork r181 1 3 (.fork r180 0 1 (.endCut face413) (.fork r179 2 1 (.endCut face388) (.fork r178 7 1 (.endCut face314) (.fork r175 4 3 (.fork r174 2 4 (.endCut face388) (.endCut face426)) (.fork r174 2 3 (.endCut face388) (.fork r3 6 4 (.endCut face387) (.fork r2 2 4 (.endCut face388) (.endCut face428)))))))) (.fork r171 0 1 (.endCut face392) (.fork r170 6 1 (.endCut face430) (.fork r180 0 3 (.endCut face392) (.fork r169 6 1 (.fork r166 6 5 (.endCut face394) (.endCut face432)) (.fork r179 2 3 (.endCut face388) (.fork r178 7 3 (.endCut face314) (.fork r168 2 1 (.endCut face388) (.fork r167 7 1 (.endCut face314) (.fork r3 6 4 (.endCut face387) (.fork r2 2 4 (.endCut face388) (.endCut face433)))))))))))) (.proved selector127 node127)))))))

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 10 → Fin 217 := ![14,15,16,17,18,189,19,20,21,22]

def test129 : PaidTree.Plan ledger 10 :=
  (.fork r46 3 6 (.fork r163 3 5 (.fork r157 3 4 (.fork r155 3 2 (.endCut face343) (.endCut face345)) (.fork r156 2 4 (.endCut face345) (.endCut face346))) (.fork r18 3 4 (.fork r17 0 3 (.fork r16 1 0 (.endCut face372) (.endCut face348)) (.fork r16 1 3 (.endCut face372) (.fork r157 5 4 (.fork r156 2 5 (.endCut face345) (.endCut face343)) (.fork r156 2 4 (.endCut face345) (.endCut face346))))) (.proved selector114 node114))) (.fork r45 6 3 (.fork r31 6 4 (.fork r23 2 6 (.endCut face374) (.endCut face383)) (.fork r23 2 4 (.endCut face374) (.proved selector119 node119))) (.proved selector128 node128)))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
