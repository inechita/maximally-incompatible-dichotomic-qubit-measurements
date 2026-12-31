import QubitMeasurements.Seven.TenJCloseOps4

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector16 : Fin 12 → Fin 579 := ![17,20,12,3,4,5,6,34,8,48,10,25]

def test16 : PaidTree.Plan ledger 12 :=
  (.fork r313 7 0 (.fork r302 9 0 (.proved selector13 node13) (.fork r33 9 5 (.fork r279 7 2 (.fork r301 9 1 (.fork r293 5 0 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.proved selector14 node14)) (.fork r293 5 0 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.fork r300 9 2 (.fork r277 7 5 (.fork r299 5 1 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.fork r291 5 0 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.fork r298 9 5 (.fork r275 7 2 (.fork r22 11 2 (.fork r297 2 1 (.endCut face303) (.fork r289 2 0 (.endCut face303) (.fork r296 9 2 (.fork r273 7 5 (.fork r295 2 1 (.endCut face303) (.fork r281 2 0 (.endCut face303) (.fork r294 9 2 (.fork r271 7 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face318))) (.endCut face303)) (.endCut face303)) (.endCut face303)))) (.endCut face301)) (.endCut face303)))) (.endCut face303)) (.endCut face303)) (.fork r22 11 2 (.endCut face301) (.endCut face303))))) (.fork r22 11 2 (.endCut face301) (.endCut face303))) (.endCut face303)))) (.endCut face303)) (.fork r22 11 2 (.endCut face301) (.endCut face303)))) (.fork r25 7 2 (.fork r33 9 5 (.fork r161 7 2 (.fork r312 2 0 (.endCut face303) (.fork r301 9 1 (.proved selector15 node15) (.fork r300 9 2 (.fork r158 7 5 (.fork r307 5 0 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.fork r299 5 1 (.fork r22 11 2 (.endCut face301) (.endCut face303)) (.fork r298 9 5 (.fork r306 2 0 (.endCut face303) (.fork r157 7 2 (.fork r297 2 1 (.endCut face303) (.fork r22 11 2 (.fork r296 9 2 (.fork r305 5 0 (.endCut face301) (.fork r155 7 5 (.fork r295 2 1 (.endCut face303) (.fork r294 9 2 (.fork r304 2 0 (.endCut face303) (.fork r311 5 1 (.endCut face301) (.fork r153 7 2 (.fork r310 9 5 (.fork r258 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face318))) (.endCut face303)) (.endCut face303)) (.endCut face301)) (.endCut face303)))) (.endCut face303))) (.endCut face301))) (.endCut face303)) (.endCut face303))) (.endCut face303))) (.fork r22 11 2 (.endCut face301) (.endCut face303))))) (.fork r22 11 2 (.endCut face301) (.endCut face303))) (.endCut face303)))) (.endCut face303)) (.fork r22 11 2 (.endCut face301) (.endCut face303))) (.endCut face303)))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 12 → Fin 579 := ![25,20,12,3,4,5,6,101,8,49,10,251]

def test17 : PaidTree.Plan ledger 12 :=
  (.fork r301 9 1 (.fork r160 7 1 (.fork r0 6 1 (.endCut face33) (.fork r321 11 2 (.fork r292 9 5 (.fork r121 7 5 (.fork r320 11 2 (.fork r290 9 2 (.fork r319 2 0 (.endCut face303) (.fork r318 11 2 (.fork r119 7 5 (.fork r288 9 2 (.fork r6 8 1 (.endCut face147) (.fork r317 11 2 (.fork r118 7 2 (.fork r286 9 5 (.fork r316 11 2 (.fork r315 2 0 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r4 10 5 (.fork r147 8 3 (.endCut face147) (.fork r44 2 1 (.endCut face303) (.endCut face337))) (.endCut face444))) (.endCut face303))) (.endCut face303)) (.endCut face301)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face301)) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303))) (.fork r158 7 5 (.fork r321 11 2 (.fork r292 9 5 (.fork r146 5 1 (.fork r319 2 0 (.endCut face303) (.endCut face301)) (.fork r320 11 2 (.fork r157 7 2 (.fork r319 2 0 (.endCut face303) (.fork r290 9 2 (.fork r318 11 2 (.fork r145 2 1 (.endCut face303) (.fork r155 7 5 (.fork r288 9 2 (.fork r317 11 2 (.fork r144 5 1 (.endCut face301) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face318))) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face301))) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face303))) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301)))) (.fork r300 9 2 (.fork r158 7 5 (.fork r321 11 2 (.fork r299 5 1 (.fork r319 2 0 (.endCut face303) (.endCut face301)) (.fork r298 9 5 (.fork r320 11 2 (.fork r157 7 2 (.fork r297 2 1 (.endCut face303) (.fork r296 9 2 (.fork r319 2 0 (.endCut face303) (.fork r318 11 2 (.fork r155 7 5 (.fork r295 2 1 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.fork r186 3 2 (.endCut face380) (.endCut face303)))) (.endCut face303))) (.endCut face301)) (.endCut face303))) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301)))) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303)))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector18 : Fin 12 → Fin 579 := ![25,20,12,3,4,5,6,101,8,250,10,102]

def test18 : PaidTree.Plan ledger 12 :=
  (.fork r329 9 1 (.fork r160 7 1 (.fork r0 6 1 (.endCut face33) (.fork r321 9 2 (.fork r121 7 5 (.fork r320 9 2 (.fork r6 8 1 (.endCut face433) (.fork r165 11 2 (.fork r319 2 0 (.endCut face303) (.fork r318 9 2 (.fork r119 7 5 (.fork r317 9 2 (.fork r118 7 2 (.fork r316 9 2 (.fork r163 11 2 (.fork r116 7 2 (.fork r330 9 2 (.fork r315 2 0 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r4 10 5 (.fork r147 8 3 (.endCut face147) (.fork r44 2 1 (.endCut face303) (.endCut face337))) (.endCut face444))) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face301)) (.endCut face303))) (.endCut face303))) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303))) (.fork r158 7 5 (.fork r321 9 2 (.fork r146 5 1 (.fork r319 2 0 (.endCut face303) (.endCut face301)) (.fork r320 9 2 (.fork r157 7 2 (.fork r165 11 2 (.fork r319 2 0 (.endCut face303) (.fork r318 9 2 (.fork r145 2 1 (.endCut face303) (.fork r155 7 5 (.fork r317 9 2 (.fork r144 5 1 (.endCut face301) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face320))) (.endCut face303))) (.endCut face303)) (.endCut face448))) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301)))) (.fork r328 9 2 (.fork r158 7 5 (.fork r327 2 1 (.endCut face303) (.fork r326 9 2 (.fork r325 2 1 (.endCut face303) (.fork r157 7 2 (.fork r324 9 2 (.fork r165 11 2 (.fork r323 2 1 (.endCut face303) (.fork r319 2 0 (.endCut face303) (.fork r322 9 2 (.fork r155 7 5 (.fork r332 2 1 (.endCut face303) (.fork r331 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face320))) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.endCut face303)))) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303))) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303)))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 12 → Fin 579 := ![17,20,12,3,4,5,6,34,8,38,10,11]

def test19 : PaidTree.Plan ledger 12 :=
  (.fork r7 11 0 (.fork r34 9 2 (.proved selector16 node16) (.fork r4 10 5 (.fork r0 6 1 (.endCut face33) (.fork r10 11 0 (.fork r314 9 0 (.endCut face316) (.endCut face303)) (.endCut face303))) (.endCut face281))) (.fork r34 9 2 (.fork r25 7 2 (.fork r334 11 9 (.fork r33 9 5 (.fork r161 7 2 (.fork r329 11 1 (.proved selector17 node17) (.fork r300 9 2 (.fork r328 11 2 (.fork r158 7 5 (.fork r327 2 1 (.endCut face303) (.fork r326 11 2 (.fork r298 9 5 (.fork r325 2 1 (.endCut face303) (.fork r157 7 2 (.fork r324 11 2 (.fork r296 9 2 (.fork r323 2 1 (.endCut face303) (.fork r319 2 0 (.endCut face303) (.fork r322 11 2 (.fork r155 7 5 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.fork r186 3 2 (.endCut face380) (.endCut face303)))) (.endCut face303)) (.endCut face448)) (.endCut face303)))) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303))) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.endCut face301))) (.fork r92 11 1 (.fork r161 7 2 (.proved selector18 node18) (.endCut face303)) (.fork r161 7 2 (.fork r37 11 2 (.fork r328 9 2 (.fork r158 7 5 (.fork r326 9 2 (.fork r157 7 2 (.fork r324 9 2 (.fork r172 2 1 (.endCut face303) (.fork r171 11 2 (.fork r319 2 0 (.endCut face303) (.fork r322 9 2 (.fork r155 7 5 (.fork r331 9 2 (.fork r153 7 2 (.fork r333 9 2 (.fork r170 2 1 (.endCut face303) (.fork r315 2 0 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face147) (.endCut face318))) (.endCut face303)))) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.endCut face303))) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.fork r319 2 0 (.endCut face303) (.fork r171 11 2 (.endCut face301) (.endCut face303)))) (.endCut face303)) (.endCut face303)) (.endCut face303)))) (.endCut face303)) (.endCut face303)))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector20 : Fin 12 → Fin 579 := ![21,265,12,3,4,5,6,23,8,154,10,11]

def test20 : PaidTree.Plan ledger 12 :=
  (.fork r30 11 0 (.fork r178 9 2 (.fork r177 9 5 (.fork r338 3 1 (.fork r6 8 0 (.endCut face433) (.fork r29 11 2 (.fork r345 6 3 (.endCut face33) (.fork r4 10 5 (.fork r44 2 0 (.fork r342 10 2 (.endCut face360) (.endCut face360)) (.fork r344 8 3 (.endCut face305) (.fork r343 11 0 (.endCut face337) (.endCut face353)))) (.endCut face301))) (.fork r4 10 5 (.endCut face383) (.endCut face301)))) (.fork r29 11 2 (.fork r345 6 1 (.endCut face33) (.fork r176 9 2 (.fork r6 8 0 (.endCut face305) (.fork r175 9 5 (.fork r174 11 2 (.fork r173 9 2 (.fork r4 10 5 (.fork r110 3 0 (.fork r44 2 0 (.endCut face303) (.fork r107 3 2 (.endCut face299) (.endCut face303))) (.fork r348 9 2 (.fork r347 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r346 7 0 (.fork r109 2 0 (.endCut face303) (.endCut face300)) (.endCut face300))) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face448))) (.endCut face303))) (.endCut face339))) (.endCut face301)) (.fork r4 10 5 (.fork r3 10 5 (.fork r6 8 0 (.endCut face433) (.fork r338 3 1 (.endCut face383) (.endCut face385))) (.endCut face359)) (.endCut face301))) (.fork r37 11 2 (.fork r178 9 2 (.fork r177 9 5 (.fork r338 3 1 (.fork r345 6 3 (.endCut face33) (.fork r184 2 0 (.endCut face365) (.fork r344 8 3 (.endCut face305) (.endCut face353)))) (.fork r184 2 0 (.endCut face339) (.fork r345 6 1 (.endCut face33) (.fork r183 11 9 (.fork r176 9 2 (.fork r182 11 2 (.fork r175 9 5 (.fork r181 11 2 (.fork r180 2 0 (.endCut face303) (.fork r173 9 2 (.fork r179 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.fork r171 11 2 (.fork r182 9 2 (.fork r181 9 2 (.fork r180 2 0 (.endCut face303) (.fork r179 9 2 (.fork r168 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face303)))))) (.fork r171 11 2 (.endCut face301) (.endCut face359))) (.fork r4 10 5 (.fork r338 3 1 (.endCut face383) (.endCut face385)) (.endCut face359))) (.fork r4 10 5 (.fork r338 3 1 (.endCut face383) (.endCut face385)) (.endCut face359))))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 12 → Fin 579 := ![23,265,12,3,4,5,6,165,8,154,10,11]

def test21 : PaidTree.Plan ledger 12 :=
  (.fork r366 11 9 (.fork r178 9 2 (.fork r196 7 2 (.fork r338 3 1 (.fork r345 6 3 (.endCut face33) (.fork r344 8 3 (.endCut face305) (.fork r356 3 2 (.endCut face350) (.endCut face365)))) (.fork r364 11 2 (.fork r363 9 1 (.fork r361 11 2 (.fork r345 6 1 (.endCut face33) (.fork r360 9 5 (.fork r192 7 5 (.fork r359 11 2 (.fork r358 9 2 (.fork r191 7 2 (.fork r357 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face305) (.fork r4 10 5 (.endCut face352) (.endCut face448)))) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.endCut face448))) (.endCut face339)) (.fork r177 9 5 (.fork r361 11 2 (.fork r362 5 1 (.endCut face448) (.fork r192 7 5 (.fork r176 9 2 (.fork r359 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face305) (.endCut face440))) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448))) (.endCut face339)) (.endCut face448))) (.endCut face339))) (.fork r4 10 5 (.fork r338 3 1 (.endCut face383) (.endCut face339)) (.endCut face359))) (.fork r4 10 5 (.fork r338 3 1 (.endCut face383) (.endCut face339)) (.endCut face359))) (.fork r37 11 2 (.fork r196 7 2 (.fork r364 9 2 (.fork r338 3 1 (.fork r345 6 3 (.endCut face33) (.fork r344 8 3 (.endCut face305) (.endCut face353))) (.fork r361 9 2 (.fork r345 6 1 (.endCut face33) (.fork r194 11 7 (.fork r192 7 5 (.fork r359 9 2 (.fork r191 7 2 (.fork r357 9 2 (.fork r190 11 2 (.fork r365 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.fork r171 11 2 (.fork r359 9 2 (.fork r357 9 2 (.fork r190 7 2 (.fork r365 9 2 (.fork r193 7 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)))) (.endCut face339))) (.fork r4 10 5 (.endCut face347) (.endCut face359))) (.fork r4 10 5 (.endCut face347) (.endCut face359))) (.fork r4 10 5 (.endCut face347) (.endCut face359))))

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector22 : Fin 12 → Fin 579 := ![21,265,12,3,4,5,6,7,8,153,10,11]

def test22 : PaidTree.Plan ledger 12 :=
  (.fork r9 7 0 (.fork r185 9 2 (.proved selector20 node20) (.fork r4 10 5 (.fork r3 10 5 (.fork r339 9 1 (.fork r6 8 0 (.endCut face433) (.fork r338 3 1 (.endCut face383) (.endCut face385))) (.endCut face385)) (.endCut face359)) (.endCut face359))) (.fork r185 9 2 (.fork r199 9 7 (.fork r197 11 7 (.fork r101 3 2 (.fork r98 6 3 (.endCut face304) (.fork r147 8 3 (.endCut face305) (.fork r186 3 2 (.endCut face345) (.endCut face346)))) (.fork r98 6 2 (.endCut face304) (.fork r4 10 5 (.fork r147 8 2 (.endCut face305) (.endCut face347)) (.endCut face359)))) (.fork r37 11 2 (.fork r196 9 2 (.fork r338 3 1 (.fork r345 6 3 (.endCut face33) (.fork r344 8 3 (.endCut face305) (.endCut face353))) (.fork r355 9 1 (.fork r189 7 2 (.fork r171 11 2 (.fork r345 6 1 (.endCut face452) (.fork r353 9 5 (.fork r352 9 2 (.fork r168 11 2 (.fork r351 7 2 (.fork r350 9 5 (.fork r101 3 2 (.fork r349 3 0 (.endCut face354) (.fork r98 6 3 (.endCut face452) (.endCut face354))) (.endCut face303)) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face301))) (.endCut face339)) (.endCut face339)) (.fork r195 9 7 (.fork r189 7 2 (.fork r171 11 2 (.fork r354 5 1 (.endCut face301) (.fork r188 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face349)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.fork r194 11 9 (.fork r192 9 5 (.fork r354 5 1 (.endCut face301) (.fork r191 9 2 (.fork r188 7 2 (.fork r190 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face349)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.fork r171 11 2 (.fork r354 5 1 (.endCut face301) (.fork r188 7 2 (.fork r190 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face349)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303)))))) (.fork r4 10 5 (.endCut face347) (.endCut face359))) (.fork r4 10 5 (.endCut face347) (.endCut face359)))) (.proved selector21 node21)) (.fork r4 10 5 (.fork r339 9 1 (.fork r338 3 1 (.endCut face355) (.endCut face356)) (.endCut face32)) (.endCut face359))))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 12 → Fin 579 := ![20,265,12,3,4,5,6,296,8,101,10,102]

def test23 : PaidTree.Plan ledger 12 :=
  (.fork r160 9 0 (.fork r121 9 5 (.fork r0 6 0 (.endCut face33) (.fork r373 7 5 (.fork r338 3 1 (.fork r6 8 0 (.endCut face433) (.fork r345 6 3 (.endCut face33) (.fork r165 11 2 (.fork r4 10 5 (.fork r344 8 3 (.endCut face305) (.fork r44 2 0 (.endCut face360) (.fork r356 3 2 (.fork r368 11 0 (.fork r3 10 5 (.endCut face376) (.endCut face74)) (.endCut face381)) (.endCut face360)))) (.endCut face301)) (.fork r4 10 5 (.endCut face360) (.endCut face301))))) (.fork r165 11 2 (.fork r345 6 1 (.endCut face33) (.fork r119 9 5 (.fork r372 7 2 (.fork r6 8 0 (.endCut face305) (.fork r118 9 2 (.fork r371 7 2 (.fork r163 11 2 (.fork r116 9 2 (.fork r370 7 5 (.fork r114 9 5 (.fork r110 3 0 (.fork r4 10 5 (.fork r44 2 0 (.endCut face303) (.fork r107 3 2 (.endCut face299) (.endCut face303))) (.endCut face448)) (.fork r369 7 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r4 10 5 (.fork r109 2 0 (.endCut face303) (.endCut face300)) (.endCut face448))) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face301))) (.endCut face339))) (.endCut face301))) (.endCut face301)) (.fork r158 9 5 (.fork r146 5 0 (.endCut face301) (.fork r157 9 2 (.fork r373 7 5 (.fork r338 3 1 (.fork r345 6 3 (.endCut face33) (.fork r165 11 2 (.fork r344 8 3 (.endCut face305) (.fork r356 3 2 (.endCut face381) (.endCut face365))) (.endCut face365))) (.fork r165 11 2 (.fork r345 6 1 (.endCut face33) (.fork r145 2 0 (.endCut face303) (.fork r372 7 2 (.fork r155 9 5 (.fork r144 5 0 (.endCut face448) (.fork r371 7 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r147 8 3 (.endCut face305) (.fork r344 8 1 (.endCut face305) (.endCut face366)))) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.endCut face303)))) (.endCut face339))) (.endCut face301)) (.fork r4 10 5 (.fork r338 3 1 (.endCut face383) (.endCut face339)) (.endCut face301)))) (.endCut face301)))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
