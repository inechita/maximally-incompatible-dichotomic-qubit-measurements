import QubitMeasurements.Seven.TenJoint1529AltRightOps01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector31 : Fin 15 → Fin 454 := ![294,358,299,292,286,287,288,289,325,291,313,11,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.fork r348 3 11 (.fork r399 8 1 (.fork r390 2 9 (.endCut face1034) (.fork r389 14 2 (.endCut face1035) (.endCut face290))) (.fork r398 13 2 (.fork r397 11 2 (.fork r337 4 2 (.fork r338 4 8 (.endCut face20) (.endCut face1038)) (.fork r342 8 2 (.fork r391 9 1 (.endCut face1039) (.endCut face1040)) (.fork r394 8 3 (.endCut face1044) (.fork r393 11 8 (.fork r392 4 13 (.endCut face1033) (.endCut face1043)) (.endCut face1044))))) (.fork r324 7 11 (.endCut face1045) (.fork r396 8 2 (.endCut face1044) (.fork r395 3 8 (.fork r392 4 13 (.endCut face1033) (.endCut face1043)) (.endCut face1044))))) (.fork r324 7 11 (.endCut face1046) (.fork r395 3 8 (.fork r392 4 2 (.endCut face1033) (.endCut face1043)) (.endCut face1047))))) (.fork r410 2 13 (.fork r399 8 1 (.endCut face1070) (.fork r349 3 13 (.fork r395 11 8 (.fork r400 2 13 (.endCut face1043) (.fork r392 4 2 (.endCut face1033) (.endCut face1043))) (.endCut face1047)) (.fork r392 4 2 (.endCut face1033) (.fork r404 5 1 (.fork r394 8 11 (.fork r401 3 1 (.endCut face1068) (.endCut face1068)) (.fork r308 7 12 (.endCut face207) (.fork r402 3 5 (.endCut face1043) (.fork r309 3 14 (.endCut face1043) (.fork r346 3 4 (.endCut face1056) (.endCut face1057)))))) (.fork r394 8 11 (.fork r403 4 8 (.endCut face1033) (.endCut face1070)) (.fork r340 4 3 (.fork r339 4 8 (.endCut face157) (.endCut face1061)) (.fork r339 3 8 (.endCut face1043) (.endCut face1063)))))))) (.fork r399 8 1 (.fork r406 8 9 (.fork r405 2 14 (.endCut face1070) (.fork r308 7 12 (.endCut face843) (.endCut face1065))) (.fork r389 14 2 (.endCut face1066) (.endCut face1070))) (.fork r337 4 2 (.fork r338 4 8 (.endCut face20) (.endCut face1038)) (.fork r342 8 2 (.fork r341 5 8 (.fork r407 0 2 (.endCut face1067) (.endCut face1068)) (.fork r407 0 2 (.endCut face1069) (.endCut face1070))) (.fork r392 4 13 (.endCut face1033) (.fork r404 5 1 (.fork r394 8 11 (.endCut face1068) (.fork r308 7 12 (.endCut face207) (.fork r402 3 5 (.endCut face1043) (.fork r309 3 14 (.endCut face1043) (.fork r346 3 4 (.endCut face1056) (.endCut face1057)))))) (.fork r394 8 11 (.fork r344 2 5 (.fork r403 4 8 (.endCut face1033) (.endCut face1070)) (.endCut face1068)) (.fork r346 3 4 (.fork r339 3 8 (.endCut face1043) (.fork r408 3 0 (.endCut face1043) (.endCut face1073))) (.fork r339 4 8 (.endCut face157) (.fork r409 6 4 (.endCut face1074) (.endCut face1075))))))))))))

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 454 := ![325,356,319,292,286,287,288,289,290,291,313,11,12,13,14]

def test32 : PaidTree.Plan ledger 15 :=
  (.fork r348 3 11 (.fork r382 4 1 (.fork r355 12 7 (.endCut face1002) (.endCut face1003)) (.fork r416 1 9 (.fork r324 7 11 (.endCut face1078) (.fork r394 0 3 (.fork r411 13 2 (.fork r403 4 0 (.endCut face20) (.endCut face1104)) (.endCut face1081)) (.fork r414 2 13 (.fork r321 7 10 (.endCut face1144) (.endCut face1134)) (.fork r393 2 0 (.fork r321 7 10 (.endCut face1144) (.endCut face1083)) (.fork r413 0 5 (.fork r403 4 3 (.endCut face20) (.endCut face1104)) (.fork r412 2 9 (.endCut face1136) (.endCut face1087))))))) (.fork r399 0 1 (.fork r321 7 10 (.endCut face1175) (.endCut face1089)) (.fork r394 0 3 (.fork r324 7 11 (.endCut face1078) (.fork r403 4 0 (.endCut face1138) (.endCut face1091))) (.fork r393 2 0 (.fork r324 7 11 (.endCut face1144) (.fork r413 2 5 (.endCut face1092) (.endCut face1093))) (.fork r324 7 11 (.endCut face1078) (.fork r321 7 10 (.endCut face1078) (.fork r403 4 3 (.endCut face1138) (.fork r415 5 0 (.endCut face1094) (.endCut face1091)))))))))) (.fork r382 4 1 (.fork r355 12 7 (.endCut face1117) (.endCut face1096)) (.fork r399 0 1 (.fork r355 12 7 (.fork r412 2 9 (.endCut face1097) (.endCut face1098)) (.fork r412 2 9 (.endCut face1099) (.endCut face1100))) (.fork r349 3 13 (.fork r330 7 11 (.fork r329 4 7 (.endCut face1138) (.endCut face1078)) (.fork r418 4 2 (.endCut face1101) (.fork r417 0 2 (.endCut face1102) (.endCut face1092)))) (.fork r396 0 2 (.fork r413 0 5 (.endCut face1104) (.fork r419 4 0 (.endCut face20) (.endCut face1127))) (.fork r415 5 2 (.fork r421 3 5 (.fork r330 7 11 (.endCut face866) (.endCut face1108)) (.fork r419 4 2 (.endCut face20) (.fork r394 0 11 (.endCut face1110) (.fork r308 7 12 (.endCut face207) (.fork r420 4 5 (.endCut face20) (.fork r309 3 14 (.endCut face1108) (.endCut face1114))))))) (.fork r404 5 1 (.fork r421 3 2 (.fork r330 7 11 (.endCut face866) (.endCut face1108)) (.fork r394 0 11 (.endCut face1110) (.fork r308 7 12 (.endCut face207) (.fork r402 3 5 (.endCut face1108) (.fork r420 4 2 (.endCut face20) (.endCut face1115)))))) (.fork r394 0 11 (.endCut face1116) (.fork r340 4 3 (.fork r339 4 0 (.endCut face20) (.endCut face1116)) (.fork r339 3 0 (.endCut face1092) (.endCut face1116)))))))))))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 15 → Fin 454 := ![325,358,299,292,286,287,288,289,290,291,313,319,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.fork r398 13 2 (.fork r399 0 1 (.fork r308 7 12 (.endCut face1120) (.fork r405 2 14 (.endCut face1104) (.fork r422 4 0 (.endCut face1143) (.endCut face1122)))) (.fork r337 4 2 (.fork r338 4 0 (.endCut face20) (.endCut face1124)) (.fork r342 0 2 (.fork r341 5 0 (.endCut face1125) (.fork r308 7 12 (.endCut face1120) (.endCut face1126))) (.fork r396 0 11 (.fork r413 0 5 (.fork r341 5 2 (.endCut face1127) (.endCut face1104)) (.fork r419 4 0 (.endCut face20) (.endCut face1127))) (.fork r392 4 13 (.endCut face1128) (.fork r415 5 11 (.fork r421 3 5 (.endCut face1108) (.fork r308 7 12 (.endCut face207) (.fork r419 4 11 (.endCut face1128) (.fork r420 4 5 (.endCut face1128) (.fork r309 3 14 (.endCut face1108) (.endCut face1114)))))) (.fork r404 5 1 (.fork r421 3 11 (.endCut face1108) (.fork r308 7 12 (.endCut face207) (.fork r402 3 5 (.endCut face1108) (.fork r420 4 11 (.endCut face1128) (.fork r309 3 14 (.endCut face1108) (.endCut face1129)))))) (.fork r423 0 13 (.endCut face1130) (.fork r340 4 3 (.fork r339 4 0 (.endCut face20) (.endCut face1130)) (.fork r339 3 0 (.endCut face1132) (.endCut face1130))))))))))) (.fork r399 0 1 (.fork r412 11 9 (.fork r316 13 3 (.endCut face1104) (.endCut face1133)) (.fork r316 13 3 (.endCut face1104) (.endCut face1091))) (.fork r349 3 13 (.fork r414 11 13 (.fork r392 4 2 (.endCut face1138) (.fork r321 7 10 (.endCut face1144) (.endCut face1134))) (.fork r393 11 0 (.fork r392 4 2 (.endCut face1128) (.fork r321 7 10 (.endCut face866) (.fork r415 5 11 (.endCut face1135) (.endCut face1134)))) (.fork r413 0 5 (.endCut face1104) (.fork r412 11 9 (.endCut face1136) (.endCut face1087))))) (.fork r396 0 11 (.fork r419 4 0 (.endCut face20) (.fork r404 5 1 (.endCut face1127) (.endCut face1137))) (.fork r392 4 2 (.endCut face1128) (.fork r415 5 11 (.fork r421 3 5 (.endCut face1108) (.fork r308 7 12 (.endCut face207) (.fork r419 4 11 (.endCut face1128) (.fork r420 4 5 (.endCut face1128) (.fork r309 3 14 (.endCut face1108) (.endCut face1114)))))) (.fork r404 5 1 (.fork r421 3 11 (.endCut face1108) (.fork r308 7 12 (.endCut face207) (.fork r402 3 5 (.endCut face1108) (.fork r420 4 11 (.endCut face1128) (.fork r309 3 14 (.endCut face1108) (.endCut face1129)))))) (.fork r423 0 2 (.endCut face1104) (.fork r340 4 3 (.fork r339 4 0 (.endCut face20) (.endCut face1130)) (.fork r339 3 0 (.endCut face1092) (.endCut face1130)))))))))))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 454 := ![294,283,284,338,286,287,288,289,290,347,313,11,12,13,14]

def test34 : PaidTree.Plan ledger 15 :=
  (.fork r321 7 10 (.fork r319 4 7 (.endCut face966) (.fork r325 13 2 (.endCut face967) (.endCut face968))) (.fork r355 12 7 (.fork r431 5 3 (.fork r377 14 2 (.fork r366 4 9 (.endCut face495) (.fork r445 2 9 (.fork r428 8 5 (.endCut face290) (.endCut face1198)) (.fork r428 8 5 (.endCut face290) (.fork r319 4 10 (.endCut face1200) (.fork r444 9 1 (.endCut face357) (.endCut face368)))))) (.fork r328 7 14 (.endCut face1144) (.fork r428 8 5 (.endCut face290) (.fork r324 7 11 (.endCut face1144) (.endCut face1204))))) (.fork r319 4 10 (.endCut face969) (.fork r336 2 14 (.fork r428 8 3 (.endCut face290) (.endCut face998)) (.fork r376 8 0 (.fork r366 4 9 (.endCut face1033) (.fork r373 6 4 (.fork r364 6 5 (.endCut face974) (.fork r446 5 7 (.endCut face976) (.endCut face975))) (.fork r362 4 2 (.endCut face971) (.fork r361 2 1 (.endCut face1229) (.endCut face973))))) (.fork r366 4 9 (.endCut face969) (.fork r374 8 0 (.fork r365 4 6 (.fork r371 4 1 (.endCut face1212) (.fork r370 1 2 (.endCut face1213) (.endCut face1229))) (.fork r369 6 7 (.fork r368 6 9 (.endCut face840) (.endCut face989)) (.fork r367 7 5 (.endCut face997) (.fork r368 7 9 (.endCut face997) (.endCut face984))))) (.fork r372 0 8 (.fork r447 0 3 (.fork r428 8 3 (.endCut face1219) (.endCut face1220)) (.fork r373 6 4 (.fork r369 6 7 (.endCut face1221) (.fork r367 7 5 (.endCut face997) (.endCut face991))) (.fork r371 4 1 (.endCut face992) (.fork r370 1 2 (.endCut face993) (.endCut face998))))) (.fork r373 6 4 (.fork r371 6 1 (.fork r370 6 2 (.endCut face985) (.endCut face1229)) (.fork r370 1 2 (.endCut face993) (.endCut face1229))) (.fork r371 4 1 (.endCut face992) (.fork r370 1 2 (.endCut face993) (.endCut face1229))))))))))) (.fork r319 4 10 (.endCut face966) (.fork r379 12 2 (.fork r448 5 7 (.fork r336 2 14 (.endCut face1001) (.endCut face1231)) (.endCut face999)) (.endCut face1001)))))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 15 → Fin 454 := ![294,283,284,322,286,287,288,289,290,295,313,11,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.fork r407 0 3 (.fork r336 2 14 (.fork r431 5 0 (.fork r426 0 3 (.fork r357 11 7 (.fork r434 13 3 (.fork r308 7 12 (.endCut face1175) (.fork r428 8 5 (.endCut face1241) (.endCut face1171))) (.fork r437 13 0 (.fork r308 7 12 (.endCut face1175) (.endCut face1173)) (.endCut face1164))) (.endCut face1175)) (.fork r324 7 11 (.endCut face1178) (.fork r308 7 12 (.endCut face1178) (.fork r438 13 0 (.fork r432 1 0 (.endCut face1155) (.endCut face1173)) (.fork r437 13 3 (.endCut face1173) (.endCut face1156)))))) (.fork r357 11 7 (.fork r434 13 3 (.fork r355 12 7 (.fork r321 7 10 (.endCut face1175) (.fork r428 8 0 (.endCut face1241) (.endCut face1126))) (.endCut face1175)) (.endCut face1164)) (.endCut face1175))) (.fork r431 5 0 (.fork r308 7 12 (.fork r434 13 3 (.endCut face1184) (.endCut face1178)) (.fork r441 9 13 (.fork r440 10 7 (.fork r434 13 3 (.fork r435 11 3 (.fork r428 8 5 (.endCut face1241) (.endCut face1180)) (.fork r428 8 5 (.endCut face290) (.fork r432 1 0 (.endCut face1181) (.endCut face1182)))) (.fork r428 8 5 (.endCut face290) (.fork r439 0 1 (.endCut face1182) (.endCut face1181)))) (.endCut face1183)) (.fork r324 7 11 (.endCut face1184) (.fork r321 7 10 (.endCut face1184) (.fork r356 1 9 (.endCut face908) (.fork r428 8 5 (.endCut face1241) (.endCut face1180))))))) (.fork r443 13 9 (.fork r321 7 10 (.endCut face1186) (.fork r355 12 7 (.fork r357 11 7 (.fork r428 8 0 (.endCut face1241) (.endCut face1188)) (.endCut face1186)) (.endCut face1186))) (.fork r440 10 7 (.fork r442 12 3 (.fork r434 13 3 (.fork r435 11 3 (.fork r428 8 0 (.endCut face1241) (.endCut face1188)) (.endCut face1191)) (.endCut face1191)) (.fork r355 12 7 (.endCut face1191) (.endCut face1193))) (.endCut face1193))))) (.fork r356 1 9 (.fork r321 7 10 (.fork r319 4 7 (.endCut face966) (.endCut face944)) (.fork r319 4 10 (.endCut face55) (.fork r359 1 13 (.endCut face1195) (.fork r324 7 11 (.endCut face868) (.endCut face864))))) (.proved selector34 node34)))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 15 → Fin 454 := ![294,283,284,299,286,287,288,289,290,291,313,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.fork r307 2 9 (.fork r337 4 3 (.fork r427 4 13 (.endCut face1138) (.fork r335 4 0 (.fork r355 12 7 (.endCut face1139) (.endCut face1140)) (.fork r324 7 11 (.endCut face1141) (.fork r308 7 12 (.endCut face1141) (.fork r334 4 14 (.endCut face1139) (.fork r426 0 4 (.endCut face1142) (.endCut face1143))))))) (.fork r335 3 0 (.fork r324 7 11 (.endCut face1144) (.fork r431 5 3 (.fork r308 7 12 (.endCut face1144) (.fork r430 3 9 (.fork r428 8 5 (.endCut face1070) (.endCut face1011)) (.fork r429 3 13 (.fork r428 8 5 (.endCut face290) (.endCut face1011)) (.fork r356 1 2 (.endCut face1150) (.fork r428 8 5 (.endCut face290) (.endCut face1151)))))) (.fork r355 12 7 (.fork r428 8 3 (.endCut face1070) (.endCut face1011)) (.endCut face1144)))) (.fork r436 3 9 (.fork r357 11 7 (.fork r433 0 5 (.endCut face1153) (.fork r308 7 12 (.endCut face1144) (.fork r314 13 9 (.fork r430 0 9 (.endCut face1153) (.fork r432 1 0 (.endCut face1155) (.endCut face1156))) (.fork r429 0 13 (.endCut face1156) (.fork r432 1 0 (.endCut face1155) (.endCut face1156)))))) (.endCut face1144)) (.fork r431 5 0 (.fork r324 7 11 (.fork r434 13 3 (.endCut face1158) (.endCut face1144)) (.fork r434 13 3 (.fork r343 14 3 (.fork r308 7 12 (.endCut face1184) (.fork r432 1 0 (.endCut face1159) (.fork r428 8 5 (.endCut face1241) (.endCut face1161)))) (.fork r308 7 12 (.endCut face1144) (.fork r432 1 0 (.endCut face1155) (.endCut face1156)))) (.fork r355 12 7 (.fork r429 0 13 (.endCut face1156) (.fork r432 1 0 (.endCut face1155) (.endCut face1156))) (.endCut face1144)))) (.fork r435 11 3 (.fork r434 13 3 (.fork r308 7 12 (.endCut face1175) (.fork r428 8 0 (.endCut face1241) (.endCut face1126))) (.endCut face1164)) (.fork r357 11 7 (.endCut face1164) (.endCut face1175))))))) (.fork r337 4 3 (.fork r335 4 0 (.fork r355 12 7 (.endCut face1169) (.endCut face375)) (.fork r343 14 4 (.fork r434 13 4 (.fork r308 7 12 (.endCut face1141) (.fork r435 11 4 (.fork r426 0 4 (.endCut face1167) (.endCut face1143)) (.endCut face1168))) (.fork r355 12 7 (.endCut face1169) (.endCut face1170))) (.fork r355 12 7 (.endCut face1169) (.endCut face375)))) (.proved selector35 node35)))

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 454 := ![282,283,284,292,286,287,288,289,290,291,10,11,12,13,14]

def test37 : PaidTree.Plan ledger 15 :=
  (.fork r354 8 0 (.fork r307 2 9 (.fork r312 11 3 (.endCut face192) (.endCut face1034)) (.fork r309 3 14 (.endCut face290) (.fork r349 3 13 (.endCut face290) (.fork r312 11 3 (.fork r356 1 9 (.fork r355 12 7 (.endCut face850) (.endCut face843)) (.fork r355 12 7 (.endCut face952) (.endCut face42))) (.endCut face290))))) (.fork r450 3 10 (.fork r307 2 9 (.fork r357 11 7 (.endCut face954) (.endCut face955)) (.proved selector30 node30)) (.fork r449 2 3 (.fork r425 2 1 (.fork r348 3 11 (.fork r382 4 2 (.fork r355 12 7 (.endCut face1002) (.endCut face1003)) (.fork r381 0 2 (.fork r357 11 7 (.fork r308 7 12 (.endCut face1006) (.endCut face1005)) (.endCut face1006)) (.fork r330 7 3 (.fork r329 4 7 (.endCut face1138) (.endCut face1008)) (.fork r357 11 7 (.fork r308 7 12 (.endCut face1009) (.fork r380 5 2 (.endCut face1010) (.endCut face1011))) (.fork r329 4 3 (.endCut face1138) (.endCut face1144)))))) (.fork r382 4 2 (.fork r355 12 7 (.fork r383 13 4 (.endCut face1013) (.endCut face1014)) (.fork r383 13 4 (.endCut face1015) (.endCut face1016))) (.fork r381 0 2 (.fork r316 13 3 (.fork r355 12 7 (.fork r384 4 0 (.endCut face1026) (.endCut face1126)) (.endCut face1019)) (.fork r355 12 7 (.endCut face1005) (.endCut face1006))) (.fork r376 8 0 (.fork r340 4 3 (.fork r339 4 8 (.endCut face673) (.endCut face1059)) (.fork r339 3 8 (.fork r385 11 7 (.endCut face1022) (.endCut face1023)) (.endCut face1059))) (.fork r340 4 3 (.fork r339 4 0 (.endCut face673) (.fork r386 13 4 (.fork r308 7 12 (.endCut face1019) (.endCut face1026)) (.endCut face1027))) (.fork r339 3 0 (.fork r385 11 7 (.fork r308 7 12 (.endCut face1009) (.fork r380 5 2 (.endCut face1010) (.endCut face1011))) (.endCut face1028)) (.fork r308 7 12 (.endCut face1029) (.fork r388 3 13 (.endCut face1005) (.fork r387 3 0 (.endCut face1005) (.fork r384 4 2 (.endCut face1026) (.endCut face1126))))))))))) (.fork r376 8 0 (.fork r382 4 1 (.endCut face1033) (.proved selector31 node31)) (.fork r424 2 11 (.proved selector32 node32) (.fork r382 4 1 (.fork r355 12 7 (.endCut face1117) (.fork r316 13 3 (.endCut face1015) (.endCut face1119))) (.proved selector33 node33))))) (.proved selector36 node36))))

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 15 → Fin 454 := ![282,283,284,285,286,287,288,289,290,291,10,11,12,13,14]

def test38 : PaidTree.Plan ledger 15 :=
  (.fork r451 1 3 (.fork r354 8 0 (.fork r316 13 1 (.fork r313 11 3 (.fork r309 1 14 (.fork r305 10 3 (.endCut face841) (.endCut face847)) (.fork r308 7 12 (.endCut face843) (.fork r307 2 9 (.endCut face1255) (.fork r306 1 2 (.endCut face845) (.endCut face39))))) (.fork r312 11 1 (.fork r309 1 14 (.endCut face847) (.fork r308 7 12 (.endCut face843) (.fork r307 2 9 (.endCut face39) (.endCut face850)))) (.fork r311 1 9 (.fork r310 11 9 (.endCut face847) (.endCut face853)) (.endCut face853)))) (.fork r315 13 3 (.fork r313 11 3 (.fork r305 10 3 (.endCut face841) (.endCut face847)) (.fork r310 11 9 (.endCut face847) (.endCut face853))) (.fork r310 11 9 (.fork r314 13 9 (.endCut face847) (.endCut face853)) (.endCut face853)))) (.proved selector29 node29)) (.proved selector37 node37))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 15 → Fin 454 := ![393,394,395,396,397,398,399,400,401,402,10,11,12,13,14]

def test39 : PaidTree.Plan ledger 15 :=
  (.fork r457 3 11 (.fork r453 2 9 (.fork r452 11 9 (.endCut face1233) (.endCut face290)) (.endCut face290)) (.fork r456 3 13 (.fork r453 2 9 (.endCut face1233) (.endCut face290)) (.fork r455 1 3 (.fork r454 3 10 (.endCut face1238) (.endCut face1239)) (.fork r453 2 9 (.endCut face1240) (.endCut face1241)))))

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 15 → Fin 454 := ![23,409,26,410,27,28,29,30,31,32,10,411,12,13,14]

def test40 : PaidTree.Plan ledger 15 :=
  (.fork r459 13 2 (.fork r458 10 2 (.endCut face1242) (.endCut face1243)) (.endCut face1243))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 15 → Fin 454 := ![413,414,415,416,417,418,419,420,421,422,10,411,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.fork r461 3 1 (.endCut face265) (.fork r460 3 13 (.endCut face265) (.endCut face1246)))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 454 := ![0,425,426,2,3,5,6,7,8,9,10,411,12,13,14]

def test42 : PaidTree.Plan ledger 15 :=
  (.fork r487 1 3 (.fork r469 1 13 (.fork r7 13 3 (.fork r4 10 3 (.fork r0 8 0 (.endCut face1255) (.endCut face1252)) (.fork r0 8 0 (.endCut face192) (.endCut face1250))) (.fork r0 8 0 (.endCut face192) (.endCut face1250))) (.fork r468 1 10 (.fork r4 10 3 (.fork r0 8 0 (.endCut face1255) (.endCut face1252)) (.fork r0 8 0 (.endCut face192) (.endCut face1250))) (.fork r0 8 0 (.endCut face1255) (.fork r467 7 11 (.endCut face1256) (.fork r466 7 12 (.endCut face1256) (.fork r465 1 14 (.endCut face1252) (.fork r464 1 4 (.fork r462 1 0 (.endCut face1252) (.endCut face1260)) (.fork r462 4 0 (.endCut face251) (.fork r463 8 4 (.endCut face1262) (.endCut face251)))))))))) (.fork r0 8 0 (.endCut face192) (.fork r468 3 10 (.endCut face222) (.fork r469 3 13 (.endCut face222) (.fork r486 1 9 (.fork r467 7 11 (.endCut face1256) (.fork r473 4 3 (.fork r462 4 0 (.endCut face265) (.fork r472 4 14 (.endCut face265) (.fork r471 4 12 (.endCut face1269) (.fork r470 4 10 (.endCut face251) (.endCut face1271))))) (.fork r462 3 0 (.endCut face222) (.endCut face1273)))) (.fork r466 7 12 (.endCut face1274) (.fork r465 3 14 (.endCut face222) (.fork r485 3 1 (.endCut face1276) (.fork r484 8 0 (.fork r467 7 11 (.endCut face1274) (.fork r474 8 6 (.endCut face1278) (.fork r473 4 3 (.endCut face802) (.endCut face801)))) (.fork r467 7 11 (.endCut face1274) (.fork r483 6 0 (.fork r475 4 1 (.endCut face255) (.endCut face1283)) (.fork r482 1 9 (.fork r478 4 1 (.endCut face289) (.fork r477 7 10 (.endCut face1274) (.fork r476 3 9 (.endCut face222) (.endCut face264)))) (.fork r475 4 1 (.fork r479 8 4 (.endCut face288) (.endCut face289)) (.fork r481 1 0 (.fork r477 7 10 (.endCut face1274) (.fork r478 4 9 (.endCut face289) (.endCut face264))) (.fork r480 1 9 (.fork r478 4 9 (.endCut face289) (.fork r477 7 10 (.endCut face1274) (.endCut face1295))) (.fork r477 7 10 (.endCut face1274) (.fork r479 8 1 (.endCut face259) (.endCut face1295))))))))))))))))))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 15 → Fin 454 := ![413,414,415,416,451,417,419,420,421,422,10,411,12,13,14]

def test43 : PaidTree.Plan ledger 15 :=
  (.fork r461 3 1 (.endCut face1298) (.fork r460 3 13 (.endCut face1298) (.endCut face1300)))

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 15 → Fin 454 := ![40,41,452,43,44,453,45,47,48,49,10,411,12,13,14]

def test44 : PaidTree.Plan ledger 15 :=
  (.fork r300 1 3 (.fork r86 8 0 (.fork r28 13 3 (.endCut face1255) (.endCut face192)) (.fork r85 10 1 (.fork r489 13 1 (.fork r488 4 1 (.fork r104 4 0 (.endCut face1246) (.endCut face1304)) (.fork r104 1 0 (.endCut face1305) (.endCut face1306))) (.fork r28 13 3 (.endCut face1305) (.endCut face954))) (.fork r28 13 3 (.fork r16 10 3 (.endCut face1305) (.endCut face1309)) (.endCut face954)))) (.fork r86 8 0 (.endCut face192) (.fork r95 3 10 (.endCut face954) (.fork r75 8 0 (.fork r488 4 3 (.fork r91 4 8 (.endCut face265) (.endCut face1059)) (.fork r91 3 8 (.endCut face954) (.endCut face1059))) (.fork r110 3 1 (.fork r17 7 12 (.endCut face1315) (.fork r96 4 3 (.endCut face1316) (.endCut face1317))) (.fork r26 3 13 (.fork r17 7 12 (.endCut face1315) (.fork r96 4 1 (.endCut face1316) (.endCut face1317))) (.fork r488 4 3 (.fork r91 4 0 (.endCut face265) (.endCut face1319)) (.fork r91 3 0 (.fork r17 7 12 (.endCut face1315) (.fork r96 4 1 (.endCut face1316) (.endCut face1317))) (.endCut face1320)))))))))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 15 → Fin 454 := ![413,414,415,416,451,417,418,419,420,422,10,411,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.fork r460 3 13 (.endCut face192) (.fork r461 3 1 (.endCut face192) (.endCut face1255)))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
