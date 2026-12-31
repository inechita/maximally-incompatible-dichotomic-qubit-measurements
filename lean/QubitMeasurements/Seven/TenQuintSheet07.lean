import QubitMeasurements.Seven.TenQuintSheet06

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteEDcDbaeDb : Paid ⟨9/32,27/64,0,33/80,0,33/40,7/8,1,23/100,69/200⟩ :=
  split1 (33/160) parteEDcDbaeDbb parteEDcDbaeDbB

theorem parteEDcDbaeDB : Paid ⟨9/32,27/64,33/80,33/40,0,33/40,7/8,1,23/100,69/200⟩ :=
  leaf 0 787 0 (by decide +kernel)

theorem parteEDcDbaeD : Paid ⟨9/32,27/64,0,33/40,0,33/40,7/8,1,23/100,69/200⟩ :=
  split1 (33/80) parteEDcDbaeDb parteEDcDbaeDB

theorem parteEDcDbae : Paid ⟨9/32,27/64,0,33/40,0,33/40,3/4,1,23/100,69/200⟩ :=
  split3 (7/8) parteEDcDbaed parteEDcDbaeD

theorem parteEDcDbaEbbbcbbcc : Paid ⟨9/32,27/64,0,33/1280,0,33/320,3/4,1,69/200,23/50⟩ :=
  leaf 128 0 0 (by decide +kernel)

theorem parteEDcDbaEbbbcbbcC : Paid ⟨9/32,27/64,0,33/1280,33/320,33/160,3/4,1,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaEbbbcbbc : Paid ⟨9/32,27/64,0,33/1280,0,33/160,3/4,1,69/200,23/50⟩ :=
  split2 (33/320) parteEDcDbaEbbbcbbcc parteEDcDbaEbbbcbbcC

theorem parteEDcDbaEbbbcbbC : Paid ⟨9/32,27/64,0,33/1280,33/160,33/80,3/4,1,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaEbbbcbb : Paid ⟨9/32,27/64,0,33/1280,0,33/80,3/4,1,69/200,23/50⟩ :=
  split2 (33/160) parteEDcDbaEbbbcbbc parteEDcDbaEbbbcbbC

theorem parteEDcDbaEbbbcbB : Paid ⟨9/32,27/64,33/1280,33/640,0,33/80,3/4,1,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaEbbbcb : Paid ⟨9/32,27/64,0,33/640,0,33/80,3/4,1,69/200,23/50⟩ :=
  split1 (33/1280) parteEDcDbaEbbbcbb parteEDcDbaEbbbcbB

theorem parteEDcDbaEbbbcB : Paid ⟨9/32,27/64,33/640,33/320,0,33/80,3/4,1,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaEbbbc : Paid ⟨9/32,27/64,0,33/320,0,33/80,3/4,1,69/200,23/50⟩ :=
  split1 (33/640) parteEDcDbaEbbbcb parteEDcDbaEbbbcB

theorem parteEDcDbaEbbbC : Paid ⟨9/32,27/64,0,33/320,33/80,33/40,3/4,1,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaEbbb : Paid ⟨9/32,27/64,0,33/320,0,33/40,3/4,1,69/200,23/50⟩ :=
  split2 (33/80) parteEDcDbaEbbbc parteEDcDbaEbbbC

theorem parteEDcDbaEbbB : Paid ⟨9/32,27/64,33/320,33/160,0,33/40,3/4,1,69/200,23/50⟩ :=
  leaf 0 74 0 (by decide +kernel)

theorem parteEDcDbaEbb : Paid ⟨9/32,27/64,0,33/160,0,33/40,3/4,1,69/200,23/50⟩ :=
  split1 (33/320) parteEDcDbaEbbb parteEDcDbaEbbB

theorem parteEDcDbaEbB : Paid ⟨9/32,27/64,33/160,33/80,0,33/40,3/4,1,69/200,23/50⟩ :=
  leaf 0 159 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
