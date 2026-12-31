import QubitMeasurements.Seven.TenQuintSheet04

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteEDcdbbbbc : Paid ⟨9/32,9/16,0,33/320,0,33/80,1/2,3/4,23/100,23/50⟩ :=
  split1 (33/640) parteEDcdbbbbcb parteEDcdbbbbcB

theorem parteEDcdbbbbC : Paid ⟨9/32,9/16,0,33/320,33/80,33/40,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbbbb : Paid ⟨9/32,9/16,0,33/320,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  split2 (33/80) parteEDcdbbbbc parteEDcdbbbbC

theorem parteEDcdbbbB : Paid ⟨9/32,9/16,33/320,33/160,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbbb : Paid ⟨9/32,9/16,0,33/160,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  split1 (33/320) parteEDcdbbbb parteEDcdbbbB

theorem parteEDcdbbB : Paid ⟨9/32,9/16,33/160,33/80,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbb : Paid ⟨9/32,9/16,0,33/80,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  split1 (33/160) parteEDcdbbb parteEDcdbbB

theorem parteEDcdbB : Paid ⟨9/32,9/16,33/80,33/40,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 85 0 (by decide +kernel)

theorem parteEDcdb : Paid ⟨9/32,9/16,0,33/40,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  split1 (33/80) parteEDcdbb parteEDcdbB

theorem parteEDcdB : Paid ⟨9/32,9/16,33/40,33/20,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 141 0 (by decide +kernel)

theorem parteEDcd : Paid ⟨9/32,9/16,0,33/20,0,33/40,1/2,3/4,23/100,23/50⟩ :=
  split1 (33/40) parteEDcdb parteEDcdB

theorem parteEDcDbaedbbbcbbcc : Paid ⟨9/32,27/64,0,33/1280,0,33/320,3/4,7/8,23/100,69/200⟩ :=
  leaf 134 0 0 (by decide +kernel)

theorem parteEDcDbaedbbbcbbcC : Paid ⟨9/32,27/64,0,33/1280,33/320,33/160,3/4,7/8,23/100,69/200⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaedbbbcbbc : Paid ⟨9/32,27/64,0,33/1280,0,33/160,3/4,7/8,23/100,69/200⟩ :=
  split2 (33/320) parteEDcDbaedbbbcbbcc parteEDcDbaedbbbcbbcC

theorem parteEDcDbaedbbbcbbC : Paid ⟨9/32,27/64,0,33/1280,33/160,33/80,3/4,7/8,23/100,69/200⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcDbaedbbbcbb : Paid ⟨9/32,27/64,0,33/1280,0,33/80,3/4,7/8,23/100,69/200⟩ :=
  split2 (33/160) parteEDcDbaedbbbcbbc parteEDcDbaedbbbcbbC

theorem parteEDcDbaedbbbcbB : Paid ⟨9/32,27/64,33/1280,33/640,0,33/80,3/4,7/8,23/100,69/200⟩ :=
  leaf 0 0 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
