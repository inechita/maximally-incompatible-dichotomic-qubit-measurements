import QubitMeasurements.Seven.TenQuintSheet03

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteEd : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1/2,23/100,23/50⟩ :=
  split1 (33/40) parteEdb parteEdB

theorem parteEDcdbbbbcbacc : Paid ⟨9/32,27/64,0,33/640,0,33/320,1/2,3/4,23/100,23/50⟩ :=
  leaf 180 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbacCec : Paid ⟨9/32,27/64,0,33/640,33/320,99/640,1/2,3/4,23/100,69/200⟩ :=
  leaf 121 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbacCeCc : Paid ⟨9/32,27/64,0,33/640,99/640,231/1280,1/2,3/4,23/100,69/200⟩ :=
  leaf 103 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbacCeCC : Paid ⟨9/32,27/64,0,33/640,231/1280,33/160,1/2,3/4,23/100,69/200⟩ :=
  leaf 66 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbacCeC : Paid ⟨9/32,27/64,0,33/640,99/640,33/160,1/2,3/4,23/100,69/200⟩ :=
  split2 (231/1280) parteEDcdbbbbcbacCeCc parteEDcdbbbbcbacCeCC

theorem parteEDcdbbbbcbacCe : Paid ⟨9/32,27/64,0,33/640,33/320,33/160,1/2,3/4,23/100,69/200⟩ :=
  split2 (99/640) parteEDcdbbbbcbacCec parteEDcdbbbbcbacCeC

theorem parteEDcdbbbbcbacCE : Paid ⟨9/32,27/64,0,33/640,33/320,33/160,1/2,3/4,69/200,23/50⟩ :=
  leaf 126 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbacC : Paid ⟨9/32,27/64,0,33/640,33/320,33/160,1/2,3/4,23/100,23/50⟩ :=
  split4 (69/200) parteEDcdbbbbcbacCe parteEDcdbbbbcbacCE

theorem parteEDcdbbbbcbac : Paid ⟨9/32,27/64,0,33/640,0,33/160,1/2,3/4,23/100,23/50⟩ :=
  split2 (33/320) parteEDcdbbbbcbacc parteEDcdbbbbcbacC

theorem parteEDcdbbbbcbaCe : Paid ⟨9/32,27/64,0,33/640,33/160,33/80,1/2,3/4,23/100,69/200⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbaCE : Paid ⟨9/32,27/64,0,33/640,33/160,33/80,1/2,3/4,69/200,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbbbbcbaC : Paid ⟨9/32,27/64,0,33/640,33/160,33/80,1/2,3/4,23/100,23/50⟩ :=
  split4 (69/200) parteEDcdbbbbcbaCe parteEDcdbbbbcbaCE

theorem parteEDcdbbbbcba : Paid ⟨9/32,27/64,0,33/640,0,33/80,1/2,3/4,23/100,23/50⟩ :=
  split2 (33/160) parteEDcdbbbbcbac parteEDcdbbbbcbaC

theorem parteEDcdbbbbcbA : Paid ⟨27/64,9/16,0,33/640,0,33/80,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEDcdbbbbcb : Paid ⟨9/32,9/16,0,33/640,0,33/80,1/2,3/4,23/100,23/50⟩ :=
  split0 (27/64) parteEDcdbbbbcba parteEDcdbbbbcbA

theorem parteEDcdbbbbcB : Paid ⟨9/32,9/16,33/640,33/320,0,33/80,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
