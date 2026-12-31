import QubitMeasurements.Seven.TenQuintSheet01

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteeDbEDab : Paid ⟨9/32,27/64,0,33/80,0,33/20,3/4,1,23/200,23/100⟩ :=
  split3 (7/8) parteeDbEDabd parteeDbEDabD

theorem parteeDbEDaB : Paid ⟨9/32,27/64,33/80,33/40,0,33/20,3/4,1,23/200,23/100⟩ :=
  leaf 0 201 0 (by decide +kernel)

theorem parteeDbEDa : Paid ⟨9/32,27/64,0,33/40,0,33/20,3/4,1,23/200,23/100⟩ :=
  split1 (33/80) parteeDbEDab parteeDbEDaB

theorem parteeDbEDA : Paid ⟨27/64,9/16,0,33/40,0,33/20,3/4,1,23/200,23/100⟩ :=
  leaf 0 191 0 (by decide +kernel)

theorem parteeDbED : Paid ⟨9/32,9/16,0,33/40,0,33/20,3/4,1,23/200,23/100⟩ :=
  split0 (27/64) parteeDbEDa parteeDbEDA

theorem parteeDbE : Paid ⟨9/32,9/16,0,33/40,0,33/20,1/2,1,23/200,23/100⟩ :=
  split3 (3/4) parteeDbEd parteeDbED

theorem parteeDb : Paid ⟨9/32,9/16,0,33/40,0,33/20,1/2,1,0,23/100⟩ :=
  split4 (23/200) parteeDbe parteeDbE

theorem parteeDB : Paid ⟨9/32,9/16,33/40,33/20,0,33/20,1/2,1,0,23/100⟩ :=
  leaf 0 197 0 (by decide +kernel)

theorem parteeD : Paid ⟨9/32,9/16,0,33/20,0,33/20,1/2,1,0,23/100⟩ :=
  split1 (33/40) parteeDb parteeDB

theorem partee : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1,0,23/100⟩ :=
  split3 (1/2) parteed parteeD

theorem parteEdbbcbcbacd : Paid ⟨9/32,27/64,0,33/320,0,33/160,0,1/4,23/100,23/50⟩ :=
  leaf 947 0 0 (by decide +kernel)

theorem parteEdbbcbcbacDc : Paid ⟨9/32,27/64,0,33/320,0,33/320,1/4,1/2,23/100,23/50⟩ :=
  leaf 30123 0 0 (by decide +kernel)

theorem parteEdbbcbcbacDCec : Paid ⟨9/32,27/64,0,33/320,33/320,99/640,1/4,1/2,23/100,69/200⟩ :=
  leaf 378 0 0 (by decide +kernel)

theorem parteEdbbcbcbacDCeC : Paid ⟨9/32,27/64,0,33/320,99/640,33/160,1/4,1/2,23/100,69/200⟩ :=
  leaf 112 0 0 (by decide +kernel)

theorem parteEdbbcbcbacDCe : Paid ⟨9/32,27/64,0,33/320,33/320,33/160,1/4,1/2,23/100,69/200⟩ :=
  split2 (99/640) parteEdbbcbcbacDCec parteEdbbcbcbacDCeC

theorem parteEdbbcbcbacDCE : Paid ⟨9/32,27/64,0,33/320,33/320,33/160,1/4,1/2,69/200,23/50⟩ :=
  leaf 154 0 0 (by decide +kernel)

theorem parteEdbbcbcbacDC : Paid ⟨9/32,27/64,0,33/320,33/320,33/160,1/4,1/2,23/100,23/50⟩ :=
  split4 (69/200) parteEdbbcbcbacDCe parteEdbbcbcbacDCE

theorem parteEdbbcbcbacD : Paid ⟨9/32,27/64,0,33/320,0,33/160,1/4,1/2,23/100,23/50⟩ :=
  split2 (33/320) parteEdbbcbcbacDc parteEdbbcbcbacDC

theorem parteEdbbcbcbac : Paid ⟨9/32,27/64,0,33/320,0,33/160,0,1/2,23/100,23/50⟩ :=
  split3 (1/4) parteEdbbcbcbacd parteEdbbcbcbacD

theorem parteEdbbcbcbaCd : Paid ⟨9/32,27/64,0,33/320,33/160,33/80,0,1/4,23/100,23/50⟩ :=
  leaf 115 0 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
