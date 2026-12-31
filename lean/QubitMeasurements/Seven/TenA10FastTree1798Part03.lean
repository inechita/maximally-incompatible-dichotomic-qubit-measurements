import QubitMeasurements.Seven.TenA10FastTree1798Part02

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem pooled1798D_375 : Proves book1798 ![21,13,4,12,15,7,8,9,10,11] :=
  thin safe1798_22 ![9,7,0,6,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798D_376 : Proves book1798 ![21,13,4,12,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798D_374 pooled1798D_375 (by decide +kernel)

theorem pooled1798D_377 : Proves book1798 ![21,14,4,12,6,7,8,9,10,11] :=
  thin safe1798_184 ![10,9,1,8,2,3,4,5,6,7] (by decide +kernel)

theorem pooled1798D_378 : Proves book1798 ![21,13,4,12,6,7,8,9,10,11] :=
  by_pair 4 1 pair1798_26 pooled1798D_376 pooled1798D_377 (by decide +kernel)

theorem pooled1798D_379 : Proves book1798 ![2,21,4,12,6,7,8,9,10,11] :=
  thin safe1798_184 ![0,10,1,8,2,3,4,5,6,7] (by decide +kernel)

theorem pooled1798D_380 : Proves book1798 ![2,13,4,12,6,7,8,9,10,11] :=
  by_pair 0 1 pair1798_37 pooled1798D_378 pooled1798D_379 (by decide +kernel)

theorem pooled1798D_381 : Proves book1798 ![2,13,4,5,6,7,8,9,10,11] :=
  by_pair 0 3 pair1798_6 pooled1798D_373 pooled1798D_380 (by decide +kernel)

theorem pooled1798D_382 : Proves book1798 ![2,3,4,5,6,7,8,9,10,11] :=
  by_pair 0 1 pair1798_0 pooled1798D_364 pooled1798D_381 (by decide +kernel)

theorem face1798D : Bounded source1798 (((Finset.univ : Finset (Fin 12)).erase 0).erase 1) :=
  from_selector (![0,0,0,1,2,3,4,5,6,7,8,9] : Fin 12 → Fin 10)
    (by decide +kernel) (by decide +kernel) payable1798 pooled1798D_382

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
