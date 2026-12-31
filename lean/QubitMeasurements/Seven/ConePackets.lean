import QubitMeasurements.Seven.ConeCases3
import QubitMeasurements.Seven.ConeHigh

/-!
# Binding the literal ray families to the supplied high-contact list
-/

namespace QubitSettings.Seven.Census.Cone.High

structure Packet where
  key : ℕ
  chamber : Fin 11
  deleted : ℕ
  n : ℕ
  b : ℕ
  chart : Chart n b
  check : chart.Good chamber deleted

def packets : List Packet :=
  [⟨121232169757, 1, 606309, _, _, chart00, good00⟩,
   ⟨228287587879, 0, 544259, _, _, chart01, good01⟩,
   ⟨249461346579, 2, 853265, _, _, chart02, good02⟩,
   ⟨1395925320139, 1, 853265, _, _, chart03, good03⟩,
   ⟨2259745309255, 2, 791825, _, _, chart04, good04⟩,
   ⟨140950743622179, 1, 886017, _, _, chart05, good05⟩,
   ⟨142948327329287, 1, 610341, _, _, chart06, good06⟩,
   ⟨146237205627989, 1, 594981, _, _, chart07, good07⟩,
   ⟨248846114750547, 1, 85507, _, _, chart08, good08⟩,
   ⟨351861439979637, 2, 791573, _, _, chart09, good09⟩,
   ⟨4786178422254883, 0, 607301, _, _, chart10, good10⟩,
   ⟨38562071810257323, 0, 540905, _, _, chart11, good11⟩,
   ⟨216456499332972763, 1, 607301, _, _, chart12, good12⟩,
   ⟨613053263964668179, 2, 1675300, _, _, chart13, good13⟩,
   ⟨615305063778353427, 6, 665857, _, _, chart14, good14⟩,
   ⟨2306050834629202193, 2, 627748, _, _, chart15, good15⟩,
   ⟨2314850225229006083, 1, 857601, _, _, chart16, good16⟩,
   ⟨2315283562078735879, 1, 885889, _, _, chart17, good17⟩,
   ⟨2342471186107990279, 2, 1611812, _, _, chart18, good18⟩,
   ⟨2882338946057908759, 1, 857093, _, _, chart19, good19⟩,
   ⟨4648841571209576707, 1, 2692101, _, _, chart20, good20⟩,
   ⟨4899916419460047363, 2, 789769, _, _, chart21, good21⟩,
   ⟨5478633404872283159, 2, 792081, _, _, chart22, good22⟩,
   ⟨9999680082752307783, 2, 789765, _, _, chart23, good23⟩,
   ⟨11538445592212669699, 2, 789777, _, _, chart24, good24⟩,
   ⟨14627697101216171089, 1, 853137, _, _, chart25, good25⟩]

theorem packets_eq :
    packets.map (fun p => (p.key, p.chamber, p.deleted)) = high := by decide +kernel

theorem sizes :
    (packets.filter (fun p => p.n == 6)).length = 1 ∧
    (packets.filter (fun p => p.n == 7)).length = 20 ∧
    (packets.filter (fun p => p.n == 8)).length = 5 ∧
    (packets.map Packet.n).sum = 186 := by decide +kernel

end QubitSettings.Seven.Census.Cone.High
