import QubitMeasurements.Seven.MinorCases4

/-!
# Binding the signed minor certificates to the chamber records
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

def batch : List Certificate :=
  [⟨⟨228287587879, 0, 544259, _, _, High.chart01, High.good01⟩, High.codes01,
    High.fits01, test01, good8, check01⟩,
   ⟨⟨249461346579, 2, 853265, _, _, High.chart02, High.good02⟩, High.codes02,
    High.fits02, test02, good7, check02⟩,
   ⟨⟨1395925320139, 1, 853265, _, _, High.chart03, High.good03⟩, High.codes03,
    High.fits03, test03, good7, check03⟩,
   ⟨⟨2259745309255, 2, 791825, _, _, High.chart04, High.good04⟩, High.codes04,
    High.fits04, test04, good7, check04⟩,
   ⟨⟨140950743622179, 1, 886017, _, _, High.chart05, High.good05⟩, High.codes05,
    High.fits05, test05, good7, check05⟩,
   ⟨⟨142948327329287, 1, 610341, _, _, High.chart06, High.good06⟩, High.codes06,
    High.fits06, test06, good7, check06⟩,
   ⟨⟨146237205627989, 1, 594981, _, _, High.chart07, High.good07⟩, High.codes07,
    High.fits07, test07, good7, check07⟩,
   ⟨⟨248846114750547, 1, 85507, _, _, High.chart08, High.good08⟩, High.codes08,
    High.fits08, test08, good8, check08⟩,
   ⟨⟨4786178422254883, 0, 607301, _, _, High.chart10, High.good10⟩, High.codes10,
    High.fits10, test10, good7, check10⟩,
   ⟨⟨38562071810257323, 0, 540905, _, _, High.chart11, High.good11⟩, High.codes11,
    High.fits11, test11, good8, check11⟩,
   ⟨⟨216456499332972763, 1, 607301, _, _, High.chart12, High.good12⟩, High.codes12,
    High.fits12, test12, good7, check12⟩,
   ⟨⟨2306050834629202193, 2, 627748, _, _, High.chart15, High.good15⟩, High.codes15,
    High.fits15, test15, good7, check15⟩,
   ⟨⟨2314850225229006083, 1, 857601, _, _, High.chart16, High.good16⟩, High.codes16,
    High.fits16, test16, good7, check16⟩,
   ⟨⟨2315283562078735879, 1, 885889, _, _, High.chart17, High.good17⟩, High.codes17,
    High.fits17, test17, good7, check17⟩,
   ⟨⟨2342471186107990279, 2, 1611812, _, _, High.chart18, High.good18⟩, High.codes18,
    High.fits18, test18, good7, check18⟩,
   ⟨⟨2882338946057908759, 1, 857093, _, _, High.chart19, High.good19⟩, High.codes19,
    High.fits19, test19, good7, check19⟩,
   ⟨⟨4648841571209576707, 1, 2692101, _, _, High.chart20, High.good20⟩, High.codes20,
    High.fits20, test20, good7, check20⟩,
   ⟨⟨4899916419460047363, 2, 789769, _, _, High.chart21, High.good21⟩, High.codes21,
    High.fits21, test21, good7, check21⟩,
   ⟨⟨9999680082752307783, 2, 789765, _, _, High.chart23, High.good23⟩, High.codes23,
    High.fits23, test23, good8, check23⟩,
   ⟨⟨11538445592212669699, 2, 789777, _, _, High.chart24, High.good24⟩, High.codes24,
    High.fits24, test24, good7, check24⟩,
   ⟨⟨14627697101216171089, 1, 853137, _, _, High.chart25, High.good25⟩, High.codes25,
    High.fits25, test25, good7, check25⟩]

def excluded : List ℕ :=
  [228287587879, 249461346579, 1395925320139, 2259745309255,
   140950743622179, 142948327329287, 146237205627989, 248846114750547,
   4786178422254883, 38562071810257323, 216456499332972763, 2306050834629202193,
   2314850225229006083, 2315283562078735879, 2342471186107990279, 2882338946057908759,
   4648841571209576707, 4899916419460047363, 9999680082752307783, 11538445592212669699,
   14627697101216171089]

def remaining : List ℕ :=
  [121232169757, 351861439979637, 613053263964668179, 615305063778353427,
   5478633404872283159]

end QubitSettings.Seven.Census.Minor
