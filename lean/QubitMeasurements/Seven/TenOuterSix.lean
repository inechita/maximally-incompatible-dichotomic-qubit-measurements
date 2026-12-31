import QubitMeasurements.Seven.TenOuterPanel

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

theorem chord0 : Panel (0/1000) (500/1000) (274920/1000000) (-156040/1000000)
    (0/1000000) (189225/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem chord1 : Panel (500/1000) (540/1000) (321775/1000000) (-249750/1000000)
    (0/1000000) (189225/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem chord2 : Panel (540/1000) (575/1000) (331167/1000000) (-267143/1000000)
    (0/1000000) (189225/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem chord3 : Panel (575/1000) (700/1000) (356454/1000000) (-311120/1000000)
    (0/1000000) (120000/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem chord4 : Panel (575/1000) (700/1000) (356454/1000000) (-311120/1000000)
    (120000/1000000) (189225/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem chord5 : Panel (700/1000) (836/1000) (430405/1000000) (-416765/1000000)
    (0/1000000) (189225/1000000) := by
  norm_num [Panel, F, D, Good, det, gap, Samples]

theorem coverage {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 836/1000)
    (hx : 0 ≤ x) (hx' : x ≤ 189225/1000000) :
    ∃ y : ℝ, 0 ≤ y ∧ F t y ≤ 0 ∧ 0 ≤ det t y x x := by
  have ht0 : 0/1000 ≤ t := by simpa using ht
  have hx0 : 0/1000000 ≤ x := by simpa using hx
  rcases le_total t (500/1000) with h|g
  · exact chord0.holds ht0 h hx0 hx' (by norm_num) (by norm_num)
  rcases le_total t (540/1000) with h|g'
  · exact chord1.holds g h hx0 hx' (by norm_num) (by norm_num)
  rcases le_total t (575/1000) with h|g''
  · exact chord2.holds g' h hx0 hx' (by norm_num) (by norm_num)
  rcases le_total t (700/1000) with h|g'''
  · rcases le_total x (120000/1000000) with u|u
    · exact chord3.holds g'' h hx0 u (by norm_num) (by norm_num)
    · exact chord4.holds g'' h u hx' (by norm_num) (by norm_num)
  exact chord5.holds g''' ht' hx0 hx' (by norm_num) (by norm_num)

theorem shifted_rejected :
    ¬ Panel 0 (500/1000) (275/1000) (-156040/1000000) 0 (189225/1000000) := by
  intro h
  have hh := h.2.2.1
  norm_num [F, D] at hh

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
