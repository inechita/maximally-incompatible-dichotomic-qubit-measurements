import QubitMeasurements.Seven.CoverLift

/-! Outward rounding certificates. All integer comparisons are cross-multiplied at a fixed positive scale. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def grid : ℕ := 1000000
def val (i : ℕ) : ℝ := (i:ℝ) / grid

theorem val_nn (i : ℕ) : 0 ≤ val i := by unfold val grid; positivity
theorem val_le {i j : ℕ} (h : i ≤ j) : val i ≤ val j := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem scaled_circle {i j : ℕ} (h : i^2 + j^2 ≤ grid^2) : val i ^ 2 + val j ^ 2 ≤ 1 := by
  have he : (i:ℝ)^2 + (j:ℝ)^2 ≤ (grid:ℝ)^2 := by exact_mod_cast h
  have h0 : (0:ℝ) < grid := by unfold grid; norm_num
  unfold val
  field_simp
  exact he

theorem scaled_edge {w x t e : ℕ} {b : ℝ} (hb : val w ≤ b)
    (h : x^2 ≤ t^2 + 2*w*t) (hh : x^2 + t^2 ≤ e^2) : edge b (val x) ≤ val e := by
  have h0 : (0:ℝ) < grid := by unfold grid; norm_num
  have h1 : (x:ℝ)^2 ≤ (t:ℝ)^2 + 2*w*t := by exact_mod_cast h
  have h2 : (x:ℝ)^2 + (t:ℝ)^2 ≤ (e:ℝ)^2 := by exact_mod_cast hh
  have hg : gap b (val x) ≤ val t := by
    apply gap_upper hb (val_nn x) le_rfl (val_nn w) (val_nn t)
    unfold val
    field_simp
    linarith only [h1]
  apply edge_bound (val_nn _) le_rfl hg (val_nn _)
  unfold val
  field_simp
  linarith only [h2]

structure Sample where
  c : ℕ
  l : ℕ
  f : ℕ
  t : ℕ
  g : ℕ
  u : ℕ
  h : ℕ

def sampleOK (a d n : ℕ) (j : Sample) : Bool :=
  decide (j.c^2 + d^2 ≤ grid^2) &&
  decide (a^2 ≤ j.l^2 + 2*j.c*j.l) && decide (a^2+j.l^2 ≤ j.f^2) &&
  decide (n^2 ≤ j.t^2 + 2*a*j.t) && decide (n^2+j.t^2 ≤ j.g^2) &&
  decide (d^2 ≤ j.u^2 + 2*a*j.u) && decide (d^2 ≤ j.u^2 + 2*j.c*j.u) &&
  decide (d^2+j.u^2 ≤ j.h^2)

theorem sample_sound {a d n : ℕ} {j : Sample} (h : sampleOK a d n j = true) :
    edge (co (val d)) (val a) ≤ val j.f ∧ edge (val a) (val n) ≤ val j.g ∧
      high (val a) (val d) ≤ val j.h := by
  simp only [sampleOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have hb : val j.c ≤ co (val d) := co_lower (val_nn _) le_rfl (scaled_circle hc)
  exact ⟨scaled_edge hb h1 h2,scaled_edge le_rfl h3 h4,
    max_le (scaled_edge le_rfl h5 h7) (scaled_edge hb h6 h7)⟩

end

end QubitSettings.Seven.Census.Thirteen.Doubled
