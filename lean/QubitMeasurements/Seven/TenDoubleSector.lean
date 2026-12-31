import QubitMeasurements.Seven.TenDoubleDisk

/-! A common strict sector for both double-flip optimizer models. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → V} {d : Site}

theorem geometry (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : Disk x := by
  have ht := lower hd h hl
  rcases hd with rfl|rfl
  · exact disk (S := S1794) h.2.1 h.2.2.1 h.2.2.2 ht (by decide)
  · exact disk (S := S2170) h.2.1 h.2.2.1 h.2.2.2 ht (by decide)

theorem second_pair (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (g : Disk x) :
    (‖centre x‖+‖Y x‖)*(‖x 2‖+‖x 3‖)^2 ≤ 2*‖centre x‖*‖C x‖^2 := by
  rcases hd with rfl|rfl
  · exact Tilt.estimate (U := x 2) (V₀ := x 3) (tilt1794 h g) g.cn g.rn.le g.rad
  · have e : -x 3 + -x 2 = -C x := by unfold C; abel
    have f : P x = -x 2 - -x 3 := by unfold P; abel
    have hc : 0 < ‖-x 3 + -x 2‖ := by rw [e,norm_neg]; exact g.cn
    have hr : ‖centre x‖^2 = ‖Y x‖^2 + ‖-x 3 + -x 2‖^2 := by
      rw [e,norm_neg]; exact g.rad
    have ht := tilt2170 h g
    rw [f] at ht
    have h₁ := ht.estimate hc g.rn.le hr
    rw [e,norm_neg,norm_neg,norm_neg,add_comm ‖x 3‖ ‖x 2‖] at h₁
    exact h₁

structure Sector (x : Fin 7 → V) : Prop where
  disk : Disk x
  large : Large x
  high : ‖Y x‖ < 8531/10000*‖centre x‖
  transverse : 5217/10000*‖centre x‖ < ‖C x‖
  short : (‖centre x‖+‖Y x‖)*(‖x 2‖+‖x 3‖)^2 ≤ 2*‖centre x‖*‖C x‖^2

theorem sector (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : Sector x := by
  have g := geometry hd h hl
  have hp := second_pair hd h g
  have hu := reverse_cut (norm_nonneg _) g.cn.le g.rn g.rad hp (other_gap h.1 hl)
  exact ⟨g,lower hd h hl,hu.1,hu.2,hp⟩

theorem sector_iff (hd : d = site1794 ∨ d = site2170) :
    Nine.Canonical (· < R 7) d.key ↔
      ∀ y, Model d y → benchmark ≤ normSum y → Sector y → normSum y < R 7 := by
  rw [residual_iff hd]
  constructor
  · exact fun h y hy hb hs => h y hy hb hs.large
  · exact fun h y hy hb _ => h y hy hb (sector hd hy hb)

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
