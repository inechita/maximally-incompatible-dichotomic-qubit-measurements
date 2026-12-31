import QubitMeasurements.Seven.RectangleBridge

/-! Convert the merged trace and path price to the deletion inequalities for all admissible rates. All square roots are taken on the nonnegative side. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s : State}

theorem Budget.deletion (h : Budget s) (hw : Weak s) {r : ℝ}
    (hr : 0 ≤ r) (hf : s.f ≤ (1+r)*Real.sqrt s.G) :
    15*benchmark^2 ≤ (18+6*r+13*r^2)*(3-2*pathCharge s.w) := by
  obtain ⟨_,_,hq,he,hc,hu,hv,hg⟩ := hw.lengths
  have hp := cost5 (Real.sqrt s.q) (Real.sqrt s.E) (Real.sqrt s.C)
    (Real.sqrt s.U) (Real.sqrt s.V)
  rw [Real.sq_sqrt hq.le,Real.sq_sqrt he,Real.sq_sqrt hc,Real.sq_sqrt hu,
    Real.sq_sqrt hv] at hp
  have hk : Real.sqrt s.G ^ 2+s.remaining^2/5+
      2/3*(Real.sqrt s.G+s.remaining)^2 ≤ 3-2*pathCharge s.w := by
    have hd := h.charge
    rw [Real.sq_sqrt hg]
    unfold State.allow State.remaining at hd
    unfold State.remaining
    linarith only [hd,hp]
  have hl : benchmark ≤ (1+r)*Real.sqrt s.G+s.remaining :=
    h.score.trans (add_le_add hf (le_refl s.remaining))
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold benchmark; positivity) hl 2) (by norm_num : (0:ℝ) ≤ 15)).trans
    ((weighted_six r (Real.sqrt s.G) s.remaining).trans
      (mul_le_mul_of_nonneg_left hk (by positivity)))

theorem RankData.unique (h : RankData s) {z : ℝ} (hz : 0 ≤ z) :
    s.eval z = 0 ↔ z = shift s.w := by
  obtain ⟨hl,hr⟩ := h.bracket z hz
  exact ⟨fun he => le_antisymm (hl.mp he.le) (hr.mp he.ge),fun he => he.symm ▸ h.root⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
