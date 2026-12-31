import QubitMeasurements.Seven.OmitCyclic

/-! A6 still requires the residual trial. The endpoints at 3/1000 and 6/1000 are included on the lower side of their respective splits. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Below (l : Fin 7 → ℝ) (c : ℝ) : Prop := l 0 < c ∨ l 1 < c ∨ l 2 < c

variable {l : Fin 7 → ℝ} {w : Row}

theorem Reduced.axis20 (h : Reduced l w) (hd : w.total ≤ 6/1000) : Below l (1/5) := by
  have hr := first_rates
  rw [show (1/25 : ℝ) = (1/5)^2 by norm_num] at hr
  exact hr.axis h.2 (by norm_num) hd

theorem Reduced.axis22 (h : Reduced l w) : Below l (11/50) := by
  have hr := second_rates
  rw [show (121/2500 : ℝ) = (11/50)^2 by norm_num] at hr
  exact hr.axis h.2 (by norm_num) (h.2.upper.le.trans (by norm_num))

def Narrow (l : Fin 7 → ℝ) (w : Row) : Prop :=
  3/1000 < w.total ∧ w.total ≤ 6/1000 ∧ Below l (1/5) ∧ Reduced l w

def Wide (l : Fin 7 → ℝ) (w : Row) : Prop :=
  6/1000 < w.total ∧ w.total < 149/10000 ∧ Below l (11/50) ∧ Reduced l w

theorem large_iff (l : Fin 7 → ℝ) (w : Row) :
    Large l w ↔ Narrow l w ∨ Wide l w := by
  constructor
  · rintro ⟨hd,h⟩
    rcases le_or_gt w.total (6/1000) with he|he
    · exact .inl ⟨hd,he,h.axis20 he,h⟩
    · exact .inr ⟨he,h.2.upper,h.axis22,h⟩
  · rintro (⟨hd,_,_,h⟩|⟨hd,_,_,h⟩)
    · exact ⟨hd,h⟩
    · exact ⟨lt_trans (by norm_num) hd,h⟩

theorem parts (l : Fin 7 → ℝ) (w : Row) :
    (∃ p q v m, Trial l w p q v m) ↔ (Narrow l w ∨ Wide l w) ∨ SmallAxis l w := by
  rw [split_iff,large_iff]

theorem refined50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hl : normSum x / maxSignedSum x = R 7) :
    ∃ z : Fin 7 → V3, normSum z = R 7 ∧ Omissions.Input z ∧ Band z ∧
      ((Narrow (fun i => ‖z i‖) (omissions z) ∨ Wide (fun i => ‖z i‖) (omissions z)) ∨
       SmallAxis (fun i => ‖z i‖) (omissions z)) := by
  obtain ⟨z,hz,hi,hb,ht⟩ := residual50 σ d hx he hl
  exact ⟨z,hz,hi,hb,by rwa [← large_iff]⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
