import QubitMeasurements.Seven.OmitRecover

/-! An exact residual on lengths and positive omitted deficits. The tie at 3/1000 belongs to the second part. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Reduced (l : Fin 7 → ℝ) (w : Row) : Prop :=
  let g := data l w
  let v := g.edges g.marks
  SumTest g (1 - bodies l) ∧ Trial l w g.marks (solved l w v) v (sharedMass l w)

def Large (l : Fin 7 → ℝ) (w : Row) : Prop :=
  3/1000 < w.total ∧ Reduced l w

def SmallAxis (l : Fin 7 → ℝ) (w : Row) : Prop :=
  w.total ≤ 3/1000 ∧ (l 0 < 1/5 ∨ l 1 < 1/5 ∨ l 2 < 1/5) ∧ Reduced l w

theorem project_iff (l : Fin 7 → ℝ) (w : Row) :
    (∃ p q v m, Trial l w p q v m) ↔ Reduced l w := by
  constructor
  · rintro ⟨p,q,v,m,h⟩
    obtain ⟨hm,hv,hq,hs⟩ := h.values
    unfold Reduced
    dsimp only
    rw [hm,hv,hq,hs]
    exact ⟨h.polynomial,h⟩
  · intro h
    exact ⟨_,_,_,_,h.2⟩

theorem split_iff (l : Fin 7 → ℝ) (w : Row) :
    (∃ p q v m, Trial l w p q v m) ↔ Large l w ∨ SmallAxis l w := by
  rw [project_iff]
  constructor
  · intro h
    rcases h.2.alternative with hd|ht
    · exact .inl ⟨hd,h⟩
    rcases lt_or_ge (3/1000) w.total with hd|hd
    · exact .inl ⟨hd,h⟩
    exact .inr ⟨hd,ht,h⟩
  · exact fun h => h.elim (fun a => a.2) (fun b => b.2.2)

theorem disjoint_parts {l : Fin 7 → ℝ} {w : Row} (h : Large l w) : ¬ SmallAxis l w :=
  fun k => h.1.not_ge k.1

theorem residual50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hl : normSum x / maxSignedSum x = R 7) :
    ∃ z : Fin 7 → V3, normSum z = R 7 ∧ Omissions.Input z ∧ Band z ∧
      (Large (fun i => ‖z i‖) (omissions z) ∨ SmallAxis (fun i => ‖z i‖) (omissions z)) := by
  obtain ⟨z,hz,hi,hb,ht⟩ := optimizer50 σ d hx he hl
  exact ⟨z,hz,hi,hb,(split_iff _ _).mp ⟨_,_,_,_,ht⟩⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
