import QubitMeasurements.Seven.CoverCorner

/-! One closed leaf. The supporting parameters and the rule must be common to all eight corners. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Cell where
  a : ℕ
  A : ℕ
  d : ℕ
  D : ℕ
  n : ℕ
  N : ℕ

structure Corners where
  j0 : Sample
  j1 : Sample
  j2 : Sample
  j3 : Sample
  j4 : Sample
  j5 : Sample
  j6 : Sample
  j7 : Sample

def guardOK (b : Cell) (v : Support) : Bool :=
  decide (v.p^2+v.q^2 ≤ grid^2) && decide (b.D ≤ grid) &&
    (if v.rule = .price then
      decide (b.A ≤ 400000) && decide (500000 ≤ b.d) &&
      decide (b.D ≤ 700000) && decide (400000 ≤ b.n)
    else true)

def leafOK (b : Cell) (v : Support) (j : Corners) : Bool :=
  guardOK b v &&
  cornerOK v b.a b.d b.n j.j0 &&
  cornerOK v b.a b.d b.N j.j1 &&
  cornerOK v b.a b.D b.n j.j2 &&
  cornerOK v b.a b.D b.N j.j3 &&
  cornerOK v b.A b.d b.n j.j4 &&
  cornerOK v b.A b.d b.N j.j5 &&
  cornerOK v b.A b.D b.n j.j6 &&
  cornerOK v b.A b.D b.N j.j7

structure Covers (b : Cell) (a d n : ℝ) : Prop where
  loA : val b.a ≤ a
  hiA : a ≤ val b.A
  loD : val b.d ≤ d
  hiD : d ≤ val b.D
  loN : val b.n ≤ n
  hiN : n ≤ val b.N

def Clear (b : Cell) : Prop := ∀ {a d n : ℝ}, Covers b a d n → Trial a d n → False

variable {b : Cell} {v : Support} {a d n : ℝ}

theorem central_guard (h : guardOK b v = true) (hb : Covers b a d n)
    (e : v.rule = .price) : Central a d n := by
  simp only [guardOK,e,if_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩⟩ := h
  refine ⟨hb.hiA.trans ((val_le h1).trans ?_), le_trans ?_ ((val_le h2).trans hb.loD),
    hb.hiD.trans ((val_le h3).trans ?_), le_trans ?_ ((val_le h4).trans hb.loN)⟩ <;>
    norm_num [val,grid]

theorem leaf_sound {j : Corners} (h : leafOK b v j = true) : Clear b := by
  intro a d n hb x
  simp only [leafOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have hy := x.needs v.rule (central_guard hg hb)
  have hz := hg
  simp only [guardOK,Bool.and_eq_true,decide_eq_true_eq] at hz
  have he : val b.D ≤ 1 := (val_le hz.1.2).trans (by norm_num [val,grid])
  have k : Pass v a d n := by
    apply box_lift (val_nn v.r) (val_nn b.d) he hb.loA hb.hiA hb.loD hb.hiD hb.loN hb.hiN
    rintro i j' k (rfl|rfl) (rfl|rfl) (rfl|rfl)
    · exact corner_sound h0
    · exact corner_sound h1
    · exact corner_sound h2
    · exact corner_sound h3
    · exact corner_sound h4
    · exact corner_sound h5
    · exact corner_sound h6
    · exact corner_sound h7
  exact Below.refutes k (val_nn _) (scaled_circle hz.1.1) x hy

end

end QubitSettings.Seven.Census.Thirteen.Doubled
