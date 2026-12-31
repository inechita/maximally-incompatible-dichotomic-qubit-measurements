import QubitMeasurements.Seven.CoverLeaf

/-! Coverage by closed child cells. Overlap is harmless, a gap is rejected. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

inductive Axis where
  | a | d | n

def leftPart (b : Cell) (i : Axis) (k : ℕ) : Cell :=
  match i with
  | .a => { b with A := k }
  | .d => { b with D := k }
  | .n => { b with N := k }

def rightPart (b : Cell) (i : Axis) (k : ℕ) : Cell :=
  match i with
  | .a => { b with a := k }
  | .d => { b with d := k }
  | .n => { b with n := k }

def linked (x y : ℕ) : Bool := decide (y ≤ x)

theorem stitch {b : Cell} (i : Axis) (x y : ℕ) (h : linked x y = true)
    (hl : Clear (leftPart b i x)) (hr : Clear (rightPart b i y)) : Clear b := by
  intro a d n hb ht
  obtain ⟨ha,hA,hd,hD,hn,hN⟩ := hb
  have hk := val_le (of_decide_eq_true h : y ≤ x)
  cases i
  · rcases le_total a (val x) with he|he
    · exact hl ⟨ha,he,hd,hD,hn,hN⟩ ht
    · exact hr ⟨hk.trans he,hA,hd,hD,hn,hN⟩ ht
  · rcases le_total d (val x) with he|he
    · exact hl ⟨ha,hA,hd,he,hn,hN⟩ ht
    · exact hr ⟨ha,hA,hk.trans he,hD,hn,hN⟩ ht
  · rcases le_total n (val x) with he|he
    · exact hl ⟨ha,hA,hd,hD,hn,he⟩ ht
    · exact hr ⟨ha,hA,hd,hD,hk.trans he,hN⟩ ht

inductive Partition where
  | leaf (v : Support) (j : Corners)
  | fork (i : Axis) (x y : ℕ) (l r : Partition)

def inspectCell : Partition → Cell → Bool
  | .leaf v j, b => leafOK b v j
  | .fork i x y l r, b =>
    linked x y && inspectCell l (leftPart b i x) && inspectCell r (rightPart b i y)

theorem inspect_sound (p : Partition) {b : Cell} (h : inspectCell p b = true) : Clear b := by
  induction p generalizing b with
  | leaf v j => exact leaf_sound (b:=b) (v:=v) (j:=j) h
  | fork i x y l r ih jh =>
    simp only [inspectCell,Bool.and_eq_true] at h
    exact stitch i x y h.1.1 (ih h.1.2) (jh h.2)

def outer : Cell := ⟨200000,1340000,200000,1000000,200000,1000000⟩

theorem outer_covers {a d n : ℝ} (h : Trial a d n) : Covers outer a d n := by
  obtain ⟨ha,hA⟩ := h.A
  obtain ⟨hd,hD⟩ := h.D
  obtain ⟨hn,hN⟩ := h.N
  constructor <;> norm_num [outer,val,grid] <;> linarith

end

end QubitSettings.Seven.Census.Thirteen.Doubled
