import QubitMeasurements.Seven.SplitGramRoot

/-! Orient the mask at row 32. Nine triangle forms and one five-entry form give the frame budget. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def traceForms : Fin 10 → SixContacts.Form 7 :=
  ![⟨1,[(1,![0,-1,-1,0,1,0,0])]⟩,
    ⟨1,[(1,![0,-1,-1,1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![1,-1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,-1,0,1,-1,0,1])]⟩]

def rays32 (a : Fin 10) (s : Fin 7 → ℤˣ) := rays a (fun i => s i * signs i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem trace_fits : ∀ a, SixContacts.Fits (traceForms a) (rays32 a) := by
  decide +kernel

theorem Expansion.budget (h : Expansion x w) : 0 ≤ originalBudget x := by
  let y := fun i => signs i • x i
  have hy : SixContacts.Bound y := by
    refine SixContacts.from_slack y traceForms rays32 (fun a => 8 * w a)
      trace_fits (fun a => mul_nonneg (by norm_num) (h.pos a)) ?_
    intro s
    simpa only [rays32,y,mul_smul,Finset.mul_sum,mul_assoc] using
      h.slack (fun i => s i * signs i)
  simp only [SixContacts.Bound,normSum,y,norm_units_zsmul] at hy
  unfold originalBudget normSum
  linarith only [hy]

def Spread (x : Fin 7 → V3) : Prop :=
  ∀ i, 77 / 1000 < ‖x i‖ ∧ ‖x i‖ < 47 / 100

theorem Expansion.spread (h : Expansion x w) (hn : benchmark ≤ normSum x) :
    Spread x := (length_box hn h.budget).1

theorem Expansion.strict_of_spread (h : Expansion x w) (hs : ¬ Spread x) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  have hn : normSum x < benchmark := lt_of_not_ge (fun ht => hs (h.spread ht))
  exact ⟨hn,hn.trans_le benchmark_le_R⟩

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
