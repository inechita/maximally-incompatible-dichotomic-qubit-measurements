import QubitMeasurements.Seven.AxialPairChecker

/-! Exact rational Gram factors at row 32, with a separate rank-seven form for ray 164. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

open SplitPair (signs)

def traceForms : Fin 11 → SixContacts.Form 7 :=
  ![⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![1,-1,0,0,0,0,1])]⟩,
    ⟨2197411726440,[(26159663410,![12,-7,0,0,-7,7,7]),
      (275364878,![0,95,84,-84,-49,49,-35]),
      (5986193,![0,0,552,-77,-322,322,245]),
      (180823,![0,0,0,3145,-2254,-1610,2639]),
      (34998,![0,0,0,0,2852,-2905,1603]),
      (4660890,![0,0,0,0,0,307,-245]),
      (159514299360,![0,0,0,0,0,0,1])]⟩]

def rays32 (a : Fin 11) (s : Fin 7 → ℤˣ) := rays a (fun i => s i * signs i)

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

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
