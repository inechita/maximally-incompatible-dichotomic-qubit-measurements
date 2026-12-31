import QubitMeasurements.Seven.DoubleCore

/-! Return to the signed tuple and the original score. The restricted comparison is local. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def radius (z : Fin 7 → V3) := hyp ‖z 2 + (z 3 + z 4)‖ ‖z 5 + z 6‖
def axis (z : Fin 7 → V3) := ‖z 0 - z 1‖ / radius z
def diagonal (z : Fin 7 → V3) := ‖z 5 + z 6‖ / radius z
def side (z : Fin 7 → V3) := ‖z 3 + z 4‖ / radius z

theorem strict_core {z : Fin 7 → V3} (hi : Doubled.Input z)
    (h : Core (axis z) (diagonal z) (side z)) : normSum z < cut := by
  exact lt_of_not_ge fun hl => outside (to_chart hi hl).trial h

theorem strict_core_R {z : Fin 7 → V3} (hi : Doubled.Input z)
    (h : Core (axis z) (diagonal z) (side z)) : normSum z < R 7 :=
  (strict_core hi h).trans (A4.benchmark_lower.trans_le benchmark_le_R)

def Reduced (k : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3),
    maxSignedSum x ≤ 1 → Transport.Exact x (Transport.mask σ d (unpack k)) →
    cut ≤ normSum x →
    ∃ z, normSum z = normSum x ∧ Doubled.Input z ∧ 0 < radius z ∧
      Trial (axis z) (diagonal z) (side z) ∧ ¬ Core (axis z) (diagonal z) (side z)

theorem Admits.reduce {k : ℕ} (hk : Admits k) : Reduced k := by
  intro σ d x hc he hl
  obtain ⟨z,hz,hi⟩ := hk σ d x hc (fun t ht => (he t).mpr ht)
  have ht := to_chart hi (hz.symm ▸ hl)
  have hb : 3/5 ≤ radius z := ht.bounds.2.2.2.2.1
  exact ⟨z,hz,hi,by linarith,ht.trial,outside ht.trial⟩

theorem reduced35 : Reduced 27413992263 := case35.reduce
theorem reduced280 : Reduced 5239879106983 := case280.reduce

end

end QubitSettings.Seven.Census.Thirteen.Doubled
