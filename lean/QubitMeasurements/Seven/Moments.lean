import QubitMeasurements.Seven.Witness

/-!
# Exact parent moments for the cube

Maley §2.1. We work with both signs of each pair. On a tight word the
last four signs have sum zero for type I, and sum ±2 for type II.
-/

namespace QubitSettings.Seven.Parent

local notation "Word" => Fin 7 → ℤˣ

/-- `false` is type I, `true` is type II. -/
def mark (b : Bool) (s : Word) : ℤ :=
  if energy s = 27 ∧ decide ((s 3 : ℤ) + s 4 + s 5 + s 6 ≠ 0) = b then 1 else 0

def raw (s : Word) (k : Fin 3) : ℤ := ∑ i, (s i : ℤ) * cube i k

def size (b : Bool) : ℤ := if b then 8 else 24

def coeff (b : Bool) (i : Fin 7) : ℤ :=
  if b then (if i.val < 3 then 24 else 12) else (if i.val < 3 then 56 else 40)

set_option maxHeartbeats 4000000 in
theorem totals : ∀ b, ∑ s, mark b s = size b := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem unbiased : ∀ b (i : Fin 7), ∑ s : Word, (s i : ℤ) * mark b s = 0 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem moments : ∀ b (i : Fin 7) (k : Fin 3),
    ∑ s : Word, (s i : ℤ) * mark b s * raw s k = coeff b i * cube i k := by
  decide +kernel

end QubitSettings.Seven.Parent
