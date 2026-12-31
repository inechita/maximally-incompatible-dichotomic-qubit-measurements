import QubitMeasurements.Seven.PositiveBinding
import QubitMeasurements.Seven.PositiveColumns

/-!
# The positive record test of Appendix I

A record includes the zero-padded samples as 22 base-32 digits.
All 64 inequalities are tested together, using the high bit of
each base-4096 digit. PositiveSound proves the interpretation.
-/

namespace QubitSettings.Seven.Census.Positive

structure Record where
  key : ℕ
  chamber : Fin 11
  deleted : ℕ
  anchor : Fin 64
  back : ℕ
  forward : ℕ
  samples : ℕ

def weight (w : ℕ) (k : Fin 22) : ℕ := (w >>> (5 * k.val)) % 32

def value (w : ℕ) (k : Fin 22) : ℤ := weight w k

def offset (w : ℕ) : ℕ := 2047 - 2 * ∑ k, weight w k

def combination (a : Fin 11) (w : ℕ) : ℕ :=
  offset w * units + padding a + ∑ k, column a k * weight w k

def test (a : Fin 11) (m w : ℕ) : Bool :=
  decide (∀ k : Fin 22, m.testBit k.val = decide (0 < weight w k)) &&
    ((combination a w &&& (2048 * units)) == 2048 * units)

def Record.check (e : Record) : Bool :=
  test e.chamber e.deleted e.samples &&
    bind e.key e.chamber e.deleted e.anchor e.back e.forward

end QubitSettings.Seven.Census.Positive
