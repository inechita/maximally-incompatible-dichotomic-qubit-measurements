import QubitMeasurements.Seven.TenComparison
import QubitMeasurements.Seven.SixThreshold

/-!
# The classical six-contact bound on twelve retained words

The chamber identification and the choice of contact flips are independent
signed permutations. The frame bounds on seven columns and on the merged
six columns use the very same nonnegative slack expansion.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Six

open Thirteen.SixContacts

theorem six_compare {k m n : ℕ} {a : Fin 11}
    (f : Thirteen.Family n a m) (key p : Place)
    (A : Fin n → Form 7) (B : Fin n → Form 6)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k)
    (hp : Anchors p (Interpolation.retained a m))
    (ha : ∀ i, Fits (A i) (ray f p i))
    (hb : ∀ i, Fits (B i) (fun s => ray f p i (split s))) :
    Nine.Canonical (· < benchmark) k := by
  intro x hc he
  rw [← hk] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  have hi := assemble f p A B hp ha hb (h.cap.trans_le hc) (fun t ht => (hy t).mpr ht)
  rw [← h.length, ← (Transport.switch_related p.σ p.d (Transport.switch key.σ key.d x)).length]
  exact (six_contacts hi.cap hi.contact hi.full hi.short).trans
    ((by norm_num : (9553 : ℝ) / 5000 < 47767 / 25000).trans Thirteen.A4.benchmark_lower)

end QubitSettings.Seven.Census.Deletion.Ten.Six
