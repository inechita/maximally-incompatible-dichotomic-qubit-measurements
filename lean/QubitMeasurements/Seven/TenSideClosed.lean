import QubitMeasurements.Seven.TenSideData381
import QubitMeasurements.Seven.TenSideData2080

/-! Strict optimizer exclusions for both masks and every signed permutation in both normalizations. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

def keysOneSide : List ℕ := [214832254235,36028805621482983]

theorem excluded {k : ℕ} (hk : k ∈ keysOneSide) : Nine.Canonical (· < R 7) k := by
  simp only [keysOneSide,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact bound381
  · exact bound2080

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem signed {k : ℕ} (hk : k ∈ keysOneSide) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < R 7 :=
  Nine.signed (excluded hk) σ d hc he

theorem ratio {k : ℕ} (hk : k ∈ keysOneSide) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) {x : Fin 7 → V} (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack k))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio (excluded hk) σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
