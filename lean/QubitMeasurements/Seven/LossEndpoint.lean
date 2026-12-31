import QubitMeasurements.Seven.NineEndpoint
import QubitMeasurements.Seven.LossCase59
import QubitMeasurements.Seven.LossCase65
import QubitMeasurements.Seven.LossCase67
import QubitMeasurements.Seven.LossCase219
import QubitMeasurements.Seven.LossCase283
import QubitMeasurements.Seven.LossCase318
import QubitMeasurements.Seven.LossCase570
import QubitMeasurements.Seven.LossCase611
import QubitMeasurements.Seven.LossCase1251

/-! The remaining nine thirteen-contact cases have direct strict bounds.
The other twenty-six earlier optimum comparisons keep their original scope.
All assertions about the unrestricted threshold below retain the exact
twelve-contact obligation. -/

namespace QubitSettings.Seven.Census.Deletion.Loss

open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {x : Fin 7 → V} {S : Finset W}

theorem strict {k : ℕ} (hk : k ∈ Nine.pending.map Prod.snd) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : normSum x < benchmark := by
  simp only [Nine.pending,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Thirteen.Loss.benchmark59 σ d hc he
  · exact Thirteen.Loss.benchmark65 σ d hc he
  · exact Thirteen.Loss.benchmark67 σ d hc he
  · exact Thirteen.Loss.benchmark219 σ d hc he
  · exact Thirteen.Loss.benchmark283 σ d hc he
  · exact Thirteen.Loss.benchmark318 σ d hc he
  · exact Thirteen.Loss.benchmark570 σ d hc he
  · exact Thirteen.Loss.benchmark611 σ d hc he
  · exact Thirteen.Loss.benchmark1251 σ d hc he

theorem strict_ratio {k : ℕ} (hk : k ∈ Nine.pending.map Prod.snd) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Thirteen.Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict hk σ d hc ht)

theorem thirteen (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 13) :
    normSum x < R 7 := by
  rcases Nine.dichotomy hc he hn with h | ⟨k,hk,σ,d,hs⟩
  · exact h
  rw [← hs] at he
  exact (strict hk σ d hc he).trans_le benchmark_le_R

theorem thirteen_ratio (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 13) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Thirteen.Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (thirteen hc ht hn)

theorem reduce {p : ℝ → Prop} (hp : ∀ s, s < benchmark → p s) :
    Nine.Remaining p ↔ Nine.Twelve p := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro k hk y hc he
  apply hp
  apply strict hk (Equiv.refl _) (fun _ => 1) hc
  rw [← Transport.exact_switch_iff]
  have hy : Transport.switch (Equiv.refl _) (fun _ => 1) y = y := by
    funext i
    simp [Transport.switch]
  rwa [hy]

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Nine.Twelve (· ≤ benchmark) :=
  Nine.value_iff.trans (reduce fun _ h => h.le)

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Nine.Twelve (· < benchmark) :=
  Nine.classification_iff.trans (reduce fun _ h => h)

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Nine.Twelve (· ≤ benchmark) :=
  Nine.gamma_iff.trans (reduce fun _ h => h.le)

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Nine.Twelve (· < benchmark) :=
  Nine.gamma_and_unique_iff.trans (reduce fun _ h => h)

end QubitSettings.Seven.Census.Deletion.Loss
