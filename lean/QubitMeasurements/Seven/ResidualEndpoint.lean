import QubitMeasurements.Seven.ResidualLedger

/-!
# The unresolved comparison on the lower chambers

Keep the whole twelve-contact layer and the possibility of a mask outside
the supplied list at each of the two intermediate heights. A strict bound
against the unknown optimum rules out an optimizer. To turn it into a
benchmark comparison we first place an actual maximizer.
-/

namespace QubitSettings.Seven.Census.Deletion.Ledger

open ContactRank (contacts exact_contacts Realized ExtremeGram)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64

/-- Unlisted masks are deliberately retained. This is not an assumption
that the lower census is complete. -/
def Outstanding (S : Finset W) : Prop :=
  S.card = 12 ∨ ¬ Listed S ∨
    (S.card = 13 ∧ ∃ k ∈ pending13.map Prod.snd, Orbit k S) ∨
    (S.card = 14 ∧ ∃ k ∈ pending14.map Prod.snd, Orbit k S)

def Residual (p : ℝ → Prop) : Prop :=
  ∀ (a : Fin 11) (m : ℕ), Lower a m → Realized (kept a m) → Outstanding (kept a m) →
    ∀ x : Fin 7 → V, maxSignedSum x = 1 → Exact x (kept a m) → p (normSum x)

theorem outstanding_of_optimum {S : Finset W} {x : Fin 7 → V}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (he : Exact x S)
    (lo : 12 ≤ S.card) (hi : S.card ≤ 14) : Outstanding S := by
  by_cases ht : S.card = 12
  · exact .inl ht
  by_cases listed : Listed S
  · obtain ⟨k,hk,σ,d,hs⟩ := listed
    have ex : Exact x (Transport.mask σ d (unpack k)) := by rwa [hs]
    have eq := orbit_card (k := k) (S := S) ⟨σ,d,hs⟩
    rcases (by omega : S.card = 13 ∨ S.card = 14) with h|h
    · exact .inr (.inr (.inl ⟨h,k,optimizer13 hk σ d hf hl ex (eq.symm.trans h),σ,d,hs⟩))
    · exact .inr (.inr (.inr ⟨h,k,optimizer14 hk σ d hf hl ex (eq.symm.trans h),σ,d,hs⟩))
  exact .inr (.inl listed)

/-- No assumption about optimizers with fewer than twelve contacts. -/
theorem place {p : ℝ → Prop} (h : Residual p) {x : Fin 7 → V}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (hc : 12 ≤ (contacts x).card) :
    16 ≤ (contacts x).card ∨ p (R 7) := by
  by_cases hs : 16 ≤ (contacts x).card
  · exact .inl hs
  obtain ⟨σ,d,a,ha,hp,hr⟩ := Arrangement.placed_optimizer hf hl (exact_contacts x) hc
  obtain ⟨m,hm,he⟩ := Arrangement.retain_subset _ ha
  rw [Interpolation.template_size] at hm
  change kept a m = _ at he
  have hk : (kept a m).card = (contacts x).card := by rw [he,Transport.card_mask]
  have hd : Middle a m := ⟨hm,by rw [he]; exact hp,by omega,by omega⟩
  obtain ⟨y,⟨hy,hy'⟩,ey⟩ := (Transport.optimal_iff σ d (contacts x)).mp
    ⟨x,⟨hf,hl⟩,exact_contacts x⟩
  rw [← he] at ey hr
  rcases reduce_middle hd hy ey with hu|hu
  · exact (hu.not_ge (benchmark_le_R.trans_eq hy'.symm)).elim
  have ho := outstanding_of_optimum hy hy' ey hu.2.2.1 hu.2.2.2.1
  exact .inr (hy' ▸ h a m hu hr ho y (CubeWinner.optimizer_cap hy hy') ey)

theorem restrict_comparison {p : ℝ → Prop} (h : Comparison p) : Residual p :=
  fun a m hl hr _ => h a m hl hr

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Residual (· ≤ benchmark) := by
  refine ⟨fun h => restrict_comparison (value_iff_lower.mp h),fun h => ?_⟩
  obtain ⟨x,hf,hl,_,_,_,he,hp,_⟩ := ContactRank.selected
  have hu : R 7 ≤ benchmark := by
    rcases place h hf.le hl hp.1 with hc|hc
    · exact hl.symm.trans_le (large_score hf.le he hc).1
    exact hc
  exact (le_antisymm hu benchmark_le_R).trans benchmark_eq

theorem extreme {x : Fin 7 → V} (h : Residual (· < benchmark))
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (he : ExtremeGram x) :
    Rotated x witness := by
  have hn := ContactRank.twelve hf hl he
  have ht := (place h hf hl hn).resolve_right benchmark_le_R.not_gt
  exact (CubeWinner.winning_optimizer hf hl
    (carries_of_card hf (deletion_gap.trans_eq hl.symm) (exact_contacts x) ht)).2

theorem strict_iff : StrictMiddle ↔ Residual (· < benchmark) := by
  refine ⟨fun h => restrict_comparison (strict_iff_lower.mp h),fun h => ?_⟩
  apply classification_iff_strict.mp
  apply classification_iff_sixteen.mpr
  intro x hf hl
  have he := ContactRank.extreme_of_cube (fun _ => extreme h) x hf.le hl
  exact card_of_rotated (extreme h hf.le hl he)

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Residual (· ≤ benchmark) :=
  Physical.gamma_iff_value.trans value_iff

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Residual (· < benchmark) :=
  Physical.threshold_and_unique_iff.trans strict_iff

end QubitSettings.Seven.Census.Deletion.Ledger
