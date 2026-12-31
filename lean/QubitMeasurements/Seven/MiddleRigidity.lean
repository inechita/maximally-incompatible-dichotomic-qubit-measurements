import QubitMeasurements.Seven.FrameDefect

/-!
# From strict bounds in the middle chambers to every optimizer

For the value alone one can select an optimizer. At equality this selection
does not suffice. We use the frame defect to pass from the extreme optima
to every optimum and transport the *entire* tied set in each direction.
-/

namespace QubitSettings.Seven.Census.Deletion

open ContactRank (contacts exact_contacts Realized ExtremeGram)
open Transport (Exact)
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The remaining comparison in the unweighted seven-column model.
The cap is attained. No preferred sign or nonzero contact price is required. -/
def StrictMiddle : Prop :=
  ∀ (a : Fin 11) (m : ℕ), Middle a m → Realized (kept a m) →
    ∀ x : Fin 7 → E, maxSignedSum x = 1 → Exact x (kept a m) → normSum x < benchmark

/-- The other direction of the reduction. The exact mask, including all ties,
precludes an unlisted second optimizer at the benchmark. -/
theorem strict_of_classification
    (h : R 7 = 4 / 3 + 1 / √3 ∧
      ∀ x : Fin 7 → E, maxSignedSum x ≤ 1 → (normSum x = R 7 ↔ Rotated x witness)) :
    StrictMiddle := by
  intro a m hm _ x hc he
  have hb : R 7 = benchmark := h.1.trans benchmark_eq.symm
  have hle : normSum x ≤ R 7 := (isGreatest_R 7).2 ⟨x,hc.le,rfl⟩
  refine lt_of_le_of_ne (hle.trans_eq hb) fun eq => ?_
  have hor := (h.2 x hc.le).mp (eq.trans hb.symm)
  have hh : contacts x = kept a m :=
    Finset.ext fun t => (exact_contacts x t).symm.trans (he t)
  have ht := card_of_rotated hor
  rw [hh] at ht
  have hu := hm.2.2.2
  omega

/-- The signed placement may change the optimizer. Cardinality is preserved
in both directions, which suffices to return to the original tuple. -/
theorem large_of_twelve (h : StrictMiddle) {x : Fin 7 → E}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (hc : 12 ≤ (contacts x).card) :
    16 ≤ (contacts x).card := by
  by_contra! hsmall
  obtain ⟨σ,d,a,ha,hp,hr⟩ := Arrangement.placed_optimizer hf hl (exact_contacts x) hc
  obtain ⟨m,hm,he⟩ := Arrangement.retain_subset _ ha
  rw [Interpolation.template_size] at hm
  change kept a m = _ at he
  have hk : (kept a m).card = (contacts x).card := by rw [he, Transport.card_mask]
  have hd : Middle a m :=
    ⟨hm,by rw [he]; exact hp,by omega,by omega⟩
  obtain ⟨y,⟨hy,hy'⟩,ey⟩ := (Transport.optimal_iff σ d (contacts x)).mp
    ⟨x,⟨hf,hl⟩,exact_contacts x⟩
  exact (h a m hd (by rw [he]; exact hr) y (CubeWinner.optimizer_cap hy hy')
    (by rw [he]; exact ey)).not_ge (benchmark_le_R.trans_eq hy'.symm)

theorem extreme_cube (h : StrictMiddle) (x : Fin 7 → E)
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (he : ExtremeGram x) :
    Rotated x witness := by
  have hc := large_of_twelve h hf hl (ContactRank.twelve hf hl he)
  exact (CubeWinner.winning_optimizer hf hl
    (carries_of_card hf (deletion_gap.trans_eq hl.symm) (exact_contacts x) hc)).2

theorem classification_iff_strict :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ x : Fin 7 → E, maxSignedSum x ≤ 1 → (normSum x = R 7 ↔ Rotated x witness)) ↔
      StrictMiddle := by
  refine ⟨strict_of_classification,fun h => classification_iff_sixteen.mpr ?_⟩
  intro x hc hl
  exact card_of_rotated (extreme_cube h x hc.le hl
    (ContactRank.extreme_of_cube (extreme_cube h) x hc.le hl))

end QubitSettings.Seven.Census.Deletion
