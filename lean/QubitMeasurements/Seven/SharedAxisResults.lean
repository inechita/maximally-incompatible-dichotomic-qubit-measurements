import QubitMeasurements.Seven.SharedAxisGram

/-! Necessary conditions for an optimizer at K85933830679. Failure excludes optimality in either normalization. Passing these tests does not imply optimality. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Rectangle (normalize normalize_spec)

structure Necessary (x : Fin 7 → V3) : Prop where
  shorter : ‖x 1‖ < ‖x 0‖
  cross : left x + right x ≤ ‖x 1‖ * (‖x 0‖ - ‖x 1‖)
  strict_iff : left x + right x < ‖x 1‖ * (‖x 0‖ - ‖x 1‖) ↔ left x ≠ right x
  upper : payment x ≤ max (northPrice x) (southPrice x)
  scale_zero : scaleError x = 0
  chord_zero : chordError x = 0
  normal : ∀ v : V3, coupling x * ‖D x‖^2 * inner ℝ (N x) v +
    ‖x 0‖^2 * tilt x * inner ℝ (D x) v = ‖x 0‖ * ‖D x‖^2 * inner ℝ (grad x) v

theorem Input.necessary (h : Input x) (ho : normSum x = R 7) : Necessary x :=
  ⟨h.shorter ho,h.cross_bound ho,h.cross_strict ho,(h.payment_range ho).2,
    h.scale_iff.mpr (h.scale ho),h.chord_eq.trans (sub_eq_zero.mpr (h.ellipse ho)),
    h.gradient ho⟩

theorem Input.strict (h : Input x) (hf : ¬ Necessary x) : normSum x < R 7 :=
  lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.cap,rfl⟩) fun ho => hf (h.necessary ho)

def mismatch (x : Fin 7 → V3) := scaleError x ^ 2 + chordError x ^ 2

theorem mismatch_iff (x : Fin 7 → V3) :
    mismatch x ≠ 0 ↔ scaleError x ≠ 0 ∨ chordError x ≠ 0 := by
  unfold mismatch
  constructor
  · intro he
    by_cases hs : scaleError x = 0
    · exact Or.inr fun hc => he (by rw [hs,hc]; norm_num)
    · exact Or.inl hs
  · rintro (hs|hc)
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)).ne'

theorem Necessary.matching (h : Necessary x) : mismatch x = 0 := by
  rw [mismatch,h.scale_zero,h.chord_zero]
  norm_num

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem necessary66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (ho : normSum x = R 7) : Necessary (bring σ d x) := by
  obtain ⟨hn,h⟩ := identify66 σ d hc he
  exact h.necessary (hn.trans ho)

theorem necessary66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (ho : normSum x / maxSignedSum x = R 7) : Necessary (bring σ d (normalize x)) := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact necessary66 σ d hc ht (hl.trans ho)

theorem strict66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (hf : ¬ Necessary (bring σ d x)) : normSum x < R 7 := by
  obtain ⟨hn,h⟩ := identify66 σ d hc he
  exact hn.symm.trans_lt (h.strict hf)

theorem strict66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (hf : ¬ Necessary (bring σ d (normalize x))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact hl.symm.trans_lt (strict66 σ d hc ht hf)

theorem errors66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (hf : mismatch (bring σ d x) ≠ 0) : normSum x < R 7 :=
  strict66 σ d hc he (fun h => hf h.matching)

theorem errors66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (hf : mismatch (bring σ d (normalize x)) ≠ 0) :
    normSum x / maxSignedSum x < R 7 :=
  strict66_ratio σ d hx he (fun h => hf h.matching)

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
