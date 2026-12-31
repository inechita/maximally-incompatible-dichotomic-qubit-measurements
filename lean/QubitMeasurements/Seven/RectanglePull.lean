import QubitMeasurements.Seven.RectangleData

/-! Both sign cubes use the same ten nonnegative coefficients. A signed pullback preserves the whole contact set and the objective. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Interpolation A4

structure Input (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local59
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rows59 a s : ℝ)

theorem orient {y : Fin 7 → V3} (hc : maxSignedSum y ≤ 1)
    (he : Transport.Exact y (retained 1 606453)) :
    ∃ w, Input (Transport.switch place59.σ place59.d y) w := by
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0059.family place59 hc
    (fun t ht => (he t).mpr ht)
  refine ⟨fun a => c a / 8, ?_, ?_,fun a => div_nonneg (hp a) (by norm_num),?_⟩
  · rwa [(Transport.switch_related place59.σ place59.d _).cap]
  · intro t
    unfold Slack.deficit
    rw [SixContacts.eval_index,he,anchor59]
  · intro s
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rows59
    ring

theorem pull59 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611))) :
    ∃ z w, normSum z = normSum x ∧ Input z w := by
  obtain ⟨τ,b,hb⟩ := packet59.binding key59
  change Transport.mask τ b (retained 1 606453) = unpack 77544310611 at hb
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap,(Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 606453) := by
    unfold y
    rwa [Transport.exact_switch_iff,hb,Transport.exact_switch_iff]
  obtain ⟨w,hw⟩ := orient hy ht
  refine ⟨_,w,?_,hw⟩
  unfold y
  rw [(Transport.switch_related place59.σ place59.d _).length,
    (Transport.switch_related τ b _).length,(Transport.switch_related σ d _).length]

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.restrict (h : Input x w) (s : Fin 6 → ℤˣ) :
    1 - ‖∑ i, s i • merge x i‖ ^ 2 =
      8 * ∑ a, w a * (rows59 a (SixContacts.split s) : ℝ) := by
  rw [merge_eq]
  exact h.slack _

theorem Input.full (h : Input x w) : 0 ≤ Twin.allowance x := by
  obtain ⟨u,hu⟩ := directions_exist x
  exact le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg x u))
    (mul_nonneg (mul_nonneg (by norm_num) (h.pos 0)) (sq_nonneg _)))
    (Twin.frame_bound hu full59 rows59 w full_fits59 h.pos h.slack 0)

theorem Input.short (h : Input x w) : 0 ≤ Twin.allowance (merge x) := by
  obtain ⟨u,hu⟩ := directions_exist (merge x)
  exact le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg (merge x) u))
    (mul_nonneg (mul_nonneg (by norm_num) (h.pos 0)) (sq_nonneg _)))
    (Twin.frame_bound hu merged59 _ w merged_fits59 h.pos h.restrict 0)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
