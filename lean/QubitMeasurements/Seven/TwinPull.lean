import QubitMeasurements.Seven.TwinData432

/-! Recover the very same marked weight on both sign cubes for each transported exact mask. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

structure Input (x : Fin 7 → V3) (w : Fin 12 → ℝ) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x localMask
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (fullRay a s : ℝ)

theorem orient {y : Fin 7 → V3} (hc : maxSignedSum y ≤ 1)
    (he : Transport.Exact y (retained 0 542951)) :
    ∃ w, Input (Transport.switch place.σ place.d y) w := by
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0432.family place hc
    (fun t ht => (he t).mpr ht)
  refine ⟨fun a => c a / 8, ?_, ?_,fun a => div_nonneg (hp a) (by norm_num),?_⟩
  · rwa [(Transport.switch_related place.σ place.d _).cap]
  · intro t
    unfold Slack.deficit
    rw [SixContacts.eval_index,he,exact_table]
  · intro s
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold fullRay
    ring

theorem place432 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack 246780231221331))) :
    ∃ z w, normSum z = normSum x ∧ Input z w := by
  obtain ⟨τ,b,hb⟩ := packet432.binding key432
  change Transport.mask τ b (retained 0 542951) = unpack 246780231221331 at hb
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap,(Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 0 542951) := by
    unfold y
    rwa [Transport.exact_switch_iff,hb,Transport.exact_switch_iff]
  obtain ⟨w,hw⟩ := orient hy ht
  refine ⟨_,w,?_,hw⟩
  unfold y
  rw [(Transport.switch_related place.σ place.d _).length,
    (Transport.switch_related τ b _).length,(Transport.switch_related σ d _).length]

variable {x : Fin 7 → V3} {w : Fin 12 → ℝ}

theorem Input.restrict (h : Input x w) (s : Fin 6 → ℤˣ) :
    1 - ‖∑ i, s i • merged x i‖ ^ 2 = 8 * ∑ a, w a * (shortRay a s : ℝ) := by
  have hs : (∑ i, splitSigns s i • x i) = ∑ i, s i • merged x i := by
    simp [splitSigns,merged,Fin.sum_univ_succ,Units.smul_def,smul_sub]
    abel
  rw [← hs]
  exact h.slack _

theorem Input.missing (h : Input x w) : 1 - ‖omitted x‖^2 = 8 * w 5 := by
  rw [← missing_word,row,h.slack]
  simp [unique_ray]

theorem Input.paid (h : Input x w) : 0 < w 5 := by
  have hm := ((Transport.exact_iff_strict h.cap _).mp h.pattern).2 39 (by decide +kernel)
  change 0 < 1 - ‖row x 39‖^2 at hm
  rw [missing_word,h.missing] at hm
  linarith

end

end QubitSettings.Seven.Census.Thirteen.Twin
