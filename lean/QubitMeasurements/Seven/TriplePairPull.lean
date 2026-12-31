import QubitMeasurements.Seven.TriplePairData

/-! Exact transport of both ten-ray lists into the consecutive-contact order. The unused slot is fixed separately for each list. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

def bring538 (x : Fin 7 → V3) :=
  Transport.switch place538.σ place538.d
    (Transport.switch key538.σ key538.d (Transport.switch σ d x))

theorem identify538 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1125927020142647))) :
    normSum (bring538 σ d x) = normSum x ∧
    maxSignedSum (bring538 σ d x) ≤ 1 ∧ Transport.Exact (bring538 σ d x) words538 := by
  unfold bring538
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place538.σ place538.d _).length,
      (Transport.switch_related key538.σ key538.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place538.σ place538.d _).cap,
      (Transport.switch_related key538.σ key538.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor538,Transport.exact_switch_iff,binding538,
      Transport.exact_switch_iff]

theorem expand538 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1125927020142647))) :
    ∃ w, Expansion (bring538 σ d x) w ∧ w 10 = 0 := by
  let y := Transport.switch key538.σ key538.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related key538.σ key538.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 608869) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding538,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0538.family place538 hy
    (fun t h => (ht t).mpr h)
  have ht0 := ((identify538 σ d hc he).2.2 0).mpr (by decide +kernel)
  have ha : Slack.word 0 = 1 := by decide +kernel
  simp only [Slack.deficit,ha,Pi.one_apply,one_smul,sub_eq_zero] at ht0
  refine ⟨push slot538 (fun a => c a / 8),place_expansion _ _ _ fit538
    ht0.symm (fun a => div_nonneg (hp a) (by norm_num)) ?_,?_⟩
  · intro s
    change 1 - ‖∑ i, s i • Transport.switch place538.σ place538.d y i‖^2 = _
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rows538
    ring
  · have hn : ∀ j, slot538 j ≠ 10 := by decide +kernel
    exact Finset.sum_eq_zero fun j _ => if_neg (hn j)

def bring675 (x : Fin 7 → V3) :=
  Transport.switch place675.σ place675.d
    (Transport.switch key675.σ key675.d (Transport.switch σ d x))

theorem identify675 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18014422140199655))) :
    normSum (bring675 σ d x) = normSum x ∧
    maxSignedSum (bring675 σ d x) ≤ 1 ∧ Transport.Exact (bring675 σ d x) words675 := by
  unfold bring675
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place675.σ place675.d _).length,
      (Transport.switch_related key675.σ key675.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place675.σ place675.d _).cap,
      (Transport.switch_related key675.σ key675.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor675,Transport.exact_switch_iff,binding675,
      Transport.exact_switch_iff]

theorem expand675 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18014422140199655))) :
    ∃ w, Expansion (bring675 σ d x) w ∧ w 6 = 0 := by
  let y := Transport.switch key675.σ key675.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related key675.σ key675.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 607819) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding675,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0675.family place675 hy
    (fun t h => (ht t).mpr h)
  have ht0 := ((identify675 σ d hc he).2.2 0).mpr (by decide +kernel)
  have ha : Slack.word 0 = 1 := by decide +kernel
  simp only [Slack.deficit,ha,Pi.one_apply,one_smul,sub_eq_zero] at ht0
  refine ⟨push slot675 (fun a => c a / 8),place_expansion _ _ _ fit675
    ht0.symm (fun a => div_nonneg (hp a) (by norm_num)) ?_,?_⟩
  · intro s
    change 1 - ‖∑ i, s i • Transport.switch place675.σ place675.d y i‖^2 = _
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rows675
    ring
  · have hn : ∀ j, slot675 j ≠ 6 := by decide +kernel
    exact Finset.sum_eq_zero fun j _ => if_neg (hn j)

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
