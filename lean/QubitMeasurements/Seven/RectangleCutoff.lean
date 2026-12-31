import QubitMeasurements.Seven.RectangleHinge

/-! Explicit thresholds for a signed pair. The first comparison needs no lower bound on the path cost. A small positive charge extends the second comparison. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem sqrt_lower : 173205/100000 ≤ Real.sqrt 3 := by
  nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem Input.cutoff (h : Input x w)
    (hf : pairSum x ≤ 12987/12500*gap x) : normSum x < benchmark := by
  refine h.cleared (.inr (.inr ⟨487/12500,by norm_num,by linarith only [hf],?_⟩))
  unfold benchmark
  linarith only [sqrt_lower,h.path_pos,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem Input.charged_cutoff (h : Input x w)
    (hf : pairSum x ≤ 1039/1000*gap x) (hp : 1/50000 ≤ pathCharge w) :
    normSum x < benchmark := by
  refine h.cleared (.inr (.inr ⟨39/1000,by norm_num,by linarith only [hf],?_⟩))
  unfold benchmark
  linarith only [sqrt_lower,hp,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem switch_scale (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3)
    (a : ℝ) : Transport.switch σ d (fun i => a • x i) =
      fun i => a • Transport.switch σ d x i := by
  funext i
  simp only [Transport.switch,Units.smul_def,smul_comm (d i : ℤ)]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem cutoff59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (hf : pairSum (bring σ d x) ≤ 12987/12500*gap (bring σ d x)) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,w,h⟩ := identify59 σ d hc he
  have ht := hn.symm.trans_lt (h.cutoff hf)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

theorem cutoff_ratio59 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (hf : pairSum (bring σ d x) ≤ 12987/12500*gap (bring σ d x)) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hn,w,h⟩ := homogeneous59 σ d hx he
  have hb : bring σ d (normalize x) = fun i => (maxSignedSum x)⁻¹ • bring σ d x i := by
    unfold bring normalize
    rw [switch_scale,switch_scale,switch_scale]
  have hs : pairSum (bring σ d (normalize x)) ≤ 12987/12500*gap (bring σ d (normalize x)) := by
    rw [hb]
    unfold pairSum gap at hf ⊢
    simp only [← smul_sub,norm_smul]
    linarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg (maxSignedSum x)⁻¹)]
  have ht := hn.symm.trans_lt (h.cutoff hs)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
