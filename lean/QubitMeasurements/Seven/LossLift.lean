import QubitMeasurements.Seven.LossPay

/-! The integer scale is absorbed in the nonnegative weights. The signed
mask transport acts on the whole set of maximizing sign pairs. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}

variable {A : Data N} {r : Fin n → Fin N} {B : Data n}
variable {a : Fin 11} {m : ℕ} {f : Family n a m}

def Start (B : Data n) (A : Data N) (r : Fin n → Fin N) : Prop :=
  (∀ i, A.mass (r i) = 60 * B.mass i) ∧
  ∀ i j k, A.form (r i) j k = 60 * B.form i j k

instance (B : Data n) (A : Data N) (r : Fin n → Fin N) :
    Decidable (Start B A r) := by unfold Start; infer_instance

theorem start (hs : Start B A r) (h : Expansion B x w) :
    Expansion (select A r) x (fun i => w i / 60) := by
  constructor
  · intro i
    exact div_nonneg (h.pos i) (by norm_num)
  · intro i j
    simp [select,hs.2,h.diagonal]
  · have he : NineGroups.total (select A r) (fun i => w i / 60) = NineGroups.total B w := by
      unfold NineGroups.total
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [select,Function.comp_apply,hs.1,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [he]
    exact h.trace
  · intro j k hjk
    rw [h.offdiag hjk]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [select,Function.comp_apply,hs.2,Int.cast_mul,Int.cast_ofNat]
    ring

theorem bound (hr : Reads B f) (hs : Start B A r) (hp : Payable A) (proof : Proves A r)
    {k : ℕ} (key : Place) (hk : Transport.mask key.σ key.d (retained a m) = unpack k)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < benchmark := by
  let y := Transport.switch key.σ key.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related key.σ key.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (retained a m) := by
    unfold y
    rwa [Transport.exact_switch_iff,hk,Transport.exact_switch_iff]
  obtain ⟨w,hw⟩ := hr.expand ((h₁.cap.trans h₂.cap).trans_le hc) hy
  exact (h₁.length.trans h₂.length).symm.trans_lt (proof hp (start hs hw))

end

end QubitSettings.Seven.Census.Thirteen.Loss
