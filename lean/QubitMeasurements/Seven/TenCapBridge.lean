import QubitMeasurements.Seven.TenCapAnalysis

/-! The common charge is the entire slack at row 39, including both nonnegative contributions. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen
open Thirteen.A4
open Thirteen.Twin (long short)
open Thirteen.SixContacts (Form Place ray)

local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {S : Finset (Fin 64)}

theorem local_geometry {x : Fin 7 → V3} {k : ℝ}
    (hc : maxSignedSum x ≤ 1) (he : Paired.Rows x S) (hk : 0 < k)
    (hm : 1 - ‖omitted x‖ ^ 2 = 8 * k) :
    Geometry x k := by
  apply Paired.derive_geometry hc he hk _ hm
  have hh := Paired.corners he
  have hf := flip_inner hh.1 hh.2.2.1
  have hg := flip_inner hh.2.1 hh.2.2.2.1
  have hb := flip_inner hh.2.1 hh.2.2.2.2
  have hr := hm
  have he : omitted x = center x + x 3 - (2 : ℝ) • x 1 := by
    unfold omitted center
    rw [two_smul]
    abel
  rw [he,norm_sub_sq_real,hh.1,norm_smul,mul_pow,real_inner_smul_right,
    real_inner_comm (x 1),inner_add_right] at hr
  norm_num at hr
  rw [inner_add_right] at hf
  rw [inner_sub_right] at hg hb
  rw [inner_sub_left]
  linarith


theorem priced {n : ℕ} (q : Fin n → (Fin 7 → ℤˣ) → ℤ)
    (A : Fin n → Form 7 × Bool) (B : Fin n → Form 6 × Bool) (x : Fin 7 → V3) (w : Fin n → ℝ)
    (hc : maxSignedSum x ≤ 1) (he : Paired.Rows x S)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖ ^ 2 = 8 * ∑ i, w i * (q i s : ℝ))
    (hq : ∀ i, q i (Slack.word 39) = 0 ∨ q i (Slack.word 39) = 1)
    (ha : ∀ i, Paired.Fits (attach 3 0 (long 5) (q i (Slack.word 39)) (A i)) (q i))
    (hb : ∀ i, Paired.Fits (attach 1 0 (short 5) (q i (Slack.word 39)) (B i))
      (fun s => q i (splitSigns s)))
    (ho : normSum x = R 7) : False := by
  let m := fun i => q i (Slack.word 39)
  let k := ∑ i, w i * (m i : ℝ)
  have hm : 1 - ‖omitted x‖ ^ 2 = 8 * k := by
    rw [← missing_word,A4.row]
    exact hs _
  have hk : 0 < k := by
    have ht := ((Transport.exact_iff_strict hc _).mp he.pattern).2 39 he.motif.missing
    change 0 < 1 - ‖A4.row x 39‖ ^ 2 at ht
    rw [missing_word,hm] at ht
    linarith
  refine reject_equality hc he (local_geometry hc he hk hm) ?_ ?_ ho
  · intro u hu
    simpa only [Nat.cast_ofNat,Twin.allowance,originalBudget,k] using
      paid_frame hu 3 0 (long 5) m A q w ha hq hw hs
  · intro v hv
    have hh (s : Fin 6 → ℤˣ) :
        1 - ‖∑ i, s i • merged x i‖ ^ 2 = 8 * ∑ i, w i * (q i (splitSigns s) : ℝ) := by
      have h : (∑ i, splitSigns s i • x i) = ∑ i, s i • merged x i := by
        simp [splitSigns,merged,Fin.sum_univ_succ,Units.smul_def,smul_sub]
        abel
      rw [← h]
      exact hs _
    simpa only [Nat.cast_one,div_one,Twin.allowance,budget,k] using
      paid_frame hv 1 0 (short 5) m B (fun i s => q i (splitSigns s)) w hb hq hw hh

theorem capped_compare {k m n : ℕ} {a : Fin 11}
    (f : Thirteen.Family n a m) (key p : Place) (s : Finset (Fin 64))
    (A : Fin n → Form 7 × Bool) (B : Fin n → Form 6 × Bool)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k)
    (hp : ∀ t : Fin 64, SixContacts.index p (Slack.word t) ∈ Interpolation.retained a m ↔ t ∈ s)
    (hm : Paired.Pattern s)
    (hq : ∀ i, ray f p i (Slack.word 39) = 0 ∨ ray f p i (Slack.word 39) = 1)
    (ha : ∀ i, Paired.Fits (attach 3 0 (long 5) (ray f p i (Slack.word 39)) (A i)) (ray f p i))
    (hb : ∀ i, Paired.Fits (attach 1 0 (short 5) (ray f p i (Slack.word 39)) (B i))
      (fun t => ray f p i (splitSigns t))) :
    Nine.Canonical (· < R 7) k := by
  intro x hc he
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) ?_
  intro ho
  rw [← hk] at he
  let y := Transport.switch key.σ key.d x
  let z := Transport.switch p.σ p.d y
  have h := Transport.switch_related key.σ key.d x
  have hy : Transport.Exact y (Interpolation.retained a m) :=
    (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  have hz : Paired.Rows z s := by
    refine ⟨?_,hm⟩
    intro t
    unfold Slack.deficit z
    rw [SixContacts.eval_index,hy,hp]
  obtain ⟨c,hc',hs⟩ := SixContacts.on_face f p (x := y) (h.cap.trans_le hc)
    (fun t ht => (hy t).mpr ht)
  have cap : maxSignedSum z ≤ 1 :=
    (Transport.switch_related p.σ p.d y).cap.trans_le (h.cap.trans_le hc)
  refine priced (ray f p) A B z (fun i => c i / 8) cap hz
    (fun i => div_nonneg (hc' i) (by norm_num)) ?_ hq ha hb
    ((Transport.switch_related p.σ p.d y).length.trans (h.length.trans ho))
  intro t
  unfold z
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end QubitSettings.Seven.Census.Deletion.Ten.Capped
