import QubitMeasurements.Seven.TenA4Transfer
import QubitMeasurements.Seven.TenA4Frame

/-! From the native chamber rays and exact row placement to strict exclusion. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4
open Thirteen.Twin (image long short compare_image)
open Thirteen.SixContacts (Place Form ray)

noncomputable section

variable {S : Finset (Fin 64)}

/-- The missing row is charged by exactly one generator in the cone. -/
theorem priced {n : ℕ} (q : Fin n → (Fin 7 → ℤˣ) → ℤ) (b : Fin n)
    (A : Fin n → Form 7) (B : Fin n → Form 6) (x : Fin 7 → V3) (w : Fin n → ℝ)
    (hc : maxSignedSum x ≤ 1) (he : Rows x S)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖ ^ 2 = 8 * ∑ i, w i * (q i s : ℝ))
    (hq : ∀ i, q i (Slack.word 39) = if i = b then 1 else 0)
    (ha : ∀ i, Fits (A i) (q i)) (ha' : A b = ⟨1,[(1,long 5)]⟩)
    (hb : ∀ i, Fits (B i) (fun s => q i (splitSigns s))) (hb' : B b = ⟨1,[(1,short 5)]⟩) :
    Input x S (w b) := by
  have hm : 1 - ‖omitted x‖ ^ 2 = 8 * w b := by
    rw [← missing_word,A4.row,hs]
    simp [hq]
  refine ⟨hc,he,?_,hm,?_,?_⟩
  · have ht := ((Transport.exact_iff_strict hc _).mp he.pattern).2 39 he.motif.missing
    change 0 < 1 - ‖A4.row x 39‖ ^ 2 at ht
    rw [missing_word,hm] at ht
    linarith
  · intro u hu
    exact frame_bound hu A q w ha hw hs b (long 5) ha'
  · intro v hv
    refine frame_bound hv B (fun i s => q i (splitSigns s)) w hb hw ?_ b (short 5) hb'
    intro s
    have h : (∑ i, splitSigns s i • x i) = ∑ i, s i • merged x i := by
      simp [splitSigns,merged,Fin.sum_univ_succ,Units.smul_def,smul_sub]
      abel
    rw [← h]
    exact hs _

/-- Both coordinate changes are made on actual tuples. Only the equality
case uses the two active normals to infer stationarity. -/
theorem paired_compare {k m n : ℕ} {a : Fin 11}
    (f : Thirteen.Family n a m) (key p : Place) (s : Finset (Fin 64)) (b : Fin n)
    (A : Fin n → Form 7) (B : Fin n → Form 6)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k)
    (hp : ∀ t : Fin 64, SixContacts.index p (Slack.word t) ∈ Interpolation.retained a m ↔ t ∈ s)
    (hm : Pattern s)
    (hq : ∀ i, ray f p i (Slack.word 39) = if i = b then 1 else 0)
    (ha : ∀ i, Fits (A i) (ray f p i)) (ha' : A b = ⟨1,[(1,long 5)]⟩)
    (hb : ∀ i, Fits (B i) (fun t => ray f p i (splitSigns t))) (hb' : B b = ⟨1,[(1,short 5)]⟩) :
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
  have hz : Rows z s := by
    refine ⟨?_,hm⟩
    intro t
    unfold Slack.deficit z
    rw [SixContacts.eval_index,hy,hp]
  obtain ⟨c,hc',hs⟩ := SixContacts.on_face f p (h.cap.trans_le hc)
    (fun t ht => (hy t).mpr ht)
  have cap : maxSignedSum z ≤ 1 :=
    (Transport.switch_related p.σ p.d y).cap.trans_le (h.cap.trans_le hc)
  have hin : Input z s (c b / 8) := by
    refine priced (ray f p) b A B z (fun i => c i / 8) cap hz
      (fun i => div_nonneg (hc' i) (by norm_num)) ?_ hq ha ha' hb hb'
    intro t
    unfold z y
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact hin.exclude ((Transport.switch_related p.σ p.d y).length.trans (h.length.trans ho))

end

end QubitSettings.Seven.Census.Deletion.Ten.Paired
