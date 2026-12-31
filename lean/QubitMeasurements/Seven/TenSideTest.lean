import QubitMeasurements.Seven.TenCapTest

/-! The one-sided projection is squared only after taking its positive part. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

open Thirteen.A4 Thirteen.A4.Boxes
open Capped (bare6 bare7 geom6_bound geom7_bound)

noncomputable def firstTerm (s : Parameters) :=
  (s.g + s.d) * (1 - 2 * s.k / (s.g * s.d))
noncomputable def secondTerm (s : Parameters) :=
  charge s.k s.b + charge s.k s.d

/-- The last two rejections are needed only where the bare budgets pass.
The signs refer to the means, never the actual marked lengths. -/
def Safe (s : Parameters) : Prop :=
  Pass (bare6 s) (bare7 s) s.T →
    0 ≤ firstTerm s + charge s.k s.mean ∧
    0 ≤ secondTerm s + charge s.k s.mean ∧
    ¬ Pass (bare6 s - 2 * s.k) (bare7 s) s.T ∧
    ¬ Pass s.bound6 (bare7 s - 2 * s.k / 7) s.T

def Clear (b : Box) : Prop :=
  ∀ s : Parameters, Thirteen.A4.Boxes.Fits b s → s.Domain → Safe s

variable {s : Parameters} {b : Box}

theorem weak_clear (b : Box) (hb : weak b = true) : Clear b := by
  intro s h hd _
  exfalso
  simp only [weak, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with e|e
  · have h1 := hd.lengths s.b (by simp)
    have hp := hd.slope.2
    have hf : s.f ≤ s.p := h.f.2.trans ((val_le.mpr e).trans h.p.1)
    unfold Parameters.f at hf
    linarith
  · have hr := h.p.mul (rad_in h hd)
    have hg := h.d.mul (h.f.add (h.d.mul h.p))
    exact e.not_ge (val_le.mp (hr.1.trans (hd.weak.trans hg.2)))

def reducedTest (b : Box) : Bool :=
  weak b || decide ((bandA b).hi < b.p.lo) || decide ((bandB b).hi < (bandB b).lo) ||
    reject (geom6 b).lo (geom7 b).lo (pen b).lo ||
    ((decide ((ratio (times 2 (bandK b)) (bandM b)).hi ≤ (y6 b).lo + (bandM b).lo) &&
      decide ((ratio (times 2 (bandK b)) (bandM b)).hi ≤ (y7 b).lo + (bandM b).lo)) &&
      (reject ((geom6 b).lo + 2 * (bandK b).lo) (geom7 b).lo (pen b).lo &&
        reject (cost6 b) ((geom7 b).lo + (2 * (bandK b).lo) / 7) (pen b).lo))

theorem mean_sign (h : Shape s) (i : Fits b s) {z : ℝ} {y : Band} (hz : In z y)
    (hpos : (ratio (times 2 (bandK b)) (bandM b)).hi ≤ y.lo + (bandM b).lo) :
    0 ≤ z + charge s.k s.mean := by
  have hm := mean_in h i
  have hp := (s.mean_box h.hd).1
  have hv := ((k_in h i).twice.div hm (by linarith [tick])).2.trans (val_le.mpr hpos)
  rw [val_add] at hv
  unfold charge
  linarith only [hv,hz.1,hm.1]

theorem test_clear (b : Box) (ht : reducedTest b = true) : Clear b := by
  intro s i hd hp
  have h := shape hd
  simp only [reducedTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ((((ht|ht)|ht)|ht)|⟨⟨ha,hb⟩,hu,hv⟩)
  · exact weak_clear b ht s i hd hp
  · exact (ht.not_ge (val_le.mp (i.p.1.trans (hd.slope.2.trans (a_in h i).2)))).elim
  · exact (ht.not_ge (b_in h i).good).elim
  · exact (reject_sound (geom6_bound h i) (geom7_bound h i) (pen_in h i).1 ht hp).elim
  refine ⟨mean_sign h i (six_in h i) ha,mean_sign h i (seven_in h i) hb,?_,?_⟩
  · refine reject_sound ?_ (geom7_bound h i) (pen_in h i).1 hu
    rw [val_add,val_mul]
    norm_num
    linarith only [geom6_bound h i,(k_in h i).1]
  · refine reject_sound (cost6_bound h i) ?_ (pen_in h i).1 hv
    have hm : val (2 * (bandK b).lo / 7) ≤ 2 * s.k / 7 := by
      simpa only [per,times,Nat.cast_ofNat] using ((k_in h i).twice.per 7 (by decide)).1
    rw [val_add]
    linarith only [geom7_bound h i,hm]

theorem combine (b : Box) (i : Axis) (hl : Clear (changeBand b lower i))
    (hr : Clear (changeBand b upper i)) : Clear b := by
  intro s h
  cases i with
  | f =>
    rcases covers h.f with e|e
    · exact hl s ⟨e,h.d,h.p⟩
    · exact hr s ⟨e,h.d,h.p⟩
  | d =>
    rcases covers h.d with e|e
    · exact hl s ⟨h.f,e,h.p⟩
    · exact hr s ⟨h.f,e,h.p⟩
  | p =>
    rcases covers h.p with e|e
    · exact hl s ⟨h.f,h.d,e⟩
    · exact hr s ⟨h.f,h.d,e⟩

theorem clear_run {check : Box → Bool} (hc : ∀ b, check b = true → Clear b)
    (b : Box) (e : Plan) (h : run check b e = true) : Clear b := by
  induction e generalizing b with
  | leaf => exact hc b h
  | missing => contradiction
  | fork i l r ih jh =>
    rw [run, Bool.and_eq_true] at h
    exact combine b i (ih _ h.1) (jh _ h.2)

theorem certify (b : Box) (depth data : ℕ)
    (he : run reducedTest b (decode depth data) = true) : Clear b :=
  clear_run test_clear b _ he

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
