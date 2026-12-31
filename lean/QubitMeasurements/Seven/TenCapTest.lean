import QubitMeasurements.Seven.TenA4Bridge

/-! Capped A4 projection payments. The original chart is used when neither endpoint is capped. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen.A4 Thirteen.A4.Boxes

noncomputable def bare6 (s : Parameters) :=
  3 - (s.g ^ 2 + s.d ^ 2 + 4 * s.mean ^ 2) - 2 / 3 * (benchmark - s.delta) ^ 2

noncomputable def bare7 (s : Parameters) :=
  3 - (s.a ^ 2 + s.b ^ 2 + s.d ^ 2 + 4 * s.mean ^ 2) - 2 / 3 * benchmark ^ 2

def Auxiliary (s : Parameters) : Prop :=
  Pass (bare6 s - 2 * s.k) (bare7 s) s.T ∨
  Pass s.bound6 (bare7 s - 2 * s.k / 3) s.T

def Clear (b : Box) : Prop :=
  ∀ s : Parameters, Thirteen.A4.Boxes.Fits b s → s.Domain → ¬ Auxiliary s

variable {s : Parameters} {b : Box}


theorem geom6_bound (h : Shape s) (i : Fits b s) :
    bare6 s ≤ 3 - val (geom6 b).lo := by
  have hg := g_in h i
  have hL := ref_in.sub (delta_in h i) (by
    unfold Parameters.delta
    linarith [h.hd.pair.2,h.hd.contrast,benchmark_lower])
  have hc := hL.per 6 (by decide)
  have he := ((((hL.square.smul 5).per 6 (by decide)).add (hg.dev hc)).add
    (i.d.dev hc)).add (((hg.add i.d).dev (hL.per 3 (by decide))).quarter)
  have hb := he.1
  change val (geom6 b).lo ≤ _ at hb
  norm_num only [Nat.cast_ofNat] at hb
  unfold bare6
  apply le_trans _ (sub_le_sub_left hb 3)
  unfold Parameters.mean Parameters.delta
  exact le_of_eq (by ring)

theorem geom7_bound (h : Shape s) (i : Fits b s) :
    bare7 s ≤ 3 - val (geom7 b).lo := by
  have hc := (ref_in.twice.per 7 (by decide))
  have he := (((((ref_in.square.smul 17).per 21 (by decide)).add
    (i.f.dev hc).half).add (gap_in h i).square.half).add
    (i.d.dev (ref_in.per 7 (by decide)))).add
    (((i.f.add i.d).dev ((ref_in.smul 3).per 7 (by decide))).quarter)
  have hb := he.1
  change val (geom7 b).lo ≤ _ at hb
  norm_num only [Nat.cast_ofNat] at hb
  unfold bare7
  apply le_trans _ (sub_le_sub_left hb 3)
  unfold Parameters.mean Parameters.f gap
  exact le_of_eq (by ring)

theorem weak_clear (b : Box) (hb : weak b = true) : Clear b := by
  intro s h hd _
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
    (reject ((geom6 b).lo + 2 * (bandK b).lo) (geom7 b).lo (pen b).lo &&
      reject (cost6 b) ((geom7 b).lo + (2 * (bandK b).lo) / 3) (pen b).lo)

theorem test_clear (b : Box) (ht : reducedTest b = true) : Clear b := by
  intro s i hd hp
  have h := shape hd
  simp only [reducedTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with (((ht|ht)|ht)|⟨hu,hv⟩)
  · exact weak_clear b ht s i hd hp
  · exact ht.not_ge (val_le.mp (i.p.1.trans (hd.slope.2.trans (a_in h i).2)))
  · exact ht.not_ge (b_in h i).good
  rcases hp with hp|hp
  · refine reject_sound ?_ (geom7_bound h i) (pen_in h i).1 hu hp
    rw [val_add,val_mul]
    norm_num
    linarith only [geom6_bound h i,(k_in h i).1]
  · refine reject_sound (cost6_bound h i) ?_ (pen_in h i).1 hv hp
    have hm : val (2 * (bandK b).lo / 3) ≤ 2 * s.k / 3 := by
      simpa only [per,times,Nat.cast_ofNat] using ((k_in h i).twice.per 3 (by decide)).1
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

end QubitSettings.Seven.Census.Deletion.Ten.Capped
