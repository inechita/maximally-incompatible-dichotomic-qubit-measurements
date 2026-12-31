import QubitMeasurements.Seven.OmitRefineStep

/-! Fourteen rational variance steps give a terminal contradiction at the closed endpoint. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

set_option maxHeartbeats 6000000 in
theorem Zone.cut {x : Fin 7 → V3} (h : Zone x) : cutoff < D x := by
  by_contra! hd
  have w0 := h.window
  have w1 := w0.refine h hd (337298/100000) (55063/10000000) (5247047/100000000) (4700/100) (26667/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w2 := w1.refine h hd (337298/100000) (41134/10000000) (4535086/100000000) (4623/100) (25660/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w3 := w2.refine h hd (326723/100000) (36274/10000000) (4258756/100000000) (4454/100) (25269/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w4 := w3.refine h hd (304157/100000) (31630/10000000) (3976808/100000000) (4291/100) (24871/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w5 := w4.refine h hd (283225/100000) (27315/10000000) (3695606/100000000) (4137/100) (24473/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w6 := w5.refine h hd (264198/100000) (23378/10000000) (3418918/100000000) (3994/100) (24082/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w7 := w6.refine h hd (247180/100000) (19840/10000000) (3149604/100000000) (3861/100) (23701/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w8 := w7.refine h hd (231911/100000) (16656/10000000) (2885828/100000000) (3738/100) (23328/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w9 := w8.refine h hd (218269/100000) (13788/10000000) (2625643/100000000) (3621/100) (22960/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w10 := w9.refine h hd (205718/100000) (11143/10000000) (2360403/100000000) (3509/100) (22585/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w11 := w10.refine h hd (194091/100000) (8662/10000000) (2081106/100000000) (3395/100) (22190/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w12 := w11.refine h hd (182645/100000) (6211/10000000) (1762243/100000000) (3273/100) (21739/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w13 := w12.refine h hd (170830/100000) (3642/10000000) (1349445/100000000) (3123/100) (21155/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  have w14 := w13.refine h hd (156915/100000) (585/10000000) (540833/100000000) (2859/100) (20011/100000)
    (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff]) (by norm_num [cutoff])
    (by constructor <;> norm_num)
  exact w14.stop h hd (134058/100000) (by norm_num) (by norm_num [cutoff]) (by norm_num [cutoff])

theorem closed_end {x : Fin 7 → V3} (h : Omissions.Input x) (hd : D x ≤ 7/10000) :
    normSum x < benchmark := by
  by_contra! hs
  have z : Zone x := ⟨h,hs,hd.trans (by norm_num)⟩
  exact z.cut.not_ge hd

end

end QubitSettings.Seven.Census.Thirteen.Omissions
