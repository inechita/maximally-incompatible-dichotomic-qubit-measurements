import QubitMeasurements.Seven.A4Budgets

/-!
# An integer rejection test for the relaxed chart

Separate overdrawn budgets before testing the squared gap. Strict
comparison is required twice. All subtraction after that test agrees
with ordinary subtraction. There is no trusted certificate decoder.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes


def budget := 3 * scale

def reject (A B t : ℕ) : Bool :=
  let u := budget - A
  let v := budget - B
  decide (budget < A) || decide (budget < B) ||
    (decide (u + v < t) && decide (4 * u * v < (t - u - v) ^ 2))

theorem gap_strict {u v t : ℕ} (h : u + v < t) (hd : 4 * u * v < (t - u - v) ^ 2) :
    4 * val u * val v < (val t - val u - val v) ^ 2 := by
  have hx : 4 * (u : ℝ) * v < ((t : ℝ) - u - v) ^ 2 := by
    have he : (4 : ℝ) * u * v < ((↑(t - u - v : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hd
    rwa [Nat.cast_sub (by omega : v ≤ t - u), Nat.cast_sub (by omega : u ≤ t)] at he
  have := scale_pos
  unfold val
  field_simp
  linarith only [hx]

theorem reject_sound {A B t : ℕ} {a b T : ℝ}
    (ha : a ≤ 3 - val A) (hb : b ≤ 3 - val B) (ht : val t ≤ T)
    (hr : reject A B t = true) : ¬ Pass a b T := by
  intro hp
  have he := pass_mono hp ha hb
  have h3 : val budget = 3 := by norm_num [val, budget, scale]
  have hl : A ≤ budget := val_le.mp (by rw [h3]; linarith [he.1])
  have hu : B ≤ budget := val_le.mp (by rw [h3]; linarith [he.2.1])
  have ea : val (budget - A) = 3 - val A := by rw [val_sub, h3, max_eq_left he.1]
  have eb : val (budget - B) = 3 - val B := by rw [val_sub, h3, max_eq_left he.2.1]
  simp only [reject, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ((h|h)|⟨h,hd⟩)
  · exact h.not_ge hl
  · exact h.not_ge hu
  rw [← ea, ← eb] at he
  have hh := lt_of_not_ge (mt val_le.mp h.not_ge)
  rw [val_add] at hh
  have hi := he.2.2.resolve_left (by linarith)
  have hj := pow_le_pow_left₀ (by linarith) (sub_le_sub (sub_le_sub ht (le_refl (val (budget - A)))) (le_refl (val (budget - B)))) 2
  exact (gap_strict h hd).not_ge (hj.trans hi)

def test (b : Box) : Bool :=
  weak b || decide ((bandA b).hi < b.p.lo) || decide ((bandB b).hi < (bandB b).lo) ||
    reject (cost6 b) (cost7 b) (pen b).lo

theorem test_sound (b : Box) (ht : test b = true) : Free b := by
  intro s i hd hp
  have h := shape hd
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (((ht|ht)|ht)|ht)
  · exact weak_sound b ht s i hd hp
  · exact ht.not_ge (val_le.mp (i.p.1.trans (hd.slope.2.trans (a_in h i).2)))
  · exact ht.not_ge (b_in h i).good
  · exact reject_sound (cost6_bound h i) (cost7_bound h i) (pen_in h i).1 ht hp

theorem root_fits {s : Parameters} (hd : s.Domain) : Fits root s := by
  have h := shape hd
  constructor
  · norm_num [root, In, val, scale]
    constructor <;> linarith [hd.pair.1, hd.pair.2]
  · exact lengths_in (hd.lengths _ (by simp))
  · norm_num [root, In, val, scale]
    constructor <;> linarith [h.p,h.pu]

theorem chart_free (h : Free root) (f d p : ℝ) : ¬ ChartOK f d p := by
  intro he
  exact h (chart f d p) (root_fits he.1) he.1 he.2

theorem exclude (h : Free root) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack 15036883175)) := by
  intro he
  obtain ⟨f,D,p,_,_,_,ok⟩ := optimizer_chart σ d hc ho he
  exact chart_free h f D p ok


end QubitSettings.Seven.Census.Thirteen.A4.Boxes
