import QubitMeasurements.Seven.TenObtuse

/-!
# Additional probes for the disjoint-block obstruction

A fifth block with strictly negative inner products supplies the common
probe after changing its sign. When only three such products are known,
the fourth block is orthogonal to those three and has its own inward
witness. A multiple of this fourth block then corrects the probe.

One edge may instead follow from a checked quadratic balance. Both
sides have two corners and four extra rows. The extra rows on the left
are tight and those on the right need only satisfy the cap.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Obtuse.More

open Slack (deficit)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V} {k w t a b c d z y r : ℕ}

def label (s : ℕ) : Fin 64 :=
  ⟨normalized s, by rw [normalized_eq]; exact Fin.isLt _⟩

theorem label_eq (s : ℕ) : label s = Transport.encode (row s) := Fin.ext (normalized_eq s)

/-- A mixed second difference recovers one signed pair of block sums. -/
theorem mixed (x : Fin 7 → V) (t : ℕ) (ha : r &&& a = 0) (hb : r &&& b = 0)
    (hd : (r ^^^ a) &&& b = 0) :
    deficit x (label (t ^^^ r)) + deficit x (label (t ^^^ r ^^^ a ^^^ b)) -
      deficit x (label (t ^^^ r ^^^ a)) - deficit x (label (t ^^^ r ^^^ b)) =
        -8 * ⟪block x t a, block x t b⟫ := by
  have e (s : ℕ) : deficit x (label s) = 1 - ‖vec x s‖ ^ 2 := by
    rw [label_eq,ContactRank.defect,vec]
  have hh := flip x t hd
  rw [← Nat.xor_assoc t r a] at hh
  rw [e,e,e,e,hh,flip x t ha,flip x t hb]
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_comm (block x t a) (block x t b)]
  ring

def both (k t a b r : ℕ) : Bool :=
  k.testBit (normalized (t ^^^ r)) && k.testBit (normalized (t ^^^ r ^^^ a ^^^ b))

theorem contact (he : Exact x (unpack k)) (s : ℕ) :
    k.testBit (normalized s) = true ↔ deficit x (label s) = 0 :=
  (mem (t := label s)).symm.trans (he _).symm

theorem zero_iff (hc : maxSignedSum x ≤ 1) (he : Exact x (unpack k))
    (h : edge k t a b r = true) :
    ⟪block x t a, block x t b⟫ = 0 ↔ both k t a b r = true := by
  simp only [edge,Bool.and_eq_true,beq_iff_eq,contact he] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hd⟩,hu⟩,hv⟩ := h
  have e := mixed x t ha hb hd
  rw [hu,hv,sub_zero,sub_zero] at e
  have hp := strict_of_cap hc he
  simp only [both,Bool.and_eq_true,contact he]
  rw [← add_eq_zero_iff_of_nonneg (hp _).1 (hp _).1,e]
  simp

def negEdge (k t a b r : ℕ) : Bool := edge k t a b r && !both k t a b r

theorem neg_sound (hc : maxSignedSum x ≤ 1) (he : Exact x (unpack k))
    (h : negEdge k t a b r = true) : ⟪block x t a, block x t b⟫ < 0 := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp h
  refine lt_of_le_of_ne (edge_sound hc (fun s hs => (he s).mpr hs) h1) (fun e => ?_)
  rw [(zero_iff hc he h1).mp e] at h2
  contradiction

def pad (w j : ℕ) : Side :=
  [0,1,2,3].map fun i : ℕ => (Fin.ofNat 64 (w >>> (119 + 6*(i+j))),0)

def trade (k w t a b : ℕ) : Bool :=
  (a &&& b == 0) && ((pad w 0).all fun u => k.testBit u.1.val) &&
    decide (Balance ((label t,0) :: (label (t ^^^ a ^^^ b),0) :: pad w 0)
      ((label (t ^^^ a),0) :: (label (t ^^^ b),0) :: pad w 4))

theorem trade_sound (hc : maxSignedSum x ≤ 1) (he : Exact x (unpack k))
    (h : trade k w t a b = true) : ⟪block x t a, block x t b⟫ ≤ 0 := by
  simp only [trade,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hp⟩,hb⟩ := h
  have f := strict_of_cap hc he
  have hz := (total_zero_iff f (pad w 0)).mpr (fun p h' => mem.mpr (hp p h'))
  have hn := total_nonneg (fun i => (f i).1) (pad w 4)
  have eq := hb.eq 1 (fun i j => inner ℝ (x i) (x j))
  rw [← deficit_form x] at eq
  have hm := mixed x t (r := 0) (a := a) (b := b) (by simp) (by simp) (by simpa using hd)
  simp only [Nat.xor_zero] at hm
  have pair (u v : Fin 64) (l : Side) :
      total (deficit x) ((u,0)::(v,0)::l) =
        deficit x u + (deficit x v + total (deficit x) l) := by simp [total]
  rw [pair,pair] at eq
  linarith only [hz,hn,eq,hm]

/-- A common projection for the first three, and an orthogonal fourth. -/
theorem augment {u v p q j : V}
    (huv : ⟪u,v⟫ ≤ 0) (hup : ⟪u,p⟫ ≤ 0) (hvp : ⟪v,p⟫ ≤ 0)
    (hu : ⟪u,j⟫ < 0) (hv : ⟪v,j⟫ < 0) (hp : ⟪p,j⟫ < 0) (hq : q ≠ 0)
    (huq : ⟪u,q⟫ = 0) (hvq : ⟪v,q⟫ = 0) (hpq : ⟪p,q⟫ = 0) : False := by
  have hn : ⟪q,q⟫ ≠ 0 := fun h => hq (inner_self_eq_zero.mp h)
  let m := (1 + ⟪q,j⟫) / ⟪q,q⟫
  have hm : m * ⟪q,q⟫ = 1 + ⟪q,j⟫ := div_mul_cancel₀ _ hn
  refine impossible (y := m • q - j) ?_ ?_ ?_ ?_ huv hup huq.le hvp hvq.le hpq.le
  · simpa [inner_sub_right,real_inner_smul_right,huq] using hu
  · simpa [inner_sub_right,real_inner_smul_right,hvq] using hv
  · simpa [inner_sub_right,real_inner_smul_right,hpq] using hp
  · rw [inner_sub_right,real_inner_smul_right,hm,add_sub_cancel_right]
    norm_num

theorem same_block (x : Fin 7 → V) (h : (t ^^^ y) &&& d = 0) :
    block x t d = block x y d := by
  unfold block
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (fun u : ℕ => u.testBit (6 - i.val)) h
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at e
  unfold row
  cases hd : d.testBit (6 - i.val) <;> cases ht : t.testBit (6 - i.val) <;>
    cases hy : y.testBit (6 - i.val) <;> simp [hd,ht,hy] at e ⊢

def digit (w i : ℕ) := (w >>> (7*i)) % 128

/-- Slots 0–6 encode the orientation, four blocks, the negative probe,
and the optional fourth witness (64 selects the strict fifth block).
Slots 7–16 certify the ten pair tests. A set bit 167 replaces the first
test with two four-word tails, stored at bit 119. -/
def test (k w t a b c d z y : ℕ) : Bool :=
  let row := digit w
  ((if w.testBit 167 then trade k w t a b else edge k t a b (row 7)) &&
    (edge k t a c (row 8) && edge k t b c (row 10))) &&
  (negEdge k t a z (row 13) && negEdge k t b z (row 14) && negEdge k t c z (row 15)) &&
  (edge k t a d (row 9) && edge k t b d (row 11) && edge k t c d (row 12)) &&
  (if y = 64 then negEdge k t d z (row 16) else
    (decide (y < 64) && k.testBit y && d != 0 && decide (d < 128) &&
      ((t ^^^ y) &&& d == 0)) &&
    (both k t a d (row 9) && both k t b d (row 11) && both k t c d (row 12)))

def checks (k w : ℕ) : Bool :=
  test k w (digit w 0) (digit w 1) (digit w 2) (digit w 3) (digit w 4) (digit w 5) (digit w 6)

theorem test_sound (h : test k w t a b c d z y = true) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (unpack k)) : normSum x ≤ R 6 := by
  by_contra! hg
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,hac,hbc⟩,⟨⟨haz,hbz⟩,hcz⟩⟩,⟨⟨had,hbd⟩,hcd⟩⟩,hf⟩ := h
  have ht (s) (hs : s ∈ unpack k) := (he s).mpr hs
  have hab : ⟪block x t a,block x t b⟫ ≤ 0 := by
    split at h1
    · exact trade_sound hc he h1
    · exact edge_sound hc ht h1
  have hu := neg_sound hc he haz
  have hv := neg_sound hc he hbz
  have hp := neg_sound hc he hcz
  split at hf
  · have hq := neg_sound hc he hf
    refine impossible (y := -block x t z) ?_ ?_ ?_ ?_ hab (edge_sound hc ht hac)
      (edge_sound hc ht had) (edge_sound hc ht hbc) (edge_sound hc ht hbd) (edge_sound hc ht hcd)
    · rwa [inner_neg_right,neg_pos]
    · rwa [inner_neg_right,neg_pos]
    · rwa [inner_neg_right,neg_pos]
    · rwa [inner_neg_right,neg_pos]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨hy,hm⟩,hn⟩,hd⟩,heq⟩,⟨⟨ha,hb⟩,hh⟩⟩ := hf
    have hp' := faces hc hg ht (t := ⟨y,hy⟩) hm ⟨d,hd⟩ hn
    have hq : block x t d ≠ 0 := by
      rw [same_block x heq]
      intro h
      change 0 < ⟪block x y d, Parallel.probe x ⟨y,hy⟩⟫ at hp'
      rw [h,inner_zero_left] at hp'
      exact lt_irrefl _ hp'
    exact augment hab (edge_sound hc ht hac) (edge_sound hc ht hbc) hu hv hp hq
      ((zero_iff hc he had).mpr ha) ((zero_iff hc he hbd).mpr hb)
      ((zero_iff hc he hcd).mpr hh)

theorem strict {k w : ℕ} (h : checks k w = true) {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) (he : Exact x (unpack k)) : normSum x < benchmark :=
  (test_sound h hc he).trans_lt six_lt_benchmark

end QubitSettings.Seven.Census.Deletion.Ten.Obtuse.More
