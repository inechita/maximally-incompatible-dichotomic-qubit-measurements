import QubitMeasurements.Seven.PositiveTest

/-!
# Joining disjoint ordered blocks of positive records

Each block carries its size and a half-open interval of keys. Keeping the
boundaries in the statement lets us append checked blocks without reducing
the earlier tests or deciding a quadratic number of comparisons.
-/

namespace QubitSettings.Seven.Census.Positive

def Valid (rs : List Record) (n lo hi : ℕ) : Prop :=
  rs.all Record.check = true ∧ rs.length = n ∧
  (rs.map Record.key).IsChain (· < ·) ∧
  ∀ k ∈ rs.map Record.key, lo ≤ k ∧ k < hi

instance (rs : List Record) (n lo hi : ℕ) : Decidable (Valid rs n lo hi) := by
  unfold Valid
  infer_instance

theorem Valid.append {xs ys : List Record} {l m r n p : ℕ}
    (hx : Valid xs n l m) (hy : Valid ys p m r) (hl : l ≤ m) (hr : m ≤ r) :
    Valid (xs ++ ys) (n + p) l r := by
  obtain ⟨ax, nx, sx, bx⟩ := hx
  obtain ⟨ay, ny, sy, by'⟩ := hy
  rw [Valid, List.map_append, List.all_append, List.length_append, nx, ny,
    ax, ay, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨rfl, rfl, ⟨List.isChain_iff_pairwise.mp sx, List.isChain_iff_pairwise.mp sy,
    fun i hi j hj => lt_of_lt_of_le (bx i hi).2 (by' j hj).1⟩, ?_⟩
  intro k hk
  rcases List.mem_append.mp hk with h | h
  · exact ⟨(bx k h).1, (bx k h).2.trans_le hr⟩
  · exact ⟨hl.trans (by' k h).1, (by' k h).2⟩

end QubitSettings.Seven.Census.Positive
