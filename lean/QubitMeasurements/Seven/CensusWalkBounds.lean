import QubitMeasurements.Seven.ChamberMapEndpoint

/-! Keep an exact contact set between a lower and upper set of sign words. A deletion consumes one unit of the upper cardinality budget. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

theorem mem {m : ℕ} {t : W} : t ∈ unpack m ↔ m.testBit t.val = true := by
  simp [unpack]

theorem sub {a b : ℕ} (h : a &&& b = a) : unpack a ⊆ unpack b := by
  intro t ht
  have e := congrArg (fun m : ℕ => m.testBit t.val) h
  simp only [Nat.testBit_and,mem.mp ht,Bool.true_and] at e
  exact mem.mpr e

theorem add_bit (a : ℕ) (t : W) :
    unpack (a ||| 2^t.val) = insert t (unpack a) := by
  ext u
  simp only [Finset.mem_insert,mem,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    decide_eq_true_eq,Fin.val_inj]
  tauto

theorem drop_bit {a : ℕ} {t : W} (ht : t ∈ unpack a) :
    unpack (a ^^^ 2^t.val) = (unpack a).erase t := by
  ext u
  by_cases h : u = t
  · subst u
    simp [mem,Nat.testBit_xor,mem.mp ht]
  · have hn : t.val ≠ u.val := fun e => h (Fin.ext e.symm)
    simp [mem,Nat.testBit_xor,hn,h]

structure Bounds (S : Finset W) (n lo hi : ℕ) : Prop where
  lower : unpack lo ⊆ S
  upper : S ⊆ unpack hi
  budget : (unpack hi).card ≤ S.card + n

variable {S : Finset W} {n lo hi : ℕ}

theorem Bounds.closed (h : Bounds S n lo hi) (hz : n = 0) : S = unpack hi :=
  Finset.eq_of_subset_of_card_le h.upper (by simpa [hz] using h.budget)

theorem Bounds.keep (h : Bounds S n lo hi) {t : W} (ht : t ∈ S) :
    Bounds S n (lo ||| 2^t.val) hi := by
  exact ⟨by rw [add_bit]; exact Finset.insert_subset ht h.lower,h.upper,h.budget⟩

theorem Bounds.drop (h : Bounds S n lo hi) {t : W} (ht : t ∉ S) (ha : t ∈ unpack hi) :
    Bounds S (n-1) lo (hi ^^^ 2^t.val) := by
  refine ⟨h.lower,?_,?_⟩
  · rw [drop_bit ha]
    exact fun u hu => Finset.mem_erase.mpr ⟨fun e => ht (e ▸ hu),h.upper hu⟩
  · rw [drop_bit ha,Finset.card_erase_of_mem ha]
    have := h.budget
    omega

theorem begin_bounds {a : Fin 11} (hs : S ⊆ (template a).toFinset)
    (hc : 22 ≤ S.card + n) : Bounds S n 0 (pack (template a)) := by
  refine ⟨by simp [unpack],by rwa [unpack_pack],?_⟩
  rw [unpack_pack]
  exact (List.toFinset_card_le (template a)).trans ((Interpolation.template_size a).le.trans hc)

end QubitSettings.Seven.Census.Deletion
