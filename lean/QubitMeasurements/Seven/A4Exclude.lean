import QubitMeasurements.Seven.A4Stitch1

/-!
# The thirteen-contact address (13,6) cannot maximize the vector problem

The exact contact set is essential. This rules out equality in the
objective, with no claim that the mask itself is unrealizable.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes


theorem free_root : Free root := node00000

theorem no_chart (f d p : ℝ) : ¬ ChartOK f d p := chart_free free_root f d p

theorem no_optimizer (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack 15036883175)) :=
  exclude free_root σ d hc ho

theorem strict (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 15036883175))) :
    normSum x < R 7 := by
  have hu : normSum x ≤ R 7 := (isGreatest_R 7).2 ⟨x,hc,rfl⟩
  exact lt_of_le_of_ne hu fun ho => no_optimizer σ d hc ho he

/-- These sets are for maximizers only. The two old feasibility ledgers
remain unchanged. -/
def open13 := Zeros.remaining.erase 15036883175
def openAll := Zeros.survivors.erase 15036883175

theorem remaining_subset : Zeros.remaining ⊆ Zeros.survivors := by
  intro k hk
  simp only [Zeros.remaining, Zeros.survivors, Cycles.remaining, Cycles.survivors,
    Perpendicular.remaining, Perpendicular.survivors, Ordinary.Batch.remaining,
    Ordinary.Batch.survivors, Finset.mem_sdiff] at hk ⊢
  obtain ⟨⟨⟨⟨hm,ha⟩,hb⟩,hc⟩,hd⟩ := hk
  exact ⟨⟨⟨⟨Ordinary.survived (List.mem_toFinset.mp hm),ha⟩,hb⟩,hc⟩,hd⟩

theorem open13_card : open13.card = 47 := by
  rw [open13, Finset.card_erase_of_mem Zeros.a4_remaining, Zeros.remaining_card]

theorem openAll_card : openAll.card = 4268 := by
  rw [openAll, Finset.card_erase_of_mem (remaining_subset Zeros.a4_remaining), Zeros.survivors_card]

theorem remove_optimizer (S : Finset ℕ) (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ S ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ S.erase 15036883175 ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  refine ⟨fun ⟨hk,he⟩ => ⟨Finset.mem_erase.mpr ⟨?_,hk⟩,he⟩,
    fun ⟨hk,he⟩ => ⟨(Finset.mem_erase.mp hk).2,he⟩⟩
  rintro rfl
  exact no_optimizer σ d hc ho he

theorem optimizer13 (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
        Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ open13 ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  have h := Zeros.exact_pending k σ d hc
  rw [← Zeros.pending_keys] at h
  exact h.trans (remove_optimizer _ k σ d hc ho)

theorem optimizerAll (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ openAll ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Zeros.filter_exact k σ d hc).trans (remove_optimizer _ k σ d hc ho)


end QubitSettings.Seven.Census.Thirteen.A4.Boxes
