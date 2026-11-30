import Mathlib

theorem Conjectures.Cuts.Task40905f8783de0f4cc847d9c2 : (∀ (x1 x2 x3 x4 x5 : ℕ), ∑ x6 ∈ Finset.Ico x1 ((2 : ℕ) * x1), (↑{x7 ∈ Finset.Icc x2 x3 | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card : ℝ) * (↑{x7 ∈ Finset.Icc x4 x5 | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card : ℝ) = ∑ x6 ∈ Finset.Icc x2 x3, ∑ x7 ∈ Finset.Icc x4 x5, ∑ x8 ∈ Finset.range ((2 : ℕ) * x1), ∑ x9 ∈ Finset.range ((2 : ℕ) * x1), if Nat.Prime x8 ∧ Nat.Prime x9 ∧ x1 ≤ x8 + (2 : ℕ) ^ x6 ∧ x8 + (2 : ℕ) ^ x6 < (2 : ℕ) * x1 ∧ x8 + (2 : ℕ) ^ x6 = x9 + (2 : ℕ) ^ x7 then (↑(1 : ℕ) : ℝ) else (0 : ℝ)) := by
  intro X l u L U
  have pairCount (e f : ℕ) :
      (∑ m ∈ Finset.Ico X (2 * X),
        if Nat.Prime (m - 2^e) ∧ Nat.Prime (m - 2^f) then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.range (2 * X), ∑ q ∈ Finset.range (2 * X),
        if Nat.Prime p ∧ Nat.Prime q ∧ X ≤ p + 2^e ∧ p + 2^e < 2 * X ∧
          p + 2^e = q + 2^f then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, ← Finset.sum_product', Finset.sum_boole]
    congr 1
    refine Finset.card_bij' (fun m _ => (m - 2^e, m - 2^f))
      (fun z _ => z.1 + 2^e) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have he : 2^e ≤ m := by
        have := hm.2.1.two_le
        omega
      have hf : 2^f ≤ m := by
        have := hm.2.2.two_le
        omega
      exact ⟨⟨(Nat.sub_le _ _).trans_lt hm.1.2, (Nat.sub_le _ _).trans_lt hm.1.2⟩,
        hm.2.1, hm.2.2, by omega, by omega, by omega⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
      simp only [Finset.mem_filter, Finset.mem_Ico]
      obtain ⟨_, hp, hq, hlo, hhi, heq⟩ := hz
      exact ⟨⟨hlo, hhi⟩, by simpa using hp, by simpa only [heq, Nat.add_sub_cancel] using hq⟩
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have := hm.2.1.two_le
      omega
    · intro z hz
      simp only [Finset.mem_filter] at hz
      apply Prod.ext <;> dsimp
      · simp
      · rw [hz.2.2.2.2.2, Nat.add_sub_cancel]
  simp_rw [Finset.natCast_card_filter, Finset.sum_mul, Finset.mul_sum,
    ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  simpa using pairCount e f
