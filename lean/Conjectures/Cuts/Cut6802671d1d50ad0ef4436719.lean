import Mathlib

-- child 1 zh: 对充分大偶数上界，一个素数加两个正二幂覆盖的奇数超过半数，且留有固定比例盈余及一个端点的余量。
-- child 1 en: Below every sufficiently large even bound, one prime plus two positive binary powers covers more than half of the odd targets with a fixed proportional surplus and one endpoint of slack.
-- child 2 zh: 对每个偶数上界，两个二幂的支撑大小至多比三个二幂的支撑大小多一。平移二给出除端点外的单射。
-- child 2 en: At each even bound the two-power support exceeds the three-power support by at most one. Translation by two gives an injection away from the endpoint.

theorem Conjectures.Cuts.Cut6802671d1d50ad0ef4436719
    (twoSupport : by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1)
            ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
              let U := (Finset.Ioo 0 N).filter Odd
              (1+c)*(U.card:ℝ) + 1 ≤ 2*(({n : ℕ | n ∈ U ∧ W 2 n} : Set ℕ).ncard:ℝ))
    (translate : by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1)
            ∀ N : ℕ, Even N →
              let U := (Finset.Ioo 0 N).filter Odd
              ({n : ℕ | n ∈ U ∧ W 2 n} : Set ℕ).ncard ≤
                ({n : ℕ | n ∈ U ∧ W 3 n} : Set ℕ).ncard + 1) : (by
  classical
  exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ)) := by
  classical
  dsimp only at twoSupport translate ⊢
  obtain ⟨c, hc, T, h⟩ := twoSupport
  refine ⟨c, hc, T, ?_⟩
  intro N hN he
  have h₁ := h N hN he
  have h₂ := translate N he
  have card_eq (U : Finset ℕ) (P : ℕ → Prop) :
      ({n : ℕ | n ∈ U ∧ P n} : Set ℕ).ncard = (U.filter P).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp
  simp only [card_eq] at h₁ h₂
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at h₃
  linarith only [h₁, h₃]
