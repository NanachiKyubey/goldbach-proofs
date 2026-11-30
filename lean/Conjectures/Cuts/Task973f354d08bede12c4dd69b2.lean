import Mathlib

theorem Conjectures.Cuts.Task973f354d08bede12c4dd69b2 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∑ x5 ∈ {x5 ∈ {x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x5} | ¬x5 ≤ ⌊(↑x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊} with x5 ≤ ⌊(↑x2 : ℝ) ^ (3 / 8 : ℝ)⌋₊, Max.max (0 : ℝ) ((↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ (x6 * (x2 - x6)).minFac = x5}.card : ℝ) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) (x5 - (1 : ℕ))) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x5) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)))) ≤ (9 / 80 : ℝ) * ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) := by
  refine ⟨64, by norm_num, ?_⟩
  intro x2 hx2 _heven
  have hx2pos : (0 : ℕ) < x2 := by omega
  have hn1 : (1 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x2)
  have hpow : (x2 : ℝ) ^ (3 / 8 : ℝ) ≤ (x2 : ℝ) ^ (5 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hfloor : ⌊(x2 : ℝ) ^ (3 / 8 : ℝ)⌋₊ ≤ ⌊(x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊ := Nat.floor_mono hpow
  have hempty : Finset.filter (fun x5 => x5 ≤ ⌊(x2 : ℝ) ^ (3 / 8 : ℝ)⌋₊)
      (Finset.filter (fun x5 => ¬x5 ≤ ⌊(x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊)
        (Finset.filter (fun x5 => ⌊(x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x5)
          (Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt)))) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x5 hx5 hle
    have hnot : ¬x5 ≤ ⌊(x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊ := (Finset.mem_filter.mp hx5).2
    exact hnot (le_trans hle hfloor)
  rw [hempty, Finset.sum_empty]
  have hprod : (0 : ℝ) ≤ ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2,
      ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) := by
    apply Finset.prod_nonneg
    intro x5 hx5
    have hp : Nat.Prime x5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx5).1).2
    have hp2 : (2 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hp.two_le
    have hppos : (0 : ℝ) < (x5 : ℝ) := by linarith
    have hdiv : (2 : ℝ) / (x5 : ℝ) ≤ 1 := by
      rw [div_le_one hppos]
      linarith
    linarith
  have hcard : (0 : ℝ) ≤ ((Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) := by
    positivity
  have htot : (0 : ℝ) ≤ ((x2.totient : ℕ) : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast hx2pos
  have hmain : (0 : ℝ) ≤ ((Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) *
      ((x2.totient : ℕ) : ℝ) / (x2 : ℝ) *
      ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2,
        ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) :=
    mul_nonneg (div_nonneg (mul_nonneg hcard htot) (le_of_lt hnpos)) hprod
  exact mul_nonneg (by norm_num) hmain
