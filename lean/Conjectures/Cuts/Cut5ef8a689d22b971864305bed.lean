import Mathlib

-- child 1 zh: 任意在素数上有非负下界的权重，其卷积至少为该下界的平方乘两倍的小端素数对数目。
-- child 1 en: Weighted half-count lower bound: the prime convolution dominates twice the number of strictly ordered pairs times the squared lower weight.
-- child 2 zh: 对区间内的每个指数，给出一个严格较小的素数加数及其素数补数。
-- child 2 en: Each index in the prescribed range admits a prime summand strictly below its prime complement.

theorem Conjectures.Cuts.Cut5ef8a689d22b971864305bed
    (hweighted : ∀ (m : ℕ) (w : ℕ → ℝ) (a : ℝ), 0 ≤ a →
      (∀ p : ℕ, Nat.Prime p → a ≤ w p) →
      (2 * a ^ 2) * (((Finset.range (m + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (m - p) ∧ p < m - p)).card : ℝ) ≤
      ∑ p ∈ Finset.range (m + 1) with Nat.Prime p,
        w p * (if Nat.Prime (m - p) then w (m - p) else 0))
    (hwitness : ∀ (n : ℕ), 8 < n → n ≤ 1000000 →
      ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (2 * n ^ 6 - p) ∧ p < 2 * n ^ 6 - p) :
    (∀ (x1 : ℕ), (8 : ℕ) < x1 → x1 ≤ (1000000 : ℕ) → (0 : ℝ) < ∑ x4 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x4, (if Nat.Prime x4 then Real.log ↑x4 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x4) then Real.log ↑((2 : ℕ) * x1 ^ (6 : ℕ) - x4) else (0 : ℝ)) := by
  intro n hn hcap
  let m : ℕ := 2 * n ^ 6
  let w : ℕ → ℝ := fun p => Real.log (p : ℝ)
  let small := (Finset.range (m + 1)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (m - p) ∧ p < m - p)
  obtain ⟨p, hp, hq, hpq⟩ := hwitness n hn hcap
  have hpq' : p < m - p := hpq
  have hpRange : p < m + 1 := by omega
  have hpSmall : p ∈ small :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpRange, hp, hq, hpq'⟩
  have hsize : (0 : ℝ) < (small.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨p, hpSmall⟩)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hweight (k : ℕ) (hk : Nat.Prime k) : Real.log 2 ≤ w k := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk.two_le)
  calc
    (0 : ℝ) < (2 * (Real.log 2) ^ 2) * (small.card : ℝ) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hc _)) hsize
    _ ≤ ∑ k ∈ Finset.range (m + 1) with Nat.Prime k,
        w k * (if Nat.Prime (m - k) then w (m - k) else 0) :=
      hweighted m w (Real.log 2) hc.le hweight
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [ite_eq_left (Finset.mem_filter.mp hk).2, w, m]
