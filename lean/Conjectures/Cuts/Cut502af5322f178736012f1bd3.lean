import Mathlib

-- child 1 zh: 在固定右端点证明留有一半误差预算的素数倒数和下界。
-- child 1 en: Certify the endpoint reciprocal sum with half the error budget.
-- child 2 zh: 对每个素数起点控制到右端点的倒数和增量，此估计消去了常数项。
-- child 2 en: Bound the reciprocal mass from each prime start to the fixed endpoint with the constant term canceled.
theorem Conjectures.Cuts.Cut502af5322f178736012f1bd3
    (h₁ : Real.log (100 : ℝ) + (Real.eulerMascheroniConstant + ∑' q : Nat.Primes, (Real.log (1 - 1 / (q.val : ℝ)) + 1 / (q.val : ℝ))) - 1482e-11 ≤ (∑ q ∈ (Finset.range ⌈(Real.exp 100)⌉₊).filter Nat.Prime, (1 : ℝ) / q))
    (h₂ : ∀ p : ℕ, p.Prime → (10 : ℝ)^12 < (p : ℝ) → (p : ℝ) ≤ (Real.exp 100) → (∑ q ∈ (Finset.range ⌈(Real.exp 100)⌉₊).filter Nat.Prime, (1 : ℝ) / q) - (∑ q ∈ (Finset.range ⌈(p : ℝ)⌉₊).filter Nat.Prime, (1 : ℝ) / q) ≤ Real.log (100 : ℝ) - Real.log (Real.log (p : ℝ)) + 2964e-9 / Real.log (p : ℝ) - 1482e-11) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  let M : ℝ := (Real.eulerMascheroniConstant + ∑' q : Nat.Primes, (Real.log (1 - 1 / (q.val : ℝ)) + 1 / (q.val : ℝ)))
  let mass (x : ℝ) : ℝ := ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p
  let bound (x : ℝ) := Real.log (Real.log x) + M - 2964e-9 / Real.log x
  have h1 : Real.log 100 + M - 1482e-11 ≤ mass (Real.exp 100) := h₁
  intro x hx hxb
  let b := Real.exp 100
  let p := Nat.find (Nat.exists_infinite_primes ⌈x⌉₊)
  have hspec : ⌈x⌉₊ ≤ p ∧ p.Prime := Nat.find_spec (Nat.exists_infinite_primes ⌈x⌉₊)
  have hxp : x ≤ (p : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hspec.1)
  let y := min (p : ℝ) b
  have hxy : x ≤ y := le_min hxp hxb
  have hy : bound y ≤ mass y := by
    by_cases hp : (p : ℝ) ≤ b
    · have hdiff : mass b - mass (p : ℝ) ≤ Real.log 100 - Real.log (Real.log (p : ℝ)) +
            2964e-9 / Real.log (p : ℝ) - 1482e-11 := h₂ p hspec.2 (hx.trans_le hxp) hp
      change bound (min (p : ℝ) b) ≤ mass (min (p : ℝ) b)
      rw [min_eq_left hp]
      dsimp only [bound]
      change Real.log 100 + M - 1482e-11 ≤ mass b at h1
      linarith only [h1, hdiff]
    · change bound (min (p : ℝ) b) ≤ mass (min (p : ℝ) b)
      rw [min_eq_right (le_of_not_ge hp)]
      dsimp only [bound,b]
      rw [Real.log_exp]
      linarith only [h1]
  have hsets : ((Finset.range ⌈y⌉₊).filter Nat.Prime) =
      ((Finset.range ⌈x⌉₊).filter Nat.Prime) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq, hqprime⟩
      refine ⟨?_, hqprime⟩
      by_contra! hbad
      have hmin : p ≤ q := Nat.find_min' _ ⟨hbad, hqprime⟩
      have hceil : ⌈y⌉₊ ≤ p := Nat.ceil_le.mpr (min_le_left _ _)
      omega
    · exact fun h => ⟨lt_of_lt_of_le h.1 (Nat.ceil_mono hxy), h.2⟩
  have heq : mass y = mass x := by dsimp only [mass]; rw [hsets]
  have hx1 : 1 < x := lt_trans (by norm_num : (1 : ℝ) < 10^12) hx
  have hl := Real.log_le_log (by linarith : 0 < x) hxy
  have hpos := Real.log_pos hx1
  have hmono : bound x ≤ bound y := sub_le_sub (add_le_add_left (Real.log_le_log hpos hl) _)
    (div_le_div_of_nonneg_left (by norm_num) hpos hl)
  exact (hmono.trans hy).trans_eq heq
