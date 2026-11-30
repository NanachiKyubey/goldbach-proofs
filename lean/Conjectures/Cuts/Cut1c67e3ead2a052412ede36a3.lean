import Mathlib

-- child 1 en: Bound the discrepancy of the logarithmically weighted cube-root sieve survivors, retaining sieving primes themselves, against the prime main term plus the reduced-class mean of the surviving semiprimes.
-- child 1 zh: 保留筛素数本身，将立方根筛余数的对数权分布与素数主项加上剩余半素数的既约类均值作比较，控制总误差。
-- child 2 en: Bound the reduced-class discrepancy of products of two ordered primes above the cube-root threshold, including equal factors, centered at their coprime mean.
-- child 2 zh: 对超过立方根阈值的两个素数之积（含平方），按既约剩余类估计对数权相对互素均值的总偏差。

theorem Conjectures.Cuts.Cut1c67e3ead2a052412ede36a3
    (h₁ : ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (T : ℕ), 0 < C ∧ ∀ X ≥ T,
      let r := fun k : ℕ => if k.minFac = k ∨ X < k.minFac ^ 3 then Real.log (k : ℝ) else 0
      let s := fun k : ℕ => if X < k.minFac ^ 3 ∧ (k / k.minFac).Prime then Real.log (k : ℝ) else 0
      let m := fun q : ℕ => (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k.Coprime q), s k) / (q.totient : ℝ)
      let Q := Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
      ∃ B : ℕ → ℝ,
        (∀ q ∈ Q, ∀ a : ℕ, a.Coprime q →
          |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), r k) - ((X : ℝ) / (q.totient : ℝ) + m q)| ≤ B q) ∧
        (∑ q ∈ Q, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
    (h₂ : ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (T : ℕ), 0 < C ∧ ∀ X ≥ T,
      let s := fun k : ℕ => if X < k.minFac ^ 3 ∧ (k / k.minFac).Prime then Real.log (k : ℝ) else 0
      let m := fun q : ℕ => (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k.Coprime q), s k) / (q.totient : ℝ)
      let Q := Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
      ∃ B : ℕ → ℝ,
        (∀ q ∈ Q, ∀ a : ℕ, a.Coprime q →
          |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), s k) - m q| ≤ B q) ∧
        (∑ q ∈ Q, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℕ),       (0 : ℝ) < x3 ∧         ∀ x5 ≥ x4,           have x7 : Finset ℕ := Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊;           ∃ (x8 : ℕ → ℝ), (∀ x9 ∈ x7, ∀ (x11 : ℕ), x11.Coprime x9 → |(∑ x13 ∈ Finset.Icc (1 : ℕ) x5 with x13 % x9 = x11 % x9, if Nat.Prime x13 then (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13 else (0 : ℝ)) - (↑x5 : ℝ) / (↑x9.totient : ℝ)| ≤ x8 x9) ∧ ∑ x9 ∈ x7, x8 x9 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) := by
  intro A hA
  obtain ⟨C, T, hC, hr⟩ := h₁ A hA
  obtain ⟨D, U, hD, hs⟩ := h₂ A hA
  refine ⟨C + D, max T U, add_pos hC hD, ?_⟩
  intro X hX
  let r := fun k : ℕ => if k.minFac = k ∨ X < k.minFac ^ 3 then Real.log (k : ℝ) else 0
  let s := fun k : ℕ => if X < k.minFac ^ 3 ∧ (k / k.minFac).Prime then Real.log (k : ℝ) else 0
  let m := fun q : ℕ => (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k.Coprime q), s k) / (q.totient : ℝ)
  let Q := Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
  obtain ⟨B, hb, hB⟩ := hr X (le_trans (le_max_left _ _) hX)
  obtain ⟨F, hf, hF⟩ := hs X (le_trans (le_max_right _ _) hX)
  refine ⟨fun q => B q + F q, ?_, ?_⟩
  · intro q hq a ha
    let K := (Finset.Icc 1 X).filter (fun k => k % q = a % q)
    have hweight : ∀ k : ℕ, 1 ≤ k → k ≤ X → r k - s k =
        (if k.Prime then ArithmeticFunction.vonMangoldt k else 0) := by
      intro k hk hle
      dsimp only [r, s]
      by_cases hone : k = 1
      · subst k
        simp
      by_cases hp : k.Prime
      · simp [hp, Nat.not_prime_one, Nat.div_self hp.pos, ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlt : k.minFac < k := (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
      by_cases hs : X < k.minFac ^ 3
      · let r := k / k.minFac
        have hfac : k.minFac * r = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
        have hrpos : 1 < r := by
          by_contra! hl
          interval_cases r <;> simp_all <;> omega
        have hrd : r ∣ k := ⟨k.minFac, (Nat.mul_comm _ _).trans hfac |>.symm⟩
        have hr : r.Prime := by
          by_contra hn
          have hmin : r.minFac.Prime := Nat.minFac_prime (by omega)
          have hle : k.minFac ≤ r.minFac :=
            Nat.minFac_le_of_dvd hmin.two_le ((Nat.minFac_dvd r).trans hrd)
          have hsq : k.minFac ^ 2 ≤ r :=
            (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn)
          have hcube : k.minFac ^ 3 ≤ k := calc
            k.minFac ^ 3 = k.minFac * k.minFac ^ 2 := by ring
            _ ≤ k.minFac * r := Nat.mul_le_mul_left _ hsq
            _ = k := hfac
          omega
        change (k / k.minFac).Prime at hr
        simp [hp, hs, hr]
      · simp [hs, hp, hlt.ne]
    have hid : (∑ k ∈ K, if k.Prime then ArithmeticFunction.vonMangoldt k else 0) =
        (∑ k ∈ K, r k) - ∑ k ∈ K, s k := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      exact (hweight k hlo hhi).symm
    change |(∑ k ∈ K, if k.Prime then ArithmeticFunction.vonMangoldt k else 0) -
      (X : ℝ) / q.totient| ≤ B q + F q
    rw [hid]
    have upper := hb q hq a ha
    have lower := hf q hq a ha
    change |(∑ k ∈ K, r k) - ((X : ℝ) / q.totient + m q)| ≤ B q at upper
    change |(∑ k ∈ K, s k) - m q| ≤ F q at lower
    calc
      _ = |((∑ k ∈ K, r k) - ((X : ℝ) / q.totient + m q)) -
          ((∑ k ∈ K, s k) - m q)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add upper lower)
  · change (∑ q ∈ Q, (B q + F q)) ≤ _
    rw [Finset.sum_add_distrib, add_mul, add_div]
    exact add_le_add hB hF
