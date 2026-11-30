import Mathlib

/-
Cut of L-goldbach-beaumont-three-target-window via a W-tricked model with W = 30.

Symbols used in the comments below (the premises spell everything out):
  theta k = log k if k is prime, else 0;
  I n = central window, all p with 3p ≤ 2n ≤ 6p;
  q j = n + 2j - 2 - p for j = 0, 1, 2, the partners for the targets n-2, n, n+2;
  R n = sum over p in I n and j of theta p * theta (q j), the three-target convolution;
  M n = sum over p in I n and j of theta p * w (q j), where w q = 15/4 when q is coprime to 30
        and w q = 0 otherwise. The factor 15/4 = 30/8 is the mean of theta on reduced classes mod 30,
        so M is the Hardy-Littlewood prediction for R keeping only the local factors at 2, 3, 5.

Every reduced class mod 30 for p has some j with q j coprime to 30, so M n is at least 15/4 times
the theta mass of the central window. The Hardy-Littlewood heuristic gives R n / M n at least
the product over primes p ≥ 7 of 1 - 1/(p-1)^2, about 0.939, so the factor 2 in child 2 leaves
a wide margin. Child 2 sums over all central primes, so the mod 210 construction that refuted
the universal-in-p smoothing child (discussion 4479) does not apply.
-/

-- child 1 zh: 模型质量下界（已知类型的输入）：存在 c>0 与 N，使每个偶数 n ≥ N 满足 c·n ≤ M(n)。这里 M(n) 是对中心窗 3p ≤ 2n ≤ 6p 内的 p 与 j=0,1,2 求和 θ(p)·w(n+2j−2−p)，θ 为素数上的对数权，w(q) 在 q 与 30 互素时取 15/4，否则取 0。模 30 的每个既约类都能找到使补数与 30 互素的 j，故本前提只需中心窗内素数对数质量的线性下界（素数定理或 Chebyshev 型估计）。
-- child 1 en: Model mass lower bound (a known-type input): there are c>0 and N with c·n ≤ M(n) for every even n ≥ N. Here M(n) sums θ(p)·w(n+2j−2−p) over p in the central window 3p ≤ 2n ≤ 6p and j = 0,1,2, where θ is the log weight on primes and w(q) = 15/4 if q is coprime to 30 and 0 otherwise. Every reduced class mod 30 has some j making the partner coprime to 30, so this premise only needs a linear lower bound for the prime log mass of the central window (PNT or Chebyshev-type estimates).
-- child 2 zh: 单侧模型比较（解析核心）：对每个 ε>0，存在 N，使每个偶数 n ≥ N 满足 M(n) ≤ 2·R(n) + ε·n。这里 R(n) 是对同一中心窗与 j=0,1,2 求和 θ(p)·θ(n+2j−2−p) 的三目标素数卷积。按 Hardy–Littlewood 启发式，R/M 的比值至少约为 0.939，因此允许损失因子 2。
-- child 2 en: One-sided model comparison (the analytic core): for every ε>0 there is N with M(n) ≤ 2·R(n) + ε·n for every even n ≥ N. Here R(n) sums θ(p)·θ(n+2j−2−p) over the same central window and j = 0,1,2; it is the three-target prime convolution. The Hardy–Littlewood heuristic predicts R/M of at least about 0.939, so a loss factor of 2 is allowed.

theorem Conjectures.Cuts.Cut08923d2be0639282cac77a3f
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      c * (n : ℝ) ≤ ∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
        ∑ j ∈ Finset.range 3,
          (if Nat.Prime p then Real.log (p : ℝ) else 0) *
            (if Nat.Coprime (n + 2 * j - 2 - p) 30 then (15 / 4 : ℝ) else 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
        ∑ j ∈ Finset.range 3,
          (if Nat.Prime p then Real.log (p : ℝ) else 0) *
            (if Nat.Coprime (n + 2 * j - 2 - p) 30 then (15 / 4 : ℝ) else 0)) ≤
        2 * (∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
          ∑ j ∈ Finset.range 3,
            (if Nat.Prime p then Real.log (p : ℝ) else 0) *
              (if Nat.Prime (n + 2 * j - 2 - p) then Real.log ((n + 2 * j - 2 - p : ℕ) : ℝ)
                else 0)) + ε * (n : ℝ)) :
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) := by
  obtain ⟨c, hc, N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂ (c / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro n hn hEven
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM := hN₁ n hn₁ hEven
  have hC := hN₂ n hn₂ hEven
  set S := (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p) with hS
  set R := ∑ p ∈ S, ∑ j ∈ Finset.range 3,
    (if Nat.Prime p then Real.log (p : ℝ) else 0) *
      (if Nat.Prime (n + 2 * j - 2 - p) then Real.log ((n + 2 * j - 2 - p : ℕ) : ℝ) else 0)
    with hR
  have hRpos : (∑ _p ∈ S, (0 : ℝ)) < R := by
    rw [Finset.sum_const_zero]
    nlinarith
  obtain ⟨p, hpS, hpPos⟩ := Finset.exists_lt_of_sum_lt hRpos
  have hjPos : (∑ _j ∈ Finset.range 3, (0 : ℝ)) <
      ∑ j ∈ Finset.range 3,
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
          (if Nat.Prime (n + 2 * j - 2 - p) then Real.log ((n + 2 * j - 2 - p : ℕ) : ℝ)
            else 0) := by
    rw [Finset.sum_const_zero]
    exact hpPos
  obtain ⟨j, hj, hterm⟩ := Finset.exists_lt_of_sum_lt hjPos
  have hj3 : j < 3 := Finset.mem_range.mp hj
  obtain ⟨_, hlo, hhi⟩ : p < n + 1 ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p := by
    have h := Finset.mem_filter.mp hpS
    exact ⟨Finset.mem_range.mp h.1, h.2.1, h.2.2⟩
  have hpPrime : Nat.Prime p := by
    by_contra hnp
    simp [hnp] at hterm
  have hqPrime : Nat.Prime (n + 2 * j - 2 - p) := by
    by_contra hnq
    simp [hnq] at hterm
  refine ⟨p, n + 2 * j - 2 - p, hpPrime, hqPrime, hlo, hhi, ?_⟩
  have hq2 := hqPrime.two_le
  have hsum : p + (n + 2 * j - 2 - p) + 2 = n + 2 * j := by omega
  have hsumZ : (p : ℤ) + ((n + 2 * j - 2 - p : ℕ) : ℤ) + 2 = (n : ℤ) + 2 * (j : ℤ) := by
    exact_mod_cast hsum
  have hjZ : (j : ℤ) < 3 := by exact_mod_cast hj3
  rw [abs_le]
  constructor <;> linarith
