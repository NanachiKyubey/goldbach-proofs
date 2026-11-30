import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Cut of L-goldbach-cut-7fcb5f44730a8b4c5a075824, the weighted singular series bound
M̃(n) ≤ 2 Re R + ε n, into three pieces.

L(m) = [2 | m] · 2 · (3/2 or 3/4) · (5/4 or 15/16) is the local factor of the binary problem at the
primes 2, 3, 5; equivalently (1/30) Σ_{r mod 30} (15/4)² [gcd(r, 30) = 1] [gcd(m - r, 30) = 1].
-/

-- child 1 zh: Ramanujan 和的闭式（纯代数）：对所有 q ≥ 1 与 m，Σ_{0≤a<q, (a,q)=1} e(−ma/q) = Σ_{d|q, d|m} d·μ(q/d)。由 [gcd(a,q)=1] = Σ_{d|(a,q)} μ(d) 与单位根几何级数 Σ_{b<N} e(−mb/N) = N·[N|m] 得出。
-- child 1 en: Closed form of Ramanujan sums (pure algebra): for all q ≥ 1 and m, Σ_{0≤a<q, (a,q)=1} e(−ma/q) = Σ_{d|q, d|m} d·μ(q/d). It follows from [gcd(a,q)=1] = Σ_{d|(a,q)} μ(d) and the root of unity sum Σ_{b<N} e(−mb/N) = N·[N|m].
-- child 2 zh: 模 30 计数（有限计算）：对充分大的 n，M̃(n) ≤ |I|·Σ_{j=0,1,2} L(n+2j−2) + 500，其中 L(m) = [2|m]·2·(3|m 时 3/2，否则 3/4)·(5|m 时 5/4，否则 15/16) 是 2、3、5 处的局部因子。中心窗按模 30 分组，每组计数至多 |I|/30 + 1，余下是 30 个剩余类上的有限恒等式。
-- child 2 en: Counting mod 30 (a finite computation): for every large n, M̃(n) ≤ |I|·Σ_{j=0,1,2} L(n+2j−2) + 500, where L(m) = [2|m]·2·(3/2 if 3|m else 3/4)·(5/4 if 5|m else 15/16) is the local factor at 2, 3, 5. Group the central window mod 30; each class has at most |I|/30 + 1 elements, and the rest is a finite identity over the 30 residues.
-- child 3 zh: 加权截断奇异级数下界（核心）：对每个 ε>0，充分大的偶数 n 满足 |I|·Σ_j L(n+2j−2) ≤ 2·Re R + ε·n，R = Σ_{q≤Q} (μ(q)²/φ(q)²) Σ_j ρ_q(n+2j−2) W_q(n+2j−2)，ρ_q(m) = Σ_{d|q, d|m} d μ(q/d)，W_q 是 [−Q/(qn), Q/(qn)] 上 V_I V e(−mβ) 的积分（Dirichlet 核权重乘 |I|）。
-- child 3 en: Weighted truncated singular series lower bound (the core): for every ε>0 and every large even n, |I|·Σ_j L(n+2j−2) ≤ 2·Re R + ε·n with R = Σ_{q≤Q} (μ(q)²/φ(q)²) Σ_j ρ_q(n+2j−2) W_q(n+2j−2), ρ_q(m) = Σ_{d|q, d|m} d μ(q/d), and W_q the integral of V_I V e(−mβ) over [−Q/(qn), Q/(qn)] (a Dirichlet kernel weight times |I|).

theorem Conjectures.Cuts.Cutdcf79bd3b9ed1b11ecc2b3b9
    (h₁ : ∀ q m : ℕ, 1 ≤ q →
      (∑ a ∈ Finset.range q with a.Coprime q,
        Complex.exp (↑((2 : ℝ) * Real.pi * -(↑m * ↑a / ↑q)) * Complex.I)) =
        ((∑ d ∈ q.divisors with d ∣ m, (d : ℤ) * ArithmeticFunction.moebius (q / d) : ℤ) : ℂ))
    (h₂ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have L : ℕ → ℝ := fun (m : ℕ) => (if (2 : ℕ) ∣ m then (2 : ℝ) else 0) *
        (if (3 : ℕ) ∣ m then (3 / 2 : ℝ) else 3 / 4) * (if (5 : ℕ) ∣ m then (5 / 4 : ℝ) else 15 / 16);
      (∑ x ∈ I, ∑ j ∈ Finset.range (3 : ℕ), (if x.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (n + (2 : ℕ) * j - (2 : ℕ) - x).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤
        (↑I.card : ℝ) * ∑ j ∈ Finset.range (3 : ℕ), L (n + (2 : ℕ) * j - (2 : ℕ)) + 500)
    (h₃ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have e : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have L : ℕ → ℝ := fun (m : ℕ) => (if (2 : ℕ) ∣ m then (2 : ℝ) else 0) *
        (if (3 : ℕ) ∣ m then (3 / 2 : ℝ) else 3 / 4) * (if (5 : ℕ) ∣ m then (5 / 4 : ℝ) else 15 / 16);
      have R : ℂ := ∑ q ∈ Finset.Icc (1 : ℕ) Q, ↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ) *
        ∑ j ∈ Finset.range (3 : ℕ),
          (((∑ d ∈ q.divisors with d ∣ n + (2 : ℕ) * j - (2 : ℕ), (d : ℤ) * ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)) *
          ∫ β in -(↑Q / (↑q * ↑n))..↑Q / (↑q * ↑n),
            ((∑ x ∈ I, e (↑x * β)) * ∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * β)) *
              e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * β));
      (↑I.card : ℝ) * ∑ j ∈ Finset.range (3 : ℕ), L (n + (2 : ℕ) * j - (2 : ℕ)) ≤
        (2 : ℝ) * R.re + ε * ↑n) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);             have x8 : Finset ℕ := {x8 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x8 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x8};             have x9 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℂ := ∑ x10 ∈ Finset.Icc (1 : ℕ) x9, ↑(ArithmeticFunction.moebius x10) ^ (2 : ℕ) / ↑x10.totient ^ (2 : ℕ) * ∑ x11 ∈ Finset.range (3 : ℕ), (∑ x12 ∈ Finset.range x10 with x12.Coprime x10, x7 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * ↑x12 / ↑x10))) * ∫ (x12 : ℝ) in -(↑x9 / (↑x10 * ↑x4))..↑x9 / (↑x10 * ↑x4), ((∑ x13 ∈ x8, x7 (↑x13 * x12)) * ∑ x13 ∈ Finset.range (x4 + (3 : ℕ)), x7 (↑x13 * x12)) * x7 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x12));             (∑ x11 ∈ x8, ∑ x12 ∈ Finset.range (3 : ℕ), (if x11.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (x4 + (2 : ℕ) * x12 - (2 : ℕ) - x11).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * x10.re + x1 * ↑x4) := by
  intro ε hε
  obtain ⟨N₂, hN₂⟩ := h₂
  obtain ⟨N₃, hN₃⟩ := h₃ (ε / 2) (by linarith)
  refine ⟨max N₂ N₃ + Nat.ceil (1000 / ε), ?_⟩
  intro n hn hEven
  have hB := hN₂ n (by omega)
  have hC := hN₃ n (by omega) hEven
  have hceil : (1000 / ε) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (1000 / ε) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hεn : 1000 ≤ ε * n := by
    have := mul_le_mul_of_nonneg_left hceil hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  dsimp only at hB hC ⊢
  have hR : (∑ q ∈ Finset.Icc 1 (Nat.log 2 (n + 2) ^ 2),
      (↑(ArithmeticFunction.moebius q) : ℂ) ^ 2 / (↑q.totient : ℂ) ^ 2 *
        ∑ j ∈ Finset.range 3,
          (∑ a ∈ Finset.range q with a.Coprime q,
            Complex.exp (↑((2 : ℝ) * Real.pi * -(↑(n + 2 * j - 2) * ↑a / ↑q)) * Complex.I)) *
          ∫ β in -(↑(Nat.log 2 (n + 2) ^ 2) / (↑q * ↑n))..↑(Nat.log 2 (n + 2) ^ 2) / (↑q * ↑n),
            ((∑ x ∈ ({p ∈ Finset.range (n + 1) | 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p} : Finset ℕ),
                Complex.exp (↑((2 : ℝ) * Real.pi * (↑x * β)) * Complex.I)) *
              ∑ y ∈ Finset.range (n + 3), Complex.exp (↑((2 : ℝ) * Real.pi * (↑y * β)) * Complex.I)) *
              Complex.exp (↑((2 : ℝ) * Real.pi * -(↑(n + 2 * j - 2) * β)) * Complex.I)) =
      ∑ q ∈ Finset.Icc 1 (Nat.log 2 (n + 2) ^ 2),
      (↑(ArithmeticFunction.moebius q) : ℂ) ^ 2 / (↑q.totient : ℂ) ^ 2 *
        ∑ j ∈ Finset.range 3,
          (((∑ d ∈ q.divisors with d ∣ n + 2 * j - 2, (d : ℤ) * ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)) *
          ∫ β in -(↑(Nat.log 2 (n + 2) ^ 2) / (↑q * ↑n))..↑(Nat.log 2 (n + 2) ^ 2) / (↑q * ↑n),
            ((∑ x ∈ ({p ∈ Finset.range (n + 1) | 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p} : Finset ℕ),
                Complex.exp (↑((2 : ℝ) * Real.pi * (↑x * β)) * Complex.I)) *
              ∑ y ∈ Finset.range (n + 3), Complex.exp (↑((2 : ℝ) * Real.pi * (↑y * β)) * Complex.I)) *
              Complex.exp (↑((2 : ℝ) * Real.pi * -(↑(n + 2 * j - 2) * β)) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro q hq
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [h₁ q (n + 2 * j - 2) (Finset.mem_Icc.mp hq).1]
  rw [hR]
  linarith
