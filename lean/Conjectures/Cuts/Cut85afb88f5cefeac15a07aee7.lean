import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Major arc cut of L-goldbach-cut-1c10c4ed347865ff4a0520ef: the major arc lower bound
M(n) ≤ 2 Re ∫ 1_𝔐 F + ε n is split into the two standard steps of major arc analysis.

Model. On the arc around a/q (q ≤ Q = (log₂(n + 2))², gcd(a, q) = 1, radius Q/(qn)), replace the
prime sums S and T by (μ(q)/φ(q)) times the unweighted integer sums V_I(β) = Σ_{x ∈ I(n)} e(xβ) and
V(β) = Σ_{y ≤ n+2} e(yβ), β = α - a/q. The model Fs(α) is the sum over all arcs containing α of
(μ(q)²/φ(q)²) V_I(β) V(β) K(α). Summing over a gives Ramanujan sums c_q(n + 2j - 2), and the β
integral gives Dirichlet kernel weights, so Re ∫ Fs is a weighted truncated singular series times |I|.
-/

-- child 1 zh: 素数到模型的逼近（Siegel–Walfisz 型输入）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ Fs ≤ Re∫₀¹ 1_𝔐 F + ε·n。Fs 是主弧模型：在 a/q 附近（q ≤ Q = (log₂(n+2))²，半径 Q/(qn)）把素数指数和 S、T 换成 (μ(q)/φ(q)) 乘窗口内全部整数的指数和。因为 q 只到 log 的幂，Siegel–Walfisz 定理给出逼近误差 n/(log n)^A，主弧总测度至多 2Q²/n，故误差为 o(n)。
-- child 1 en: Prime to model approximation (a Siegel–Walfisz type input): for every ε>0 and every large even n, Re∫₀¹ Fs ≤ Re∫₀¹ 1_𝔐 F + ε·n. Fs is the major arc model: near a/q (q ≤ Q = (log₂(n+2))², radius Q/(qn)) the prime sums S and T are replaced by (μ(q)/φ(q)) times the unweighted integer sums over the same ranges. Since q is at most a power of log n, Siegel–Walfisz gives approximation error n/(log n)^A, and the major arcs have total measure at most 2Q²/n, so the error is o(n).
-- child 2 zh: 模型积分下界（奇异级数计算）：对每个 ε>0，充分大的偶数 n 满足 M(n) ≤ 2·Re∫₀¹ Fs + ε·n。对 a 求和得 Ramanujan 和，对 β 积分得 Dirichlet 核权重（q 接近 Q 时约 0.9 到 1.1，均为正），故 Re∫Fs 是加权截断奇异级数乘中心窗长度；它至少约为模 30 局部因子的 0.94 倍，而 M 中素数在模 30 既约类中的分布由素数定理的等差数列版本给出。
-- child 2 en: Model integral lower bound (a singular series computation): for every ε>0 and every large even n, M(n) ≤ 2·Re∫₀¹ Fs + ε·n. Summing over a gives Ramanujan sums and the β integral gives Dirichlet kernel weights (about 0.9 to 1.1 even for q near Q, all positive), so Re∫Fs is a weighted truncated singular series times the window length. It is at least about 0.94 times the mod 30 local factor, while the distribution of the primes in M among reduced classes mod 30 follows from the prime number theorem for progressions.

theorem Conjectures.Cuts.Cut85afb88f5cefeac15a07aee7
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have th : ℕ → ℝ := fun k => if Nat.Prime k then Real.log ↑k else (0 : ℝ);
      have e : ℝ → ℂ := fun x => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have F : ℝ → ℂ := fun α => ((∑ p ∈ I, ↑(th p) * e (↑p * α)) * ∑ q ∈ Finset.range (n + (3 : ℕ)), ↑(th q) * e (↑q * α)) * ∑ j ∈ Finset.range (3 : ℕ), e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * α));
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have Maj : Set ℝ := {α : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |α - ↑a / ↑q| ≤ ↑Q / (↑q * ↑n)};
      have Fs : ℝ → ℂ := fun α => ∑ q ∈ Finset.Icc (1 : ℕ) Q, ∑ a ∈ (Finset.range (q + (1 : ℕ))).filter (fun a => a.Coprime q),
        if |α - ↑a / ↑q| ≤ ↑Q / (↑q * ↑n) then
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ (2 : ℕ) / ((Nat.totient q : ℕ) : ℂ) ^ (2 : ℕ)) *
            (∑ x ∈ I, e (↑x * (α - ↑a / ↑q))) * (∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * (α - ↑a / ↑q))) *
            (∑ j ∈ Finset.range (3 : ℕ), e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * α)))
        else 0;
      (∫ α in (0 : ℝ)..(1 : ℝ), Fs α).re ≤ (∫ α in (0 : ℝ)..(1 : ℝ), Maj.indicator F α).re + ε * ↑n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have th : ℕ → ℝ := fun k => if Nat.Prime k then Real.log ↑k else (0 : ℝ);
      have e : ℝ → ℂ := fun x => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have Fs : ℝ → ℂ := fun α => ∑ q ∈ Finset.Icc (1 : ℕ) Q, ∑ a ∈ (Finset.range (q + (1 : ℕ))).filter (fun a => a.Coprime q),
        if |α - ↑a / ↑q| ≤ ↑Q / (↑q * ↑n) then
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ (2 : ℕ) / ((Nat.totient q : ℕ) : ℂ) ^ (2 : ℕ)) *
            (∑ x ∈ I, e (↑x * (α - ↑a / ↑q))) * (∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * (α - ↑a / ↑q))) *
            (∑ j ∈ Finset.range (3 : ℕ), e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * α)))
        else 0;
      (∑ p ∈ I, ∑ j ∈ Finset.range (3 : ℕ), th p * if (n + (2 : ℕ) * j - (2 : ℕ) - p).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤
        (2 : ℝ) * (∫ α in (0 : ℝ)..(1 : ℝ), Fs α).re + ε * ↑n) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));             have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};             (∑ x13 ∈ x9, ∑ x14 ∈ Finset.range (3 : ℕ), x7 x13 * if (x4 + (2 : ℕ) * x14 - (2 : ℕ) - x13).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x12.indicator x10 x13).re + x1 * ↑x4) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hA := hN₁ n (le_trans (le_max_left _ _) hn) hEven
  have hB := hN₂ n (le_trans (le_max_right _ _) hn) hEven
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp only at hA hB ⊢
  linarith
