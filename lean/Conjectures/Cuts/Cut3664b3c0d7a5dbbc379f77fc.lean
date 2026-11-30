import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Cut of L-goldbach-cut-63daabae123d51b284d2d8e1 (three-target representation lower bound
against the major arc model) through the singular series.

S_n(m) is the Euler product of the binary local factors over the primes p ≤ n + 2: the factor
is 1 + 1/(p - 1) when p divides m and 1 - 1/(p - 1)^2 otherwise (so the factor at 2 is 2 for
even m). Up to O(1/n) it is the Hardy-Littlewood singular series of m. Child 1 compares the
model integral with |I| times the singular series; it involves no primes beyond the local
factors. Child 2 is the classical Hardy-Littlewood lower bound for the three targets
n - 2, n, n + 2 with the first prime in the central window I.
-/

-- child 1 zh: 主弧模型不超过奇异级数（初等，单侧）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ Fs ≤ |I|·Σ_{j<3} S_n(n+2j−2) + ε·n，S_n(m) = ∏_{p≤n+2}(p|m 时 1+1/(p−1)，否则 1−1/(p−1)²)。由已核验的恒等式，Re∫₀¹ Fs/|I| 是 q ≤ Q 的截断奇异级数乘 Dirichlet 核权重（约 0.96 到 1.15），数值上它比完整奇异级数至多大 O(1/log Q)。
-- child 1 en: The major arc model is at most the singular series (elementary, one-sided): for every ε>0 and every large even n, Re∫₀¹ Fs ≤ |I|·Σ_{j<3} S_n(n+2j−2) + ε·n with S_n(m) = ∏_{p≤n+2}(1+1/(p−1) if p|m, else 1−1/(p−1)²). By verified identities Re∫₀¹ Fs/|I| is the singular series truncated at q ≤ Q with Dirichlet kernel weights (about 0.96 to 1.15); numerically it exceeds the full singular series by at most O(1/log Q).
-- child 2 zh: 三目标 Hardy–Littlewood 下界（经典核心）：对每个 ε>0，充分大的偶数 n 满足 |I|·Σ_{j<3} S_n(n+2j−2) ≤ Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x) + ε·n，其中 θ(k) = [k 素数]·log k，I 是中心窗 [n/3, 2n/3]。
-- child 2 en: Hardy–Littlewood lower bound for three targets (the classical core): for every ε>0 and every large even n, |I|·Σ_{j<3} S_n(n+2j−2) ≤ Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x) + ε·n, where θ(k) = [k prime]·log k and I is the central window [n/3, 2n/3].

theorem Conjectures.Cuts.Cut3664b3c0d7a5dbbc379f77fc
    (h₁ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x10 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
        have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ Finset.Icc (1 : ℕ) x10, ∑ x13 ∈ Finset.range (x12 + (1 : ℕ)) with x13.Coprime x12, if |x11 - ↑x13 / ↑x12| ≤ ↑x10 / (↑x12 * ↑x4) then ((↑(ArithmeticFunction.moebius x12) ^ (2 : ℕ) / ↑x12.totient ^ (2 : ℕ) * ∑ x14 ∈ x9, x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x14 - (2 : ℕ)) * x11)) else (0 : ℂ);
        have x15 : ℕ → ℝ := fun (x15 : ℕ) => ∏ x16 ∈ (Finset.range (x4 + (3 : ℕ))).filter Nat.Prime, (if x16 ∣ x15 then (1 : ℝ) + 1 / ((x16 : ℝ) - 1) else (1 : ℝ) - 1 / ((x16 : ℝ) - 1) ^ (2 : ℕ));
        (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x12).re ≤ ↑x9.card * ∑ x12 ∈ Finset.range (3 : ℕ), x15 (x4 + (2 : ℕ) * x12 - (2 : ℕ)) + x1 * ↑x4))
    (h₂ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x15 : ℕ → ℝ := fun (x15 : ℕ) => ∏ x16 ∈ (Finset.range (x4 + (3 : ℕ))).filter Nat.Prime, (if x16 ∣ x15 then (1 : ℝ) + 1 / ((x16 : ℝ) - 1) else (1 : ℝ) - 1 / ((x16 : ℝ) - 1) ^ (2 : ℕ));
        ↑x9.card * ∑ x12 ∈ Finset.range (3 : ℕ), x15 (x4 + (2 : ℕ) * x12 - (2 : ℕ)) ≤ ∑ x12 ∈ Finset.range (3 : ℕ), ∑ x13 ∈ x9, x7 x13 * x7 (x4 + (2 : ℕ) * x12 - (2 : ℕ) - x13) + x1 * ↑x4)) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ Finset.Icc (1 : ℕ) x10, ∑ x13 ∈ Finset.range (x12 + (1 : ℕ)) with x13.Coprime x12, if |x11 - ↑x13 / ↑x12| ≤ ↑x10 / (↑x12 * ↑x4) then ((↑(ArithmeticFunction.moebius x12) ^ (2 : ℕ) / ↑x12.totient ^ (2 : ℕ) * ∑ x14 ∈ x9, x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x14 - (2 : ℕ)) * x11)) else (0 : ℂ);             (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x12).re ≤ ∑ x12 ∈ Finset.range (3 : ℕ), ∑ x13 ∈ x9, x7 x13 * x7 (x4 + (2 : ℕ) * x12 - (2 : ℕ) - x13) + x1 * ↑x4) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hev
  have hA := hN₁ n (le_trans (le_max_left _ _) hn) hev
  have hB := hN₂ n (le_trans (le_max_right _ _) hn) hev
  dsimp only at hA hB ⊢
  linarith
