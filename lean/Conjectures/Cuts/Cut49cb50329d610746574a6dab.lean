import Mathlib

-- child 1 zh: 对任意有限目标集，以 j/k 为数字取一概率，用二项分布众数控制固定重量层命中数。
-- child 1 en: Bound fixed weight hits of any finite set by its biased digit probability times the layer size and k+1, using the binomial mode.
-- child 2 zh: 在中央参数 j/k 的独立数字模型下，对真实哥德巴赫例外集的命中概率关于位数一致指数衰减。
-- child 2 en: Prove uniform exponential decay in the digit length for the biased Bernoulli mass of actual Goldbach exceptions at central parameters.
-- child 3 zh: 用二项式系数的指数上界把位数上的几何衰减转成层大小的幂节省，吸收条件化的线性损失。
-- child 3 en: Absorb the linear conditioning cost and convert geometric decay in the length into a power saving in the binomial layer size.

theorem Conjectures.Cuts.Cut49cb50329d610746574a6dab (h₁ : ∀ b k j : ℕ, j ≤ k → ∀ R : Finset ℕ,
        let p : ℝ := (j : ℝ) / (k : ℝ)
        let layer := (Finset.range k).powersetCard j
        (((layer.filter (fun s => (∑ i ∈ s, b ^ i) ∈ R)).card : ℕ) : ℝ) ≤
          ((k : ℝ) + 1) * (k.choose j : ℝ) * (∑ s ∈ (Finset.range k).powerset.filter (fun s => (∑ i ∈ s, b ^ i) ∈ R),
                p ^ s.card * (1 - p) ^ (k - s.card)))
    (h₂ : ∀ b : ℕ, 2 ≤ b →
        ∃ ρ D : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < D ∧
          ∀ k j : ℕ, k ≤ 4*j → 4*j ≤ 3*k → ∀ R : Finset ℕ,
            (∀ n ∈ R, Even n ∧ ¬ ∃ x y : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ x + y = n) →
            let p : ℝ := (j : ℝ) / (k : ℝ)
            (∑ s ∈ (Finset.range k).powerset.filter (fun s => (∑ i ∈ s, b ^ i) ∈ R),
                p ^ s.card * (1 - p) ^ (k - s.card)) ≤ D * ρ ^ k)
    (h₃ : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ,
          ((k : ℝ) + 1) * (k.choose j : ℝ) * ρ ^ k ≤
            C * (1 + (k.choose j : ℝ)) ^ (1 - δ)) : (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         x3 < (1 : ℝ) ∧           (0 : ℝ) < x4 ∧             ∀ (x5 x6 : ℕ),               x5 ≤ (4 : ℕ) * x6 →                 (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 →                   ∀ (x9 : Finset ℕ),                     (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) →                       have x11 : Finset (Finset ℕ) := Finset.powersetCard x6 (Finset.range x5);                       ↑{x12 ∈ x11 | ∑ x13 ∈ x12, x1 ^ x13 ∈ x9}.card ≤ x4 * ((1 : ℝ) + ↑(x5.choose x6)) ^ ((1 : ℝ) - x3)) := by
  intro b hb
  obtain ⟨ρ, D, hρ, hρ1, hD, hmass⟩ := h₂ b hb
  obtain ⟨δ, C, hδ, hδ1, hC, habsorb⟩ := h₃ ρ hρ hρ1
  refine ⟨δ, D * C, hδ, hδ1, mul_pos hD hC, ?_⟩
  intro k j hlow hhigh R hR
  have hj : j ≤ k := by omega
  have hscale : 0 ≤ ((k : ℝ) + 1) * (k.choose j : ℝ) := by positivity
  calc
    _ ≤ _ := h₁ b k j hj R
    _ ≤ ((k : ℝ) + 1) * (k.choose j : ℝ) * (D * ρ ^ k) :=
      mul_le_mul_of_nonneg_left (hmass k j hlow hhigh R hR) hscale
    _ = D * (((k : ℝ) + 1) * (k.choose j : ℝ) * ρ ^ k) := by ring
    _ ≤ D * (C * (1 + (k.choose j : ℝ)) ^ (1 - δ)) :=
      mul_le_mul_of_nonneg_left (habsorb k j) hD.le
    _ = _ := by ring
