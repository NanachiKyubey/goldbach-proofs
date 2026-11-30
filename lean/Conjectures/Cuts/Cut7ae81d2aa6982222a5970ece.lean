import Mathlib

/- 拆题说明（中文）

父题 L-goldbach-cut-35d05a47eb26f61a1d223d68 要求：在二进带
[k/4+1, k/2] 上，N = 2^k 的中央窗口加权素数对质量至少是 常数 * 带宽 * 2^k。

本拆法把该下界拆成三块互补的独立前提。

前提一（窗口外的质量占比）：带内各移位 j 的中央窗口外质量之和不超过
全窗口质量之和的 9/10，即中央窗口本身至少占全质量的 1/10。

前提二（二进移位族的均值 Hardy-Littlewood 输入）：带内全窗口质量之和
至少是显式主项 sum_j (2^k - 2^j) 的一半。这是真正的解析核心。

前提三（显式主项的二进带下界）：带内 sum_j (2^k - 2^j) 至少是 k * 2^k / 16。
这一条只涉及整除取整的初等记账。

组合方式：设 A 为带内全窗口质量之和，B 为带内中央窗口质量之和。
前提一给出 A - B <= 9A/10，故 B >= A/10。
前提二给出 A >= M/2，其中 M = sum_j (2^k - 2^j)。
前提三给出 M >= k * 2^k / 16。
于是 B >= k * 2^k / 320；而带宽 card <= k，取常数 1/320 即得父题。

Cut rationale (English)

Premise 1 is the sieve-side statement that the central window keeps a fixed share
of the weighted mass. Premise 2 is the analytic core, an averaged
Hardy-Littlewood input over the dyadic shift family. Premise 3 is elementary
bookkeeping for the explicit main term. Their conjunction yields the frozen
parent statement with the explicit constant 1/320.
-/

theorem Conjectures.Cuts.Cut7ae81d2aa6982222a5970ece
    (h1 : ∀ k : ℕ, (10 : ℕ) ^ (6 : ℕ) ≤ k →
      let dlog : ℕ → ℝ := fun m => if Nat.Prime m then Real.log (m : ℝ) else (0 : ℝ)
      let full : ℕ → ℝ := fun n =>
        ∑ m ∈ Finset.range (n + (1 : ℕ)), dlog m * dlog (n - m)
      let cent : ℕ → ℝ := fun n =>
        ∑ m ∈ Finset.range (n + (1 : ℕ)) with n ≤ (3 : ℕ) * m ∧ (3 : ℕ) * m ≤ (2 : ℕ) * n,
          dlog m * dlog (n - m)
      let band : Finset ℕ := Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))
      ∑ j ∈ band,
          (full ((2 : ℕ) ^ k - (2 : ℕ) ^ j) - cent ((2 : ℕ) ^ k - (2 : ℕ) ^ j))
        ≤ (9 / 10 : ℝ) * ∑ j ∈ band, full ((2 : ℕ) ^ k - (2 : ℕ) ^ j))
    (h2 : ∀ k : ℕ, (10 : ℕ) ^ (6 : ℕ) ≤ k →
      let dlog : ℕ → ℝ := fun m => if Nat.Prime m then Real.log (m : ℝ) else (0 : ℝ)
      let full : ℕ → ℝ := fun n =>
        ∑ m ∈ Finset.range (n + (1 : ℕ)), dlog m * dlog (n - m)
      let band : Finset ℕ := Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))
      (1 / 2 : ℝ) * ∑ j ∈ band, ((2 : ℝ) ^ k - (2 : ℝ) ^ j)
        ≤ ∑ j ∈ band, full ((2 : ℕ) ^ k - (2 : ℕ) ^ j))
    (h3 : ∀ k : ℕ, (2 : ℕ) ≤ k →
      let band : Finset ℕ := Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))
      (k : ℝ) * (2 : ℝ) ^ k / 16 ≤ ∑ j ∈ band, ((2 : ℝ) ^ k - (2 : ℝ) ^ j)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ),   (0 : ℝ) < x3 ∧     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (6 : ℕ) ≤ x5 →             have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ));             x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9)) := by
  classical
  refine ⟨1 / 320, by norm_num, 2, ?_⟩
  intro k hk hk6
  have c1 := h1 k hk6
  have c2 := h2 k hk6
  have c3 := h3 k hk
  dsimp only at c1 c2 c3
  rw [Finset.sum_sub_distrib] at c1
  have hcard : ((Finset.Icc (k / 4 + 1) (k / 2)).card : ℝ) ≤ (k : ℝ) := by
    have hsub : Finset.Icc (k / 4 + 1) (k / 2) ⊆ Finset.Icc 1 (k / 2) := by
      intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    have hle : (Finset.Icc (k / 4 + 1) (k / 2)).card ≤ k / 2 := by
      calc (Finset.Icc (k / 4 + 1) (k / 2)).card ≤ (Finset.Icc 1 (k / 2)).card :=
            Finset.card_le_card hsub
        _ = k / 2 := by simp
    exact_mod_cast le_trans hle (Nat.div_le_self k 2)
  have hstep : (1 / 320 : ℝ) * (Finset.Icc (k / 4 + 1) (k / 2)).card * (2 : ℝ) ^ k
      ≤ (1 / 320 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k := by
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard hp]
  linarith [c1, c2, c3, hstep]
