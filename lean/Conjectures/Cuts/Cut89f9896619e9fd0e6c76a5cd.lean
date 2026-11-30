import Mathlib
import Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68

-- child 1 en: Bound a high even Fourier moment of integers with no adjacent equal digits, uniformly in the word length.
-- child 1 zh: 对相邻数字不同的整数集，证明在所有字长上一致成立的傅里叶高偶次矩界。
-- child 2 en: Locate words of length at least two away from zero and bound the proportion divisible by any modulus.
-- child 2 zh: 证明至少两位的词与零的距离下界，并估计所有字长下被给定模数整除的词所占比例。
-- child 3 en: Deduce a power saving for Goldbach exceptions in finite sets from support, population, multiples and high Fourier moments.
-- child 3 zh: 由有限集的支撑、基数、倍数分布和傅里叶高次矩，推出哥德巴赫例外数的幂次节省。

theorem Conjectures.Cuts.Cut89f9896619e9fd0e6c76a5cd
    (h_moment :
      let e : ℕ → ℝ → ℂ := fun n t =>
        Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      let A : ℕ → Finset ℕ := fun j =>
        {n ∈ Finset.range (b ^ (j + 1)) |
          (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, ‖∑ n ∈ A j, e n t‖ ^ (2 * s)) ≤
          K * ((A j).card : ℝ) ^ (2 * s) * ((b ^ (j + 1) : ℕ) : ℝ) ^ (-1 + ε))
    (h_geometry :
      ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      let A : ℕ → Finset ℕ := fun j =>
        {n ∈ Finset.range (b ^ (j + 1)) |
          (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
      (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) ∧
      (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
        (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)))
    (h_transfer :
      let e : ℕ → ℝ → ℂ := fun n t =>
        Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      let bad : ℕ → Prop := fun n =>
        Even n ∧ ¬ ∃ p < n + 1, Nat.Prime p ∧ Nat.Prime (n - p)
      ∀ b d : ℕ, 2 ≤ b → 3 ≤ d → d ≤ b → ∀ A : ℕ → Finset ℕ,
      (∀ j, A j ⊆ Finset.range (b ^ (j + 1))) →
      (∀ j, (A j).card = d * (d - 1) ^ j) →
      (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) →
      (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
        (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)) →
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, ‖∑ n ∈ A j, e n t‖ ^ (2 * s)) ≤
          K * ((A j).card : ℝ) ^ (2 * s) * ((b ^ (j + 1) : ℕ) : ℝ) ^ (-1 + ε)) →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, (∑ n ∈ A j, e n t) *
          (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ Finset.range (b ^ (j + 1)) with bad n, e n t)).re ≤
          C * (1 + (↑(d * (d - 1) ^ j) : ℝ)) ^ (1 - δ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9)) := by
  intro e P bad b hb D hDb hd
  classical
  let A : ℕ → Finset ℕ := fun j =>
    {n ∈ Finset.range (b ^ (j + 1)) |
      (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
      ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
  have htwo : 2 ≤ D.card := by omega
  have hdb : D.card ≤ b := by simpa using Finset.card_le_card hDb
  have hsub : ∀ j, A j ⊆ Finset.range (b ^ (j + 1)) := fun _ => Finset.filter_subset _ _
  have hpop : ∀ j, (A j).card = D.card * (D.card - 1) ^ j := fun j =>
    (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hDb htwo j).2
  obtain ⟨haway, hdiv⟩ := h_geometry b hb D hDb hd
  obtain ⟨δ, C, hδ, hδ1, hC, hbound⟩ :=
    h_transfer b D.card hb hd hdb A hsub hpop haway hdiv (h_moment b hb D hDb hd)
  refine ⟨δ, C, hδ, hδ1, hC, fun j => ?_⟩
  have hpoly : ∀ t : ℝ, (∑ n ∈ A j, e n t) = ∑ a ∈ D, P b D j a t :=
    (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hDb htwo j).1
  simp_rw [← hpoly]
  exact hbound j
