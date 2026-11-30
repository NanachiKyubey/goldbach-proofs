import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith.Frontend

-- child 1 zh: 以独立保留概率抽样后按样本量分组；扣除至多两个点及全集这两种端点，严格的期望余量保证一个合格的真子集样本量。
-- child 1 en: Condition independent retention on the sample size. A strict surplus after accounting for sizes below three and for the full set gives a proper size with the stated hypergeometric losses.
-- child 2 zh: 在无界网格中构造只有纤维和斜三元组期望损失的点集；此几何增益不假定固定样本量。
-- child 2 en: Obtain an unbounded family of grids with a Bernoulli gain after row, column and oblique losses, without assuming a fixed sample size.

theorem Conjectures.Cuts.Cutc21186013ce15b8be20a91e4
    (sample : ∀ (n : ℕ) (S : Finset (ℕ × ℕ)) (ρ h : ℝ),
      let b : ℕ := (((S ×ˢ S) ×ˢ S).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - z.1.1.1) * ((z.2.2 : ℤ) - z.1.1.2) =
          ((z.1.2.2 : ℤ) - z.1.1.2) * ((z.2.1 : ℤ) - z.1.1.1))).card
      let deg (π : ℕ × ℕ → ℕ) (i : ℕ) : ℕ := (S.filter (fun p => π p = i)).card
      let u (t : ℕ) : ℝ := (t : ℝ) * ρ - 2 + 2 * (1 - ρ) ^ t + (t : ℝ) * ρ * (1 - ρ) ^ (t - 1)
      let W (k t : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1),
        (j - 2) * (t.choose j * (S.card - t).choose (k - j))
      (∀ p ∈ S, p.1 < n ∧ p.2 < n) → 4 ≤ S.card → 0 < ρ → ρ < 1 → 2 ≤ h →
      h + ρ / (1 - ρ) <
        ρ * (S.card : ℝ) - (∑ i ∈ Finset.range n, u (deg Prod.fst i)) -
          (∑ i ∈ Finset.range n, u (deg Prod.snd i)) - ρ ^ 3 * (b : ℝ) →
      ∃ k : ℕ, 3 ≤ k ∧ k < S.card ∧
        h * (S.card.choose k : ℝ) +
          ((((∑ i ∈ Finset.range n, W k (deg Prod.fst i)) +
             (∑ i ∈ Finset.range n, W k (deg Prod.snd i)) +
             b * (S.card - 3).choose (k - 3)) : ℕ) : ℝ) ≤ (k : ℝ) * (S.card.choose k : ℝ))
    (geometry :
      let gain (ρ : ℝ) (n : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
        let b : ℕ := (((S ×ˢ S) ×ˢ S).filter (fun z =>
          z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
            ((z.1.2.1 : ℤ) - z.1.1.1) * ((z.2.2 : ℤ) - z.1.1.2) =
            ((z.1.2.2 : ℤ) - z.1.1.2) * ((z.2.1 : ℤ) - z.1.1.1))).card
        let deg (π : ℕ × ℕ → ℕ) (i : ℕ) : ℕ := (S.filter (fun p => π p = i)).card
        let u (t : ℕ) : ℝ := (t : ℝ) * ρ - 2 + 2 * (1 - ρ) ^ t + (t : ℝ) * ρ * (1 - ρ) ^ (t - 1)
        ρ * (S.card : ℝ) - (∑ i ∈ Finset.range n, u (deg Prod.fst i)) -
          (∑ i ∈ Finset.range n, u (deg Prod.snd i)) - ρ ^ 3 * (b : ℝ)
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
        ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧ 4 ≤ S.card ∧
          ((3 / 2 : ℝ) + 2 * η) * (n : ℝ) ≤ gain ρ n S) :
    (have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ)) := by
  dsimp only
  obtain ⟨ρ, hρ, hρ₁, η, hη, largeSets⟩ := geometry
  refine ⟨η, hη, ?_⟩
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt ((ρ / (1 - ρ)) / η)
  obtain ⟨n, hn, S, hgrid, hfour, hgain⟩ := largeSets (max (max N 2) M)
  have hNn : N < n := ((le_max_left N 2).trans (le_max_left (max N 2) M)).trans_lt hn
  have htwo : 2 ≤ n := ((le_max_right N 2).trans (le_max_left (max N 2) M)).trans hn.le
  have hMn : (M : ℝ) < (n : ℝ) := Nat.cast_lt.mpr ((le_max_right (max N 2) M).trans_lt hn)
  have hgap : ρ / (1 - ρ) < η * (n : ℝ) := (div_lt_iff₀' hη).mp (hM.trans hMn)
  have htwoR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast htwo
  have hηn : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg n)
  have hsample : (2 : ℝ) ≤ (3 / 2 + η) * (n : ℝ) := by linarith only [htwoR, hηn]
  have hmargin : ((3 / 2 : ℝ) + η) * (n : ℝ) + ρ / (1 - ρ) <
      (3 / 2 + 2 * η) * (n : ℝ) := by linarith only [hgap]
  obtain ⟨k, hk, hkm, hW⟩ := sample n S ρ ((3 / 2 + η) * (n : ℝ))
    hgrid hfour hρ hρ₁ hsample (hmargin.trans_le hgain)
  exact ⟨n, hNn, S, k, hgrid, hk, hkm, hW⟩
