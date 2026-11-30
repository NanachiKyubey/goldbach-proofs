import Mathlib

-- Numerical comparisons by 95Ya6 motivated retaining both semiprime conditions in the nearby counts.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/3819

-- child 1 en: Over the next floor(sqrt(n)) even targets, bound the total oriented semiprime-pair count divided by the sum of the targets' own terminal sieve volumes by 3/40, eventually for every even n.
-- child 1 zh: 在每个充分大偶数之后的连续 floor(sqrt(n)) 个偶数上，定向半素数对计数之和除以各目标自身的终筛体积之和，至多为 3/40。
-- child 2 en: At each sufficiently large even target, bound the excess of the oriented count over the nearby volume-normalized average times the target's own volume by 9/2000 of that volume.
-- child 2 zh: 对每个充分大的偶数，将相邻偶数窗口的计数与体积总量之比乘回本点体积，证明本点定向计数超出这一预测的部分至多为本点体积的 9/2000。

theorem Conjectures.Cuts.Cut1dd1f4a183e592bc5b9ff744
    (havg : let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) (2*n / 3)
      let V := fun n : ℕ => ((I n).card : ℝ) * n.totient / n *
        ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
      let R := fun (n : ℕ) (δ η : ℝ) =>
        (((I n).filter fun t =>
          let a := t.minFac
          let b := (n-t).minFac
          let L := ⌊(n : ℝ) ^ (2/5 : ℝ)⌋₊
          let U := ⌊(n : ℝ) ^ (1/2 - δ)⌋₊
          a.Prime ∧ (t/a).Prime ∧ b.Prime ∧ ((n-t)/b).Prime ∧
            L < a ∧ L < b ∧ a ≤ U ∧ b ≤ U ∧ (b : ℝ) * (n : ℝ)^η < a).card : ℝ)
      let shift := fun n j : ℕ => n + 2*(j+1)
      let avg := fun (n : ℕ) (δ η : ℝ) =>
        (∑ j ∈ Finset.range n.sqrt, R (shift n j) δ η) /
          (∑ j ∈ Finset.range n.sqrt, V (shift n j))
      ∀ δ η : ℝ, 0 < δ → δ < 1/10 → 0 < η →
        ∃ M : ℕ, ∀ n ≥ M, Even n → avg n δ η ≤ 3/40)
    (hdev : let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) (2*n / 3)
      let V := fun n : ℕ => ((I n).card : ℝ) * n.totient / n *
        ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
      let R := fun (n : ℕ) (δ η : ℝ) =>
        (((I n).filter fun t =>
          let a := t.minFac
          let b := (n-t).minFac
          let L := ⌊(n : ℝ) ^ (2/5 : ℝ)⌋₊
          let U := ⌊(n : ℝ) ^ (1/2 - δ)⌋₊
          a.Prime ∧ (t/a).Prime ∧ b.Prime ∧ ((n-t)/b).Prime ∧
            L < a ∧ L < b ∧ a ≤ U ∧ b ≤ U ∧ (b : ℝ) * (n : ℝ)^η < a).card : ℝ)
      let shift := fun n j : ℕ => n + 2*(j+1)
      let avg := fun (n : ℕ) (δ η : ℝ) =>
        (∑ j ∈ Finset.range n.sqrt, R (shift n j) δ η) /
          (∑ j ∈ Finset.range n.sqrt, V (shift n j))
      ∀ δ η : ℝ, 0 < δ → δ < 1/10 → 0 < η →
        ∃ M : ℕ, ∀ n ≥ M, Even n → R n δ η - avg n δ η * V n ≤ 9/2000 * V n) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x14) := by
  intro I C S V U L T δ η hδ hδ' hη
  obtain ⟨M, hm⟩ := havg δ η hδ hδ' hη
  obtain ⟨K, hk⟩ := hdev δ η hδ hδ' hη
  refine ⟨max M K, ?_⟩
  intro n hn hev
  have hm' := hm n ((le_max_left _ _).trans hn) hev
  have hk' := hk n ((le_max_right _ _).trans hn) hev
  have hv : 0 ≤ V n := by
    dsimp only [V]
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro p hp
    have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp2
    have hp0 : (0:ℝ) < p := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hcard : ((T n δ η).filter (fun t => L n < (n-t).minFac)).card ≤
      ((I n).filter fun t =>
        let a := t.minFac
        let b := (n-t).minFac
        a.Prime ∧ (t/a).Prime ∧ b.Prime ∧ ((n-t)/b).Prime ∧
          L n < a ∧ L n < b ∧ a ≤ U n δ ∧ b ≤ U n δ ∧ (b:ℝ)*(n:ℝ)^η < a).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htT, hLb⟩ := Finset.mem_filter.mp ht
    obtain ⟨htS, haU, hbU, hLa, hsep⟩ := Finset.mem_filter.mp htT
    obtain ⟨htI, ⟨_, ha, hqa⟩, _, hb, hqb⟩ := Finset.mem_filter.mp htS
    exact Finset.mem_filter.mpr ⟨htI, ha, hqa, hb, hqb, hLa, hLb, haU, hbU, hsep⟩
  have hmain := mul_le_mul_of_nonneg_right hm' hv
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hcard
  linarith only [hmain, hk', hreal]
