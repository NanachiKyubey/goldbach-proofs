import Mathlib

-- Finite-sum assembly adapted from kingsznhone, commit 4ceccf7c, Apache-2.0.
-- The eighth-power boundary separates two nontrivial cofactor ranges.
-- Both estimates below remain analytic obligations.
-- child 1 zh: 在 d 的八次方不超过 N 的偏斜因子区，最坏既约类误差和有任意对数幂节省。
-- child 1 en: The skew range with d to the eighth power at most N has arbitrary logarithmic saving.
-- child 2 zh: 在 d 的八次方大于 N 的中间余因子区，同一误差和有任意对数幂节省。
-- child 2 en: The intermediate cofactor range with d to the eighth power greater than N has arbitrary logarithmic saving.
theorem Conjectures.Cuts.Cutb0fc4cd817295b568bd250f2
    (hSmall : (
      let collarMaxError : ℕ → ℕ → NNReal := fun N q =>
        (Finset.range q).sup fun a => if Nat.Coprime a q then NNReal.mk |∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ)| (abs_nonneg (∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ))) else (0 : NNReal)
      let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta N =>
        let root := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
        let lower := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ beta⌋₊
        ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
          Nat.Prime z.2 ∧ N < z.2 ^ 4 ∧ z.1 ^ 4 ≤ N ∧
            lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
      ∀ (alpha beta : ℝ), 0 < alpha → 0 < beta →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∑ z ∈ (collarPairs beta N).filter (fun z => z.1 ^ 8 ≤ N),
          (collarMaxError N (z.1 * z.2) : ℝ)) ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ alpha))
    (hMedium : (
      let collarMaxError : ℕ → ℕ → NNReal := fun N q =>
        (Finset.range q).sup fun a => if Nat.Coprime a q then NNReal.mk |∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ)| (abs_nonneg (∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ))) else (0 : NNReal)
      let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta N =>
        let root := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
        let lower := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ beta⌋₊
        ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
          Nat.Prime z.2 ∧ N < z.2 ^ 4 ∧ z.1 ^ 4 ≤ N ∧
            lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
      ∀ (alpha beta : ℝ), 0 < alpha → 0 < beta →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∑ z ∈ (collarPairs beta N).filter (fun z => N < z.1 ^ 8),
          (collarMaxError N (z.1 * z.2) : ℝ)) ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ alpha)) :
    (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ (Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10) with Nat.Prime x12.2 ∧ x7 < x12.2 ^ (4 : ℕ) ∧ x12.1 ^ (4 : ℕ) ≤ x7 ∧ x11 < x12.1 * x12.2 ∧ x12.1 * x12.2 ≤ x10, (↑(x9 (x12.1 * x12.2)) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro alpha beta hAlpha hBeta
  classical
  let collarMaxError : ℕ → ℕ → NNReal := fun N q =>
    (Finset.range q).sup fun a => if Nat.Coprime a q then NNReal.mk |∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ)| (abs_nonneg (∑ k ∈ Finset.Ioc (0 : ℕ) N with k % q = a, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (N : ℝ) / (q.totient : ℝ))) else (0 : NNReal)
  let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta N =>
    let root := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
    let lower := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ beta⌋₊
    ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
      Nat.Prime z.2 ∧ N < z.2 ^ 4 ∧ z.1 ^ 4 ≤ N ∧
        lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
  obtain ⟨Cs, hCs, Ns, hSmallBound⟩ := hSmall alpha beta hAlpha hBeta
  obtain ⟨Cm, hCm, Nm, hMediumBound⟩ := hMedium alpha beta hAlpha hBeta
  refine ⟨Cs + Cm, add_pos hCs hCm, max Ns Nm, ?_⟩
  intro N hN
  have hNs : Ns ≤ N := le_trans (le_max_left _ _) hN
  have hNm : Nm ≤ N := le_trans (le_max_right _ _) hN
  have hs := hSmallBound N hNs
  have hm := hMediumBound N hNm
  change
    (∑ z ∈ collarPairs beta N, (collarMaxError N (z.1 * z.2) : ℝ)) ≤
      (Cs + Cm) * (N : ℝ) / Real.log (N : ℝ) ^ alpha
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (collarPairs beta N)
    (fun z : ℕ × ℕ => z.1 ^ 8 ≤ N)
    (fun z => (collarMaxError N (z.1 * z.2) : ℝ))
  have hrest :
      (∑ z ∈ (collarPairs beta N).filter (fun z => ¬ z.1 ^ 8 ≤ N),
        (collarMaxError N (z.1 * z.2) : ℝ)) ≤
      Cm * (N : ℝ) / Real.log (N : ℝ) ^ alpha := by
    simpa only [not_le] using hm
  rw [← hsplit]
  calc
    _ ≤ Cs * (N : ℝ) / Real.log (N : ℝ) ^ alpha +
        Cm * (N : ℝ) / Real.log (N : ℝ) ^ alpha := add_le_add hs hrest
    _ = (Cs + Cm) * (N : ℝ) / Real.log (N : ℝ) ^ alpha := by ring
