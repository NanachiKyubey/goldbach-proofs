import Mathlib

-- child 1 zh: 对每个 n≥16384，令 k 为 n 的整数二进对数。证明其对数平方短窗容纳一个完整的长度为 29k² 的对齐块，并比较两种尺度。
-- child 1 en: For each integer start at least 16384, fit a full aligned block of length 29k squared into its logarithmic window and compare the two scales, with k the integer base-two logarithm.
-- child 2 zh: 在每个 k≥14 的指定二进尺度对齐块中，两奇素数之和的不同目标数至少为一加上 a k² 的下取整，其中 a 是统一的正常数。
-- child 2 en: On each indicated aligned block at dyadic scale k at least 14, bound distinct sums of two odd primes below by one plus the floor of a fixed positive multiple of k squared.

theorem Conjectures.Cuts.Cut83a540eae9549210c4dd9465
    (geometry : ∀ n : ℕ, 16384 ≤ n →
      let k := Nat.log 2 n
      let L := 29 * k^2
      14 ≤ k ∧ (Real.log (n : ℝ))^2 ≤ (k : ℝ)^2 ∧
        ∃ j : ℕ, 2^k < j*L ∧ j*L < 2^(k+1) + L ∧
          n < j*L ∧ (j+1)*L ≤ ⌊(n : ℝ) + 123*(Real.log (n : ℝ))^2⌋₊)
    (density : ∃ a : ℝ, 0 < a ∧ ∀ k j : ℕ, 14 ≤ k →
      let L := 29 * k^2
      2^k < j*L → j*L < 2^(k+1) + L →
        1 + ⌊a * (k : ℝ)^2⌋₊ ≤
          ((Finset.Ioc (j*L) ((j+1)*L)).filter (fun m =>
            0 < ((Finset.range (m+1)).filter (fun p =>
              Nat.Prime p ∧ Odd p ∧ Nat.Prime (m-p) ∧ Odd (m-p))).card)).card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) := by
  classical
  obtain ⟨a, ha, blocks⟩ := density
  refine ⟨a, ha, ?_⟩
  intro n hn
  let k := Nat.log 2 n
  let L := 29 * k^2
  obtain ⟨hk, hlog, j, hjlo, hjhi, hstart, hend⟩ := geometry n hn
  have hscore : ⌊a * (Real.log (n : ℝ))^2⌋₊ ≤ ⌊a * (k : ℝ)^2⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlog ha.le)
  refine (Nat.add_le_add_left hscore 1).trans ((blocks k j hk hjlo hjhi).trans ?_)
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmem, hrep⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hstart.trans hmlo, hmhi.trans hend⟩, hrep⟩
