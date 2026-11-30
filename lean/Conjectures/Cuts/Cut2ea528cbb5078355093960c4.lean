import Mathlib

open Finset

-- child 1 zh: 给每个合格逼近构造距原频率至多 1/N 的既约中心 b/r，同时保持 B≤2r 与 Br≤2N，并用此中心的端点平方与前缀平方平均控制任意复权指数和。
-- child 1 en: Find a reduced center within 1/N of each admissible phase with B at most 2r and Br at most 2N. For arbitrary complex coefficients control the squared sum there at the original phase by the endpoint and mean squared initial segments at this same center.
-- child 2 zh: 在 N 的平方根以下，针对 2r 大于 N 的 9/20 次幂的既约分母，仅在精确有理点控制素数傅里叶和的端点平方与前缀平方平均之和，预算为 N 的 2+δ 次幂除以 r。
-- child 2 en: At exact reduced centers below or at the square-root denominator, with 2r above N to the power 9/20, bound the endpoint square plus the averaged initial-segment squares by N to the power 2+δ divided by r.
-- child 3 zh: 在 N 的平方根以上且 r 乘以 N 的 9/20 次幂小于 2N 的既约分母，仅在精确有理点控制同一素数端点及前缀能量，预算为 r 乘以 N 的 1+δ 次幂。
-- child 3 en: At exact reduced centers above the square-root denominator, with r times N to the power 9/20 below 2N, bound the endpoint square plus the averaged initial-segment squares by r times N to the power 1+δ.
theorem Conjectures.Cuts.Cut2ea528cbb5078355093960c4
    (hTransfer :
      let F := fun (c : ℕ → ℂ) (m : ℕ) (t : ℝ) =>
        ∑ j ∈ Finset.range m, c j * Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
      ∀ n q : ℕ, 2 ≤ n → 0 < q → q ^ 2 ≤ n → ∀ (a : ℤ) (x : ℝ),
        a.natAbs.Coprime q → |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n) →
        let B := max (q : ℝ) ((q : ℝ) * n * |x - (a : ℝ) / q|)
        ∃ (r : ℕ) (b : ℤ), 0 < r ∧ b.natAbs.Coprime r ∧
          |x - (b : ℝ) / r| ≤ 1 / (n : ℝ) ∧ B ≤ 2 * r ∧ B * r ≤ 2 * n ∧
          ∀ c : ℕ → ℂ, let t := (b : ℝ) / r
            ‖F c n x‖ ^ 2 ≤ (2 + 8 * Real.pi ^ 2) *
              (‖F c n t‖ ^ 2 + (∑ k ∈ Finset.range (n - 1), ‖F c (k + 1) t‖ ^ 2) / n))
    (hShort :
      let P := fun (m : ℕ) (t : ℝ) => ∑ j ∈ (Finset.range m).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → 2 ≤ n → 0 < r →
        r ^ 2 ≤ n → (n : ℝ) ^ (9 / 20 : ℝ) < 2 * r →
        ∀ b : ℤ, b.natAbs.Coprime r →
          let t := (b : ℝ) / r
          ‖P n t‖ ^ 2 + (∑ k ∈ Finset.range (n - 1), ‖P (k + 1) t‖ ^ 2) / n ≤
            (n : ℝ) ^ δ * ((n : ℝ) ^ 2 / r))
    (hLong :
      let P := fun (m : ℕ) (t : ℝ) => ∑ j ∈ (Finset.range m).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → 2 ≤ n → 0 < r →
        n < r ^ 2 → (n : ℝ) ^ (9 / 20 : ℝ) * r < 2 * n →
        ∀ b : ℤ, b.natAbs.Coprime r →
          let t := (b : ℝ) / r
          ‖P n t‖ ^ 2 + (∑ k ∈ Finset.range (n - 1), ‖P (k + 1) t‖ ^ 2) / n ≤
            (n : ℝ) ^ δ * ((n : ℝ) * r)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ↑x4 ^ (9 / 20 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro η hη
  let C : ℝ := 2 + 8 * Real.pi ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have grows : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (grows.eventually_ge_atTop (8 * C))
  obtain ⟨S, hS⟩ := hShort η hη
  obtain ⟨U, hU⟩ := hLong η hη
  refine ⟨max T (max S U), ?_⟩
  intro n q hn hn2 a x hq hq2 hcop hwidth _ hband
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp : 0 ≤ (n : ℝ) ^ η := Real.rpow_nonneg hnr.le _
  let B := max (q : ℝ) ((q : ℝ) * n * |x - (a : ℝ) / q|)
  have hB : 0 < B := (show (0 : ℝ) < q by exact_mod_cast hq).trans_le (le_max_left _ _)
  change (n : ℝ) ^ (9 / 20 : ℝ) < B at hband
  let P (m : ℕ) (t : ℝ) := ∑ j ∈ (range m).filter Nat.Prime,
    ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
  let c (j : ℕ) : ℂ := if j.Prime then ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) else 0
  have form (m : ℕ) (t : ℝ) : (∑ j ∈ range m, c j *
      Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)) = P m t := by
    unfold P
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.Prime <;> simp [c, hj]
  obtain ⟨r, b, hr, hbc, _, hlo, hprod, hfourier⟩ := hTransfer n q hn2 hq hq2 a x hcop hwidth
  change B ≤ 2 * (r : ℝ) at hlo
  change B * (r : ℝ) ≤ 2 * n at hprod
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  let G := ‖P n ((b : ℝ) / r)‖ ^ 2 +
    (∑ k ∈ range (n - 1), ‖P (k + 1) ((b : ℝ) / r)‖ ^ 2) / n
  have hkey : ‖P n x‖ ^ 2 ≤ C * G := by simpa only [form] using hfourier c
  have hbnd : G ≤
      (n : ℝ) ^ η * (2 * (n : ℝ) ^ 2 / B) := by
    by_cases hcase : r ^ 2 ≤ n
    · have hi : (n : ℝ) ^ 2 / r ≤ 2 * (n : ℝ) ^ 2 / B :=
        (div_le_div_iff₀ hr0 hB).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg (n : ℝ))])
      apply le_trans _ (mul_le_mul_of_nonneg_left hi hp)
      exact
        hS n r (by omega) hn2 hr hcase (hband.trans_le hlo) b hbc
    · have hi : (n : ℝ) * r ≤ 2 * (n : ℝ) ^ 2 / B :=
        (le_div_iff₀ hB).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hprod hnr.le])
      apply le_trans _ (mul_le_mul_of_nonneg_left hi hp)
      exact
        hU n r (by omega) hn2 hr (lt_of_not_ge hcase)
          ((mul_lt_mul_of_pos_right hband hr0).trans_le hprod) b hbc
  have hs : ‖P n x‖ ^ 2 ≤ C * (n : ℝ) ^ η * (2 * (n : ℝ) ^ 2) / B := by
    calc
      _ ≤ C * G := hkey
      _ ≤ C * ((n : ℝ) ^ η * (2 * (n : ℝ) ^ 2 / B)) := mul_le_mul_of_nonneg_left hbnd hC
      _ = _ := by ring
  have hs' := (le_div_iff₀ hB).mp hs
  have hc := mul_le_mul_of_nonneg_right (hT n (by omega)) (mul_nonneg hp (sq_nonneg (n : ℝ)))
  change 2 * ‖P n x‖ ≤ (n : ℝ) ^ η * n / Real.sqrt B
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt hB.le]
  apply (le_div_iff₀ hB).mpr
  nlinarith only [hs', hc]
