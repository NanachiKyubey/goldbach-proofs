import Mathlib

private theorem boundBridgeLog (N : ℕ)
    (hN : (2^13-2)*2^61+4*10^18 < N) :
    let L := Nat.log 2 (101*N/800)
    (64 : ℝ) ≤ ((L-2 : ℕ) : ℝ) ∧ 0 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ 2 * ((L-2 : ℕ) : ℝ) := by
  let L := Nat.log 2 (101*N/800)
  change (64 : ℝ) ≤ ((L-2 : ℕ) : ℝ) ∧ 0 ≤ Real.log (N : ℝ) ∧
    Real.log (N : ℝ) ≤ 2 * ((L-2 : ℕ) : ℝ)
  norm_num at hN
  have hL : 66 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hpow : 101*N/800 < 2^(L+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hbound : N ≤ 2^(L+4) := by
    calc
      N ≤ 8 * 2^(L+1) := by omega
      _ = 2^(L+1) * 2^3 := by ring
      _ = 2^(L+4) := (pow_add 2 (L+1) 3).symm
  have hone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨?_, Real.log_nonneg hone, ?_⟩
  · exact_mod_cast (show 64 ≤ L - 2 by omega)
  · calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ)^(L+4)) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hbound)
      _ = ((L+4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ ((L+4 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ 2 * ((L-2 : ℕ) : ℝ) := by
        rw [mul_one]
        exact_mod_cast (show L+4 ≤ 2*(L-2) by omega)

private theorem finiteErrorBudget (d : ℕ) (hd7 : 7 ≤ d) (hd10 : d ≤ 10) :
    (∑ r ∈ Finset.Icc 1 d,
      |(Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d| *
        (4:ℝ)^(12-r) * 4 / (64:ℝ)^((12-r)-2)) ≤ 1/1000 := by
  interval_cases d
  · rw [show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    norm_num [Finset.sum_insert, Nat.choose]
  · rw [show Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    norm_num [Finset.sum_insert, Nat.choose]
  · rw [show Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
    norm_num [Finset.sum_insert, Nat.choose]
  · rw [show Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    norm_num [Finset.sum_insert, Nat.choose]

private def smallTupleCount (j : ℕ) : ℕ :=
  ([1, 4, 13, 35, 70, 117, 159, 148, 101, 46, 11, 1, 0] : List ℕ).getD j 0

private theorem smallTupleCount_le (j : ℕ) (hj : j ≤ 12) : smallTupleCount j ≤ 4 ^ j := by
  interval_cases j <;> decide

private theorem errorScale (j : ℕ) (hj : 2 ≤ j) (y l : ℝ) (hl : 64 ≤ l)
    (hy₀ : 0 ≤ y) (hy : y ≤ 2 * l) : y ^ 2 / l ^ j ≤ 4 / 64 ^ (j - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega]
  have hlpos : 0 < l := by linarith
  have hy₂ : y ^ 2 ≤ 4 * l ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2*l+y by linarith)]
  have hpow : (64 : ℝ) ^ k ≤ l ^ k := by gcongr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    y ^ 2 * 64 ^ k ≤ (4 * l ^ 2) * 64 ^ k :=
      mul_le_mul_of_nonneg_right hy₂ (by positivity)
    _ ≤ (4 * l ^ 2) * l ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * l ^ (k + 2) := by rw [pow_add]; ring

theorem Conjectures.Cuts.Taskff68355aa08eac2ee7404efe : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     ∀ (x3 : ℕ),       (7 : ℕ) ≤ x3 →         x3 ≤ (10 : ℕ) →           have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));           have x7 : ℝ := ↑(x6 - (2 : ℕ));           have x8 : ℕ → ℝ := fun (x8 : ℕ) => ↑(x3.choose x8) * (-1 / 5 : ℝ) ^ x8 / (4 / 5 : ℝ) ^ x3;           have x9 : ℕ → ℕ := fun (x9 : ℕ) => [(1 : ℕ), (4 : ℕ), (13 : ℕ), (35 : ℕ), (70 : ℕ), (117 : ℕ), (159 : ℕ), (148 : ℕ), (101 : ℕ), (46 : ℕ), (11 : ℕ), (1 : ℕ), (0 : ℕ)].getD x9 (0 : ℕ);           have x10 : ℝ := ∑ x10 ∈ Finset.Icc (1 : ℕ) x3, |x8 x10| * ↑(x9 ((12 : ℕ) - x10)) * ↑x1 * Real.log ↑x1 ^ (2 : ℕ) / x7 ^ ((12 : ℕ) - x10);           x10 ≤ ↑x1 / (1000 : ℝ)) := by
  intro N hN d hd₇ hd₁₀
  let L := Nat.log 2 (101 * N / 800)
  let Le : ℝ := ((L - 2 : ℕ) : ℝ)
  let c (r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d
  change (∑ r ∈ Finset.Icc 1 d,
    |c r| * (smallTupleCount (12-r) : ℝ) * (N : ℝ) * Real.log (N : ℝ)^2 / Le^(12-r)) ≤ _
  obtain ⟨hLe, hlog₀, hlog⟩ := boundBridgeLog N hN
  change (64 : ℝ) ≤ Le at hLe
  change Real.log (N : ℝ) ≤ 2 * Le at hlog
  have hlpos : 0 < Le := by linarith
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 d,
        (|c r| * (4:ℝ)^(12-r) * 4 / 64^((12-r)-2)) * (N : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      let j := 12 - r
      have hrle := (Finset.mem_Icc.mp hr).2
      have hj : 2 ≤ j := by dsimp [j]; omega
      have hcnt : (smallTupleCount j : ℝ) ≤ (4:ℝ)^j := by
        exact_mod_cast smallTupleCount_le j (by dsimp [j]; omega)
      have hscale := errorScale j hj (Real.log (N:ℝ)) Le hLe hlog₀ hlog
      calc
        _ = (|c r| * (N : ℝ)) *
              ((smallTupleCount j : ℝ) * (Real.log (N : ℝ)^2 / Le^j)) := by dsimp [j]; ring
        _ ≤ (|c r| * (N : ℝ)) * ((4:ℝ)^j * (4/64^(j-2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hcnt hscale (by positivity) (by positivity)
        _ = _ := by dsimp [j]; ring
    _ = (∑ r ∈ Finset.Icc 1 d, |c r| * (4:ℝ)^(12-r) * 4 / 64^((12-r)-2)) * (N:ℝ) :=
      (Finset.sum_mul ..).symm
    _ ≤ (1/1000 : ℝ) * (N:ℝ) :=
      mul_le_mul_of_nonneg_right (finiteErrorBudget d hd₇ hd₁₀) (by positivity)
    _ = _ := by ring
