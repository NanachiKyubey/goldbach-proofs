import Mathlib

open Finset

-- child 1 zh: 对任意无平方因子 D，已知最小公倍数 lcm(den(r),D) 处所有分子的截断估计，可用 D 的三次方为代价转回 r。
-- child 1 en: Transfer a bound at every numerator of lcm(den(r),D) back to r for any squarefree D, paying at most the cube of D at the same truncation.
-- child 2 zh: 只在曾超过显式三次对数界的分母上证明满长度估计，并要求分母被不超过 N 的 η/3 次方的最大连续素数乘积整除。
-- child 2 en: Bound the full-length sum at denominators that have violated the cubic logarithmic bound and are divisible by the largest initial prime product at most N to the power eta/3.
theorem Conjectures.Cuts.Cutba94dcfdc0b6967654acce9f
    (lift : let S := fun (m : ℕ) (r : ℚ) => ∑ n ∈ Finset.range m,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
      let W := fun (N q : ℕ) => (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)
      ∀ (N m : ℕ), 2 ≤ N → m ≤ N → ∀ (D : ℕ), Squarefree D → ∀ (r : ℚ) (A : ℝ), 1 ≤ A →
        (∀ x : ℚ, x.den = r.den.lcm D → ‖S m x‖ ≤ A * W N x.den) →
        ‖S m r‖ ≤ (D : ℝ) ^ 3 * A * W N r.den)
    (core : let S := fun (m : ℕ) (r : ℚ) => ∑ n ∈ Finset.range m,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
      let W := fun (N q : ℕ) => (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)
      let bad := fun q : ℕ =>
        ∃ r : ℚ, r.den = q ∧ ∃ H : ℕ, 2 ≤ H ∧ ∃ m ≤ H,
          2 * ((Nat.log 2 H : ℝ) + 3) ^ 3 * W H q < ‖S m r‖
      let divisor := fun (N : ℕ) (η : ℝ) =>
        let b := ⌊(N : ℝ) ^ (η / 3)⌋₊
        primorial (Nat.findGreatest (fun k => primorial k ≤ b) b)
      ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ x : ℚ,
        bad x.den → divisor N η ∣ x.den → ‖S N x‖ ≤ (N : ℝ) ^ η * W N x.den) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den))) := by
  let S := fun (m : ℕ) (r : ℚ) => ∑ n ∈ Finset.range m,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
  let W := fun (N q : ℕ) => (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)
  let bad := fun q : ℕ =>
        ∃ r : ℚ, r.den = q ∧ ∃ H : ℕ, 2 ≤ H ∧ ∃ m ≤ H,
          2 * ((Nat.log 2 H : ℝ) + 3) ^ 3 * W H q < ‖S m r‖
  let divisor := fun (N : ℕ) (η : ℝ) =>
        let b := ⌊(N : ℝ) ^ (η / 3)⌋₊
        primorial (Nat.findGreatest (fun k => primorial k ≤ b) b)
  change ∀ N m : ℕ, 2 ≤ N → m ≤ N → ∀ D : ℕ, Squarefree D → ∀ (r : ℚ) (A : ℝ), 1 ≤ A →
      (∀ x : ℚ, x.den = r.den.lcm D → ‖S m x‖ ≤ A * W N x.den) →
      ‖S m r‖ ≤ (D : ℝ) ^ 3 * A * W N r.den at lift
  change ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ x : ℚ,
    bad x.den → divisor N η ∣ x.den → ‖S N x‖ ≤ (N : ℝ) ^ η * W N x.den at core
  have prefix_mass {N m : ℕ} (hm : m ≤ N) (r : ℚ) :
      ‖S m r‖ ≤ 8 * N := by
    have hnorm : ‖S m r‖ ≤ ∑ j ∈ range m, ArithmeticFunction.vonMangoldt j := by
      have hh := norm_sum_le (range m) (fun j => ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I))
      simpa [S, Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hh
    have hsum := Chebyshev.sum_range_vonMangoldt_le m
    apply hnorm.trans (hsum.trans _)
    apply mul_le_mul _ (by exact_mod_cast hm) (by positivity) (by norm_num)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have prefixes_of_endpoints (ε : ℝ) (hε : 0 < ε)
      (test : ∃ K : ℕ, ∀ m ≥ K, 2 ≤ m → ∀ r : ℚ,
        ‖S m r‖ ≤ (m : ℝ) ^ ε * W m r.den) :
      ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ, ∀ m ≤ N,
        ‖S m r‖ ≤ (N : ℝ) ^ ε * W N r.den := by
    obtain ⟨K, hK⟩ := test
    let L := max K 2
    refine ⟨(8 * L) ^ 2, ?_⟩
    intro N hN hn r m hm
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
    by_cases h : L ≤ m
    · have hbound := hK m ((le_max_left ..).trans h) ((le_max_right ..).trans h) r
      apply hbound.trans
      apply mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg m) hmN hε.le) _ (by dsimp [W]; positivity) (by positivity)
      dsimp [W]
      gcongr
    have hmass := prefix_mass (show m ≤ L by omega) r
    have hroot : 8 * (L : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
    have hq : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hw : Real.sqrt N ≤ W N r.den :=
      (Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg N) hq)).trans (le_add_of_nonneg_left (by positivity))
    have hA := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N) hε.le
    exact (hmass.trans (hroot.trans hw)).trans (le_mul_of_one_le_left (by dsimp [W]; positivity) hA)
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K, hK⟩ := core δ hδ
  let b := Real.log 2
  let C := 2 * (4 / b) ^ 3
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have little := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ).comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (little.bound (show 0 < 1 / C by positivity))
  apply prefixes_of_endpoints ε hε
  refine ⟨max K R, ?_⟩
  intro N hN hn r
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  let A := (N : ℝ) ^ δ
  have hA : 1 ≤ A := Real.one_le_rpow hn1 hδ.le
  let D := divisor N δ
  have hs : Squarefree D := squarefree_primorial _
  have ht (x : ℚ) (hx : x.den = r.den.lcm D) : ‖S N x‖ ≤ A * W N x.den := by
    by_cases hbad : bad x.den
    · exact hK N (by omega) hn x hbad (hx ▸ Nat.dvd_lcm_right ..)
    have hlog : b ≤ Real.log N := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn)
    have hu := hR N (by omega)
    change ‖(Real.log (N : ℝ)) ^ (3 : ℝ)‖ ≤ 1 / C * ‖(N : ℝ) ^ δ‖ at hu
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hb.le.trans hlog) _), abs_of_nonneg (Real.rpow_nonneg hn0.le δ)] at hu
    have hnat : (Nat.log 2 N : ℝ) ≤ Real.log N / b := by
      simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2
    have hsize : (Nat.log 2 N : ℝ) + 3 ≤ (4 / b) * Real.log N := by
      have h := (le_div_iff₀ hb).mp hnat
      calc
        _ ≤ 4 * Real.log N / b := (le_div_iff₀ hb).mpr (by nlinarith)
        _ = _ := by ring
    have hbudget : 2 * ((Nat.log 2 N : ℝ) + 3) ^ 3 ≤ A := by
      calc
        _ ≤ 2 * ((4 / b) * Real.log N) ^ 3 := by gcongr
        _ = C * Real.log N ^ 3 := by dsimp [C]; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hu hC.le
          simpa only [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] using h
    have hgood : ‖S N x‖ ≤ 2 * ((Nat.log 2 N : ℝ) + 3) ^ 3 * W N x.den := by
      by_contra! hh
      exact hbad ⟨x, rfl, N, hn, N, le_rfl, hh⟩
    exact hgood.trans (mul_le_mul_of_nonneg_right hbudget (by dsimp [W]; positivity))
  let X := (N : ℝ) ^ (δ / 3)
  have hX : 1 ≤ X := Real.one_le_rpow hn1 (by linarith)
  have hf : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hd : D ≤ ⌊X⌋₊ := Nat.findGreatest_spec (P := fun k => primorial k ≤ ⌊X⌋₊)
    (Nat.zero_le _) (by simpa only [primorial_zero] using hf : primorial 0 ≤ ⌊X⌋₊)
  have hd' : (D : ℝ) ≤ X := (by exact_mod_cast hd : (D : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hc : (D : ℝ) ^ 3 ≤ A := by
    apply (pow_le_pow_left₀ (by positivity) hd' 3).trans_eq
    dsimp [X,A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  apply (lift N N hn le_rfl D hs r A hA ht).trans
  apply mul_le_mul_of_nonneg_right _ (by dsimp [W]; positivity)
  calc
    _ ≤ A * A := mul_le_mul_of_nonneg_right hc (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; rw [← Real.rpow_add hn0]; congr 1; dsimp [δ]; ring
