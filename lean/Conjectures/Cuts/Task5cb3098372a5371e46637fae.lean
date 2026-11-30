import Mathlib

theorem Conjectures.Cuts.Task5cb3098372a5371e46637fae : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x3 ≤ (2 : ℕ) * x4 → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x9 ∈ Finset.Ico x3 (x3 + x4) with Odd x9, x1 x9) := by
  classical
  have hlo := Chebyshev.tendsto_theta_div_atTop.eventually_const_lt
    (by norm_num : (0.999 : ℝ) < 1)
  have hhi := Chebyshev.tendsto_theta_div_atTop.eventually_lt_const
    (by norm_num : (1 : ℝ) < 1.001)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (hlo.and hhi)
  obtain ⟨A, hA⟩ := exists_nat_ge a
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_gt_atTop (50 * (Real.log 200 + 1)))
  obtain ⟨L, hL⟩ := exists_nat_ge b
  refine ⟨max (max A L) 1000, ?_⟩
  intro X H hX _ hHX hXH
  have hX1000 : 1000 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog := hb (X : ℝ) (hL.trans (Nat.cast_le.mpr (by omega)))
  have hlog200 : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  have hlogX : 0 < Real.log X := by linarith only [hlog, hlog200]
  have hlog2 : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  let K := X / 100
  let B := X + H - K - 1
  let P := Nat.primesLE B \ Nat.primesLE X
  let E := Finset.Icc 1 (Nat.log 2 K)
  have hKB : B + K + 1 = X + H := by dsimp [B, K]; omega
  have hXB : X ≤ B := by dsimp [B, K]; omega
  have hB2X : B ≤ 2 * X := by dsimp [B]; omega
  have hKsmall : 100 * K ≤ X := by dsimp [K]; omega
  have hKlarge : X ≤ 200 * K := by dsimp [K]; omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hBpos : (0 : ℝ) < B := hXpos.trans_le (Nat.cast_le.mpr hXB)
  have hP {p : ℕ} (hp : p ∈ P) : X < p ∧ p ≤ B ∧ p.Prime := by
    obtain ⟨hpB, hpX⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpB, hpprime⟩ := Nat.mem_primesLE.mp hpB
    exact ⟨lt_of_not_ge (fun h => hpX (Nat.mem_primesLE.mpr ⟨h, hpprime⟩)), hpB, hpprime⟩
  -- The common prime interval carries almost H units of logarithmic weight.
  have htheta :
      (∑ p ∈ P, Real.log (p : ℝ)) = Chebyshev.theta (B : ℝ) - Chebyshev.theta (X : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact eq_sub_of_add_eq (Finset.sum_sdiff (Nat.primesLE_mono hXB))
  have htX := ha (X : ℝ) (hA.trans (Nat.cast_le.mpr (by omega)))
  have htB := ha (B : ℝ) (hA.trans (Nat.cast_le.mpr (by omega)))
  have htlo := (lt_div_iff₀ hBpos).mp htB.1
  have hthi := (div_lt_iff₀ hXpos).mp htX.2
  have hKBr : (B : ℝ) + K + 1 = (X : ℝ) + H := by exact_mod_cast hKB
  have hB2Xr : (B : ℝ) ≤ 2 * X := by exact_mod_cast hB2X
  have hKsmallr : 100 * (K : ℝ) ≤ X := by exact_mod_cast hKsmall
  have hXHr : (X : ℝ) ≤ 2 * H := by exact_mod_cast hXH
  have hX1000r : (1000 : ℝ) ≤ X := by exact_mod_cast hX1000
  have hmass : (0.97 : ℝ) * H ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [htheta]
    linarith only [htlo, hthi, hKBr, hB2Xr, hKsmallr, hXHr, hX1000r]
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ (1.02 : ℝ) * Real.log X := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    linarith only [hlog, hlog200, hlog2]
  have hsumBound :
      (∑ p ∈ P, Real.log (p : ℝ)) ≤ (P.card : ℝ) * ((1.02 : ℝ) * Real.log X) := by
    calc
      _ ≤ ∑ _p ∈ P, (1.02 : ℝ) * Real.log X := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨_, hpB, hpprime⟩ := hP hp
        exact (Real.log_le_log (Nat.cast_pos.mpr hpprime.pos)
          ((Nat.cast_le.mpr hpB).trans hB2Xr)).trans hlog2X
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprime : (0.95 : ℝ) * H ≤ (P.card : ℝ) * Real.log X := by
    nlinarith only [hmass, hsumBound]
  -- The admissible powers of two give at least 1.4 log X shifts.
  have hEcard : E.card = Nat.log 2 K := by simp [E]
  have hlogXK : Real.log X ≤ Real.log 200 + Real.log K := by
    rw [← Real.log_mul (by norm_num) hKpos.ne']
    exact Real.log_le_log hXpos (by exact_mod_cast hKlarge)
  have hlogK : Real.log K ≤ ((E.card : ℝ) + 1) * Real.log 2 := by
    have hpow : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two K).le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one, hEcard] using
      Real.log_le_log hKpos hpow
  have hEsize : (1.4 : ℝ) * Real.log X ≤ (E.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (E.card : ℝ) + 1 by positivity)
    linarith only [hlog, hlogXK, hlogK, h]
  have hprod : (1.33 : ℝ) * H ≤ (P.card : ℝ) * (E.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hlogX).mp
    have h := mul_le_mul hEsize hprime (by positivity) (by positivity)
    convert h using 1 <;> ring
  -- Each pair gives its own representation, even if two pairs share a target.
  let T := (Finset.Ico X (X + H)).filter Odd
  let R := fun n : ℕ => (Finset.Icc 1 (Nat.log 2 n)).filter
    (fun e => Nat.Prime (n - 2 ^ e))
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun (p, e) => ⟨p + 2 ^ e, e⟩
  have hcount : P.card * E.card ≤ ∑ n ∈ T, (R n).card := by
    rw [← Finset.card_product, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨p, e⟩ hm
      obtain ⟨hp, he⟩ := Finset.mem_product.mp hm
      obtain ⟨hpX, hpB, hpprime⟩ := hP hp
      obtain ⟨he1, helog⟩ := Finset.mem_Icc.mp he
      have hpow : 2 ^ e ≤ K := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mp helog
      have hodd : Odd (p + 2 ^ e) :=
        (hpprime.odd_of_ne_two (by omega)).add_even (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      have hpadd := Nat.le_add_right p (2 ^ e)
      have htarget : p + 2 ^ e ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpX.le.trans hpadd, by omega⟩, hodd⟩
      have hrep : e ∈ R (p + 2 ^ e) := by
        have hnpos := hpprime.pos.trans_le hpadd
        have helogn := (Nat.le_log_iff_pow_le Nat.one_lt_two hnpos.ne').mpr
          (Nat.le_add_left (2 ^ e) p)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, helogn⟩, by simpa using hpprime⟩
      exact Finset.mem_sigma.mpr ⟨htarget, hrep⟩
    · rintro ⟨p, e⟩ _ ⟨q, d⟩ _ heq
      have hn := congrArg (fun y : (Σ _ : ℕ, ℕ) => y.1) heq
      have he := congrArg (fun y : (Σ _ : ℕ, ℕ) => y.2) heq
      change p + 2 ^ e = q + 2 ^ d at hn
      change e = d at he
      exact Prod.ext (by rw [he] at hn; exact Nat.add_right_cancel hn) he
  have hbound : (13 : ℝ) * H ≤ 10 * ((P.card : ℝ) * (E.card : ℝ)) := by
    linarith only [hprod, Nat.cast_nonneg (α := ℝ) H]
  have hboundNat : 13 * H ≤ 10 * (P.card * E.card) := by exact_mod_cast hbound
  exact hboundNat.trans (Nat.mul_le_mul_left 10 hcount)
