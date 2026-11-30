import Mathlib

-- child 1 en: Certify the lower bound 0.2614972128 for the Meissel-Mertens constant.
-- child 1 zh: 认证 Meissel–Mertens 常数的十位小数下界。
-- child 2 en: Certify rounded integer reciprocal prefixes on the finite square grid.
-- child 2 zh: 在平方网格上认证向上取整的素数倒数整数前缀和。

theorem Conjectures.Cuts.Cutad8e4e53b235816c4056211e
    (hM : (0.2614972128 : ℝ) ≤ Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)))
    (hGrid : ∀ k : ℕ, 320000 ≤ k → k < 32000000 →
      let D : ℕ := 2 ^ 64
      let B := (k + 1)^2 / 1024
      let a : ℝ := (k : ℝ)^2 / 1024
      let b : ℝ := ((k : ℝ) + 1)^2 / 1024
      ((∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, ((D - 1) / p + 1) : ℕ) : ℝ)
        / (D : ℝ) ≤ Real.log (Real.log a) + 0.2614972128 +
          2 / ((((k : ℝ) + 1) / 32) * Real.log b)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro M x hx hxmax
  let k := ⌈32 * Real.sqrt x⌉₊ - 1
  have hxpos : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 10^8) hx
  have hs0 := Real.sqrt_nonneg x
  have hs2 := Real.sq_sqrt hxpos.le
  have hslo : (10000 : ℝ) < Real.sqrt x := by nlinarith
  have hshi : Real.sqrt x ≤ (1000000 : ℝ) := by nlinarith
  have hceilLo : 320000 < ⌈32 * Real.sqrt x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hceilHi : ⌈32 * Real.sqrt x⌉₊ ≤ 32000000 := Nat.ceil_le.mpr (by push_cast; linarith)
  have hsucc : k + 1 = ⌈32 * Real.sqrt x⌉₊ := by dsimp [k]; omega
  have hklo : 320000 ≤ k := by omega
  have hkhi : k < 32000000 := by omega
  have hleft : (k : ℝ) < 32 * Real.sqrt x := Nat.lt_ceil.mp (by omega)
  have hright : 32 * Real.sqrt x ≤ (k : ℝ) + 1 := by
    simpa only [← hsucc, Nat.cast_add, Nat.cast_one] using Nat.le_ceil (32 * Real.sqrt x)
  let a : ℝ := (k : ℝ)^2 / 1024
  let b : ℝ := ((k : ℝ) + 1)^2 / 1024
  let B : ℕ := (k + 1)^2 / 1024
  have hkn : (320000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
  have ha : 1 < a := by dsimp [a]; nlinarith
  have hax : a ≤ x := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hleft.le 2
    dsimp [a]
    nlinarith
  have hxb : x ≤ b := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 32 * Real.sqrt x) hright 2
    dsimp [b]
    nlinarith
  have hsubset : ((Finset.range ⌈x⌉₊).filter Nat.Prime) ⊆
      (Finset.range (B+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    have hpx : (p : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hr)
    have hscaled : (p : ℝ) * 1024 ≤ ((k : ℝ)+1)^2 := by
      have h := hpx.le.trans hxb
      exact (le_div_iff₀ (by norm_num)).mp h
    have hn : p * 1024 ≤ (k+1)^2 := by exact_mod_cast hscaled
    have hB : p ≤ B := (Nat.le_div_iff_mul_le (by decide)).mpr hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  let D : ℕ := 2^64
  let U := (Finset.range (B+1)).filter Nat.Prime
  have hD : 0 < D := by decide
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have unitCost (p : ℕ) (hp : p ∈ U) :
      (1 : ℝ) / p ≤ ((D-1)/p + 1 : ℕ) / (D : ℝ) := by
    have hp0 := (Finset.mem_filter.mp hp).2.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have h := Nat.lt_mul_div_succ (D-1) hp0
    have hprod : D ≤ ((D-1)/p+1)*p := by
      rw [Nat.mul_comm] at h
      omega
    apply (div_le_div_iff₀ hpR hDr).mpr
    rw [one_mul]
    exact_mod_cast hprod
  have hsum : (∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p) ≤
      ((∑ p ∈ U, ((D-1)/p + 1) : ℕ) : ℝ) / (D : ℝ) := calc
    _ ≤ ∑ p ∈ U, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ U, (((D-1)/p+1 : ℕ) : ℝ) / (D : ℝ) := Finset.sum_le_sum unitCost
    _ = _ := by rw [← Finset.sum_div]; push_cast; rfl
  have hg := hGrid k hklo hkhi
  have hlogx : 0 < Real.log x := Real.log_pos (ha.trans_le hax)
  have hloglog := Real.log_le_log (Real.log_pos ha) (Real.log_le_log (by linarith : 0 < a) hax)
  have hden : Real.sqrt x * Real.log x ≤ (((k : ℝ)+1)/32) * Real.log b :=
    mul_le_mul (by linarith) (Real.log_le_log hxpos hxb) hlogx.le (by positivity)
  have hfrac := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (mul_pos (Real.sqrt_pos.mpr hxpos) hlogx) hden
  exact (hsum.trans hg).trans (add_le_add (add_le_add hloglog hM) hfrac)
