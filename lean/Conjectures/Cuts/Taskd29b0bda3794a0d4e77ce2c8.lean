import Conjectures.Goldbach.UnconditionalMinorFiveSixths

open Filter Finset
open OAI.Problem337.Vaughan

namespace Conjectures.Cuts.Taskd29b0bda3794a0d4e77ce2c8_aux

private theorem short_prefix : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 → x4 ≤ (x5 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ (x8 : ℝ), ∀ x9 ≤ x5 ^ (3 : ℕ), ‖x1 x9 x8‖ ≤ ↑((x5 ^ (2 : ℕ)) ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ε := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.log_nonneg hx₁),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) ε)] using hx
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hlog)
  refine ⟨T, ?_⟩
  intro p hp hpT θ m hm
  let N : ℕ := (p ^ 2) ^ 2
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNpos : 0 < N := pow_pos (pow_pos hp.pos _) _
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hNpos)
  have hN_power : (N : ℝ) = (p : ℝ) ^ 4 := by simp [N, Nat.cast_pow, ← pow_mul]
  have hpow : (N : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hN_power, ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hp₀.le]
    rw [show (↑(4 : ℕ) : ℝ) * (3 / 4) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpN : p ^ 3 ≤ N := by
    change p ^ 3 ≤ (p ^ 2) ^ 2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by decide)
  have hterm (j : ℕ) (hj : j ∈ range m) :
      ‖(↑(ArithmeticFunction.vonMangoldt j) : ℂ) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)‖ ≤ Real.log (N : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simpa using Real.log_nonneg hN₁
    · have hle : j ≤ N := ((mem_range.mp hj).le.trans hm).trans hpN
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hj₀) (by exact_mod_cast hle))
  change ‖S m θ‖ ≤ (N : ℝ) ^ (3 / 4 + ε)
  calc
    _ ≤ ∑ j ∈ range m, Real.log (N : ℝ) := (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = (m : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (p : ℝ) ^ 3 * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.log_nonneg hN₁)
    _ ≤ (p : ℝ) ^ 3 * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left (hT N hpT) (by positivity)
    _ = _ := by rw [← hpow, Real.rpow_add hN₀]

private theorem sum_eq_weightedSum (N : ℕ) (θ : ℝ) :
    (∑ n ∈ Ioc 0 N, ↑(ArithmeticFunction.vonMangoldt n) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)) =
    weightedSum (Ioc 0 N)
      (fun k => OAI.Problem337.VaughanBilinear.phase (θ * k)) ArithmeticFunction.vonMangoldt := by
  dsimp [weightedSum, OAI.Problem337.VaughanBilinear.phase]
  refine sum_congr rfl ?_
  intro k _
  rw [Real.fourierChar_apply, mul_comm θ (k : ℝ)]
  congr 1
  push_cast
  ring

private theorem sum_range_eq_Ioc (N : ℕ) (θ : ℝ) :
    (∑ n ∈ range (N + 1), ↑(ArithmeticFunction.vonMangoldt n) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)) =
    ∑ n ∈ Ioc 0 N, ↑(ArithmeticFunction.vonMangoldt n) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I) := by
  have h : insert 0 (Ioc 0 N) = range (N + 1) := by
    ext n
    simp only [mem_insert, mem_Ioc, mem_range]
    omega
  rw [← h, sum_insert (by simp)]
  simp

set_option maxHeartbeats 500000 in
theorem intermediate_prefix :
    let S : ℕ → ℝ → ℂ := fun m θ =>
      ∑ n ∈ range m, ↑(ArithmeticFunction.vonMangoldt n) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : ℕ, p.Prime →
      let q : ℕ := p ^ 2
      T ≤ q ^ 2 → ∀ a : ℤ, a.natAbs.Coprime q →
      ∀ m : ℕ, p ^ 3 < m → m ≤ q ^ 2 → (m - 1) ^ 4 ≤ p ^ 15 →
      ‖S m ((a : ℝ) / (q : ℝ))‖ ≤ ((q ^ 2 : ℕ) : ℝ) ^ (3 / 4 + ε) := by
  intro S ε hε
  have hlogs : ∀ᶠ x : ℝ in atTop, (48600 : ℝ) * Real.log x ^ 4 ≤ x ^ ε := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hε).bound
      (show (0 : ℝ) < 1 / 48600 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx₁) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hx
    linarith only [hx]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hlogs)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp eventually_vonMangoldt_sum_log_bound
  refine ⟨max T₁ (T₂ ^ 4), ?_⟩
  intro p hp q hpT a ha m hm₀ hm₁ hm₄
  let N := m - 1
  let X := q ^ 2
  let θ : ℝ := (a : ℝ) / (q : ℝ)
  have hXeq : X = p ^ 4 := by simp [X, q, ← pow_mul]
  have hNmin : p ^ 3 ≤ N := by dsimp [N]; omega
  have hNm : m = N + 1 := by dsimp [N]; omega
  have hNX : N ≤ X := (Nat.sub_le _ _).trans hm₁
  have hqN : q ≤ N := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans hNmin
  have hqpos : 0 < q := pow_pos hp.pos _
  have hpT₂ : T₂ ≤ p := by
    by_contra! h
    have hpow := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    have hge : T₂ ^ 4 ≤ X := (le_max_right T₁ _).trans hpT
    omega
  have hpN : p ≤ N := by
    have h := Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3)
    simpa [pow_one] using h.trans hNmin
  have hcop : IsCoprime a (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using ha
  have happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by simp [θ]
  have hV := hT₂ N (hpT₂.trans hpN) θ a q hqpos hcop happrox hqN
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hqpos.trans_le hqN
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (pow_pos hqpos 2)
  have hNR : (N : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast hNX.trans_eq hXeq
  have hqR : (q : ℝ) = (p : ℝ) ^ 2 := Nat.cast_pow _ _
  have hFirst : (N : ℝ) / Real.sqrt (q : ℝ) ≤ (p : ℝ) ^ 3 := by
    rw [hqR, Real.sqrt_sq hpR.le, div_le_iff₀ hpR]
    simpa only [← pow_succ] using hNR
  have hSecond : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have hmR : (N : ℝ) ^ 4 ≤ (p : ℝ) ^ 15 := by exact_mod_cast hm₄
    have h := Real.rpow_le_rpow (by positivity) hmR (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_natCast (p : ℝ) 15,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hpR.le,
      show ((15 : ℕ) : ℝ) * (1 / 5) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    norm_num at h
    exact h
  have hThird : Real.sqrt ((N : ℝ) * (q : ℝ)) ≤ (p : ℝ) ^ 3 := by
    rw [hqR]
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ (p : ℝ) ^ 4 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hNR (by positivity)
      _ = _ := by ring
  have hEnvelope : approximationEnvelope N q ≤ 3 * (p : ℝ) ^ 3 := by
    unfold approximationEnvelope
    linarith only [hFirst, hSecond, hThird]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
  have hlogNX : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast hNX)
  have hlogPow := pow_le_pow_left₀ hlogN hlogNX 4
  have hXpow : (X : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    have h : (X : ℝ) = (p : ℝ) ^ 4 := by exact_mod_cast hXeq
    rw [h, ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hpR.le,
      show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change ‖S m θ‖ ≤ (X : ℝ) ^ (3 / 4 + ε)
  dsimp only [S]
  rw [hNm, sum_range_eq_Ioc, sum_eq_weightedSum]
  calc
    _ ≤ 16200 * Real.log (N : ℝ) ^ 4 * approximationEnvelope N q := hV
    _ ≤ 16200 * Real.log (N : ℝ) ^ 4 * (3 * (p : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hEnvelope (by positivity)
    _ ≤ 48600 * Real.log (X : ℝ) ^ 4 * (p : ℝ) ^ 3 := by
      calc
        _ = 48600 * Real.log (N : ℝ) ^ 4 * (p : ℝ) ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPow (by norm_num)) (by positivity)
    _ ≤ (X : ℝ) ^ ε * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (hT₁ X ((le_max_left _ _).trans hpT)) (by positivity)
    _ = _ := by rw [← hXpow, Real.rpow_add hXpos, mul_comm]


end Conjectures.Cuts.Taskd29b0bda3794a0d4e77ce2c8_aux

open Conjectures.Cuts.Taskd29b0bda3794a0d4e77ce2c8_aux

theorem Conjectures.Cuts.Taskd29b0bda3794a0d4e77ce2c8 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 ^ (2 : ℕ) → (x11 - (1 : ℕ)) ^ (4 : ℕ) ≤ x5 ^ (15 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  obtain ⟨T₁, h₁⟩ := short_prefix ε hε
  obtain ⟨T₂, h₂⟩ := intermediate_prefix ε hε
  refine ⟨max T₁ T₂, ?_⟩
  intro p hp q hT a ha m _ hm hcut
  by_cases h : m ≤ p ^ 3
  · exact h₁ p hp ((le_max_left _ _).trans hT) _ m h
  · exact h₂ p hp ((le_max_right _ _).trans hT) a ha m (lt_of_not_ge h) hm hcut
