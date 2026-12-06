import Goldbach.DoubleSieve2

/-! # Third summands from the 11/84 exceptional-set theorem -/

namespace Goldbach

open Filter

/-- A sufficiently large finite set of third summands with even complements contains one
whose complement is a sum of two primes. -/
theorem goldbach_third_summand (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (11 / 84 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ),
      (∀ b ∈ B, 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b) →
      C * (N : ℝ) ^ θ < (B.card : ℝ) →
      ∃ b ∈ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q + b = N := by
  classical
  obtain ⟨C, hC, hfail⟩ := goldbach_exceptional_double_sieve2 H θ hθ
  refine ⟨C, hC, fun N B hB hlarge => ?_⟩
  have hpos : 0 < (B.card : ℝ) := lt_of_le_of_lt (by positivity) hlarge
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hN : 6 ≤ N := (hB b₀ hb₀).2.2.trans (Nat.sub_le _ _)
  let X : ℕ := (N + 1) / 2
  have hX : 3 ≤ X := by dsimp [X]; omega
  have hXN : X ≤ N := by dsimp [X]; omega
  by_contra hnone
  have hmap (b : ℕ) (hb : b ∈ B) : N - b ∈ sumFailures X := by
    obtain ⟨hbN, heven, _⟩ := hB b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, heven, ?_⟩
    · dsimp [X]; omega
    · dsimp [X]; omega
    · rintro ⟨p, q, hp, hq, hpq⟩
      exact hnone ⟨b, hb, p, q, hp, hq, by omega⟩
  have hinj : Set.InjOn (fun b : ℕ => N - b) (B : Set ℕ) := by
    intro b hb b' hb' heq
    have hbN := (hB b (Finset.mem_coe.mp hb)).1
    have hb'N := (hB b' (Finset.mem_coe.mp hb')).1
    dsimp only at heq
    omega
  have hcard : (B.card : ℝ) ≤ ((sumFailures X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn _ hmap hinj
  have hpow : (X : ℝ) ^ θ ≤ (N : ℝ) ^ θ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hXN) (by linarith)
  exact hlarge.not_ge (hcard.trans ((hfail X hX).trans
    (mul_le_mul_of_nonneg_left hpow hC.le)))

/-- A higher real power eventually dominates a scaled lower power and a fixed offset. -/
private theorem eventually_mul_rpow_add_lt {θ α : ℝ} (hθ : 0 ≤ θ) (hα : θ < α)
    (A D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ N : ℕ in atTop, A * (N : ℝ) ^ θ + D < (N : ℝ) ^ α := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgap.eventually_gt_atTop (A + D)] with N hN hg
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  calc
    A * (N : ℝ) ^ θ + D ≤ (A + D) * (N : ℝ) ^ θ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hD (Real.one_le_rpow hN₁ hθ))
    _ < (N : ℝ) ^ (α - θ) * (N : ℝ) ^ θ :=
      mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hNpos θ)
    _ = (N : ℝ) ^ α := by rw [← Real.rpow_add hNpos, sub_add_cancel]

/-- Chebyshev's bounds give a square-root lower bound, up to a constant and an offset,
for the number of odd primes up to half the input. -/
private theorem odd_primes_up_to_half_lower (N : ℕ) (hN : 12 ≤ N) :
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ 16 * ((((N / 2).primesLE.erase 2).card : ℝ) + 2) := by
  let x : ℝ := (N : ℝ) / 2
  let B := (N / 2).primesLE.erase 2
  have hNr : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < x := by dsimp [x]; linarith
  have hfloor : ⌊x⌋₊ = N / 2 := Nat.floor_div_eq_div N 2
  have h2 : 2 ∈ (N / 2).primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hcard : (Nat.primeCounting ⌊x⌋₊ : ℝ) = (B.card : ℝ) + 1 := by
    rw [hfloor, ← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (Finset.card_erase_add_one h2).symm
  have hcheb := (Chebyshev.psi_ge' hx.le).trans (Chebyshev.psi_le_primeCounting_mul_log' x)
  rw [hcard] at hcheb
  have hlogAdd : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
    exact Real.log_le_log (by positivity) (by dsimp [x]; linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := calc
    (1 / 2 : ℝ) = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlog : Real.log x ≤ 2 * Real.sqrt (N : ℝ) := calc
    Real.log x ≤ Real.log (N : ℝ) := Real.log_le_log hx (by dsimp [x]; linarith)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      linarith only [Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hmain : (N : ℝ) / 8 ≤ ((B.card : ℝ) + 2) * (2 * Real.sqrt (N : ℝ)) := calc
    (N : ℝ) / 8 ≤ (x - 2) * (1 / 2) := by dsimp [x]; linarith
    _ ≤ (x - 2) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (by dsimp [x]; linarith)
    _ ≤ ((B.card : ℝ) + 2) * Real.log x := by linarith only [hcheb, hlogAdd]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by linarith only [hNr])
  rw [← Real.sqrt_eq_rpow]
  refine le_of_mul_le_mul_right ?_ hsqrt
  rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]
  change (N : ℝ) ≤ 16 * ((B.card : ℝ) + 2) * Real.sqrt (N : ℝ)
  linarith only [hmain]

/-- Under the Dirichlet zero-line hypothesis, every sufficiently large odd natural number
is a sum of three primes. -/
theorem three_primes_of_large_odd (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N := by
  obtain ⟨C, _, hthird⟩ := goldbach_third_summand H (1 / 4) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_mul_rpow_add_lt
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (16 * C) 32 (by norm_num))
  refine ⟨max M 12, fun N hN hodd => ?_⟩
  have hN₁₂ : 12 ≤ N := (le_max_right M 12).trans hN
  let B := (N / 2).primesLE.erase 2
  have hlarge : C * (N : ℝ) ^ (1 / 4 : ℝ) < (B.card : ℝ) := by
    have hcount := odd_primes_up_to_half_lower N hN₁₂
    change _ ≤ 16 * ((B.card : ℝ) + 2) at hcount
    linarith only [hcount, hM N ((le_max_left M 12).trans hN)]
  have hB (b : ℕ) (hb : b ∈ B) : 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hb
    refine ⟨by omega, Nat.Odd.sub_odd hodd (hprime.odd_of_ne_two hne), by omega⟩
  obtain ⟨r, hr, p, q, hp, hq, hsum⟩ := hthird N B hB hlarge
  exact ⟨p, q, r, hp, hq, Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hr).2, hsum⟩

/-- Under the Dirichlet zero-line hypothesis, every sufficiently large natural number is
a sum of two primes and a positive `k`th power for every `1 ≤ k ≤ 7`, with a common threshold. -/
theorem two_primes_and_kth_power (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N := by
  obtain ⟨C, _, hthird⟩ := goldbach_third_summand H (23 / 168) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_mul_rpow_add_lt
    (by norm_num : (0 : ℝ) ≤ 23 / 168) (by norm_num : (23 / 168 : ℝ) < 1 / 7)
    (4 * C) 4 (by norm_num))
  refine ⟨max M 12, fun N hN k hk₁ hk₇ => ?_⟩
  have hN₁₂ : 12 ≤ N := (le_max_right M 12).trans hN
  have hk : k ≠ 0 := by omega
  let R : ℝ := (N : ℝ) ^ (1 / 7 : ℝ)
  let L : ℕ := ⌊R / 4⌋₊
  let base (j : ℕ) : ℕ := 2 * (j + 1) - N % 2
  let B := (Finset.range L).image (fun j => base j ^ k)
  have hbase : Function.Injective base := by
    intro i j heq
    dsimp [base] at heq
    omega
  have hbase_pos (j : ℕ) : 1 ≤ base j := by dsimp [base]; omega
  have hcard : B.card = L :=
    (Finset.card_image_of_injective _ ((Nat.pow_left_injective hk).comp hbase)).trans
      (Finset.card_range L)
  have hlarge : C * (N : ℝ) ^ (23 / 168 : ℝ) < (B.card : ℝ) := by
    rw [hcard]
    have hfloor : R / 4 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgrow : (4 * C) * (N : ℝ) ^ (23 / 168 : ℝ) + 4 < R :=
      hM N ((le_max_left M 12).trans hN)
    linarith only [hfloor, hgrow]
  have hRpow : R ^ (7 : ℕ) = (N : ℝ) := by
    simpa [R, one_div] using
      (Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (n := 7) (by decide))
  have hB (b : ℕ) (hb : b ∈ B) : 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hjL := Finset.mem_range.mp hj
    have hbase_le : 2 * base j ≤ 4 * L := by dsimp [base]; omega
    have hle : ((2 * base j : ℕ) : ℝ) ≤ R := calc
      _ ≤ 4 * (L : ℝ) := by exact_mod_cast hbase_le
      _ ≤ R := by
        have hf : (L : ℝ) ≤ R / 4 := Nat.floor_le (by positivity)
        linarith only [hf]
    have hpow : (2 * base j) ^ 7 ≤ N := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 7
      rw [hRpow] at h
      exact_mod_cast h
    have hkpow : base j ^ k ≤ base j ^ 7 := pow_le_pow_right' (hbase_pos j) hk₇
    have hhalf : 2 * base j ^ k ≤ N := by
      rw [mul_pow] at hpow
      norm_num at hpow
      omega
    refine ⟨hhalf, (Nat.even_sub' (by omega)).mpr ?_, by omega⟩
    rw [Nat.odd_pow_iff hk, Nat.odd_iff, Nat.odd_iff]
    dsimp [base]
    omega
  obtain ⟨b, hb, p, q, hp, hq, hsum⟩ := hthird N B hB hlarge
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨p, q, base j, hp, hq, hbase_pos j, hsum⟩

/-- Under the Dirichlet zero-line hypothesis, every sufficiently large natural number is
a sum of two primes and a positive seventh power. -/
theorem two_primes_and_seventh_power (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ 7 = N := by
  obtain ⟨N₀, hN₀⟩ := two_primes_and_kth_power H
  exact ⟨N₀, fun N hN => hN₀ N hN 7 (by decide) le_rfl⟩

end Goldbach
