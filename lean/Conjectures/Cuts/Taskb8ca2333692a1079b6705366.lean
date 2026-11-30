import Mathlib

/-- On a dyadic slice `2 ^ a ≤ x ^ 4 ≤ 2 ^ b` the logarithm of `x` is pinned between
`a * log 2 / 4` and `b * log 2 / 4`, so one explicit odd prime `p` lies in the window as soon
as the two numeric inequalities `h1`, `h2` hold. -/
private theorem window_mem (x : ℝ) (a b p : ℕ) (X : ℝ) (hx2 : 2 ≤ x)
    (hp : Nat.Prime p) (hodd : Odd p)
    (ha : (2 : ℝ) ^ a ≤ x ^ 4) (hb : x ^ 4 ≤ (2 : ℝ) ^ b)
    (hX0 : 0 ≤ X) (hX : (2 : ℝ) ^ b ≤ X ^ 4)
    (h1 : X + 61 * ((b : ℝ) * 0.6931471808 / 4) ^ 2 < 2 * (p : ℝ))
    (h2 : 2 * (p : ℝ) ≤ 2 + 123 * ((a : ℝ) * 0.6931471803 / 4) ^ 2) :
    p ∈ {q ∈ Finset.Ioc ⌊(x + (61 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime q ∧ Odd q} := by
  have hxpos : 0 < x := by linarith
  have hxX : x ≤ X := by
    by_contra hcon
    have hlt : X ^ 4 < x ^ 4 := pow_lt_pow_left₀ (not_le.mp hcon) hX0 (by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h4 : Real.log (x ^ 4) = 4 * Real.log x := by
    rw [Real.log_pow]
    norm_num
  have hlo : (a : ℝ) * Real.log 2 ≤ 4 * Real.log x := by
    have h := Real.log_le_log (by positivity) ha
    rwa [Real.log_pow, h4] at h
  have hhi : 4 * Real.log x ≤ (b : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hb
    rwa [h4, Real.log_pow] at h
  have tlo : (a : ℝ) * 0.6931471803 / 4 ≤ Real.log x := by
    have h : (a : ℝ) * 0.6931471803 ≤ (a : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg a)
    linarith
  have thi : Real.log x ≤ (b : ℝ) * 0.6931471808 / 4 := by
    have h : (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg b)
    linarith
  have Lhi : Real.log x ^ 2 ≤ ((b : ℝ) * 0.6931471808 / 4) ^ 2 := pow_le_pow_left₀ hlog0 thi 2
  have Llo : ((a : ℝ) * 0.6931471803 / 4) ^ 2 ≤ Real.log x ^ 2 :=
    pow_le_pow_left₀ (by positivity) tlo 2
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hp, hodd⟩
  · rw [Nat.floor_lt (by positivity)]
    linarith
  · rw [Nat.le_floor_iff (by positivity)]
    linarith

theorem Conjectures.Cuts.Taskb8ca2333692a1079b6705366 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         x2 ≤ (100 : ℝ) →           have x5 : ℝ := Real.log x2 ^ (2 : ℕ);           have x6 : Finset ℕ := {x6 ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * x5) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊ | Nat.Prime x6 ∧ Odd x6};           x1 * x5 ≤ ↑x6.card ^ (2 : ℕ)) := by
  refine ⟨1 / 25, by norm_num, ?_⟩
  intro x hx2 hx100
  show (1 / 25 : ℝ) * Real.log x ^ (2 : ℕ) ≤ (({q ∈ Finset.Ioc ⌊(x + (61 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime q ∧ Odd q}).card : ℝ) ^ (2 : ℕ)
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx2 4
  have h27 : x ^ 4 ≤ (2 : ℝ) ^ 27 := by
    have h : x ^ 4 ≤ (100 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hx100 4
    have h' : (100 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 27 := by norm_num
    linarith
  -- an explicit odd prime in the window on each dyadic slice of x ^ 4
  have hmem : ∃ p : ℕ, p ∈ {q ∈ Finset.Ioc ⌊(x + (61 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime q ∧ Odd q} := by
    by_cases c5 : x ^ 4 ≤ (2 : ℝ) ^ 5
    · exact ⟨29, window_mem x 4 5 29 3 hx2 (by norm_num) (by decide) h4 c5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c6 : x ^ 4 ≤ (2 : ℝ) ^ 6
    · exact ⟨41, window_mem x 5 6 41 3 hx2 (by norm_num) (by decide) (not_le.mp c5).le c6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c7 : x ^ 4 ≤ (2 : ℝ) ^ 7
    · exact ⟨53, window_mem x 6 7 53 4 hx2 (by norm_num) (by decide) (not_le.mp c6).le c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c8 : x ^ 4 ≤ (2 : ℝ) ^ 8
    · exact ⟨73, window_mem x 7 8 73 4 hx2 (by norm_num) (by decide) (not_le.mp c7).le c8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c10 : x ^ 4 ≤ (2 : ℝ) ^ 10
    · exact ⟨107, window_mem x 8 10 107 6 hx2 (by norm_num) (by decide) (not_le.mp c8).le c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c12 : x ^ 4 ≤ (2 : ℝ) ^ 12
    · exact ⟨151, window_mem x 10 12 151 8 hx2 (by norm_num) (by decide) (not_le.mp c10).le c12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c14 : x ^ 4 ≤ (2 : ℝ) ^ 14
    · exact ⟨227, window_mem x 12 14 227 12 hx2 (by norm_num) (by decide) (not_le.mp c12).le c14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c16 : x ^ 4 ≤ (2 : ℝ) ^ 16
    · exact ⟨307, window_mem x 14 16 307 16 hx2 (by norm_num) (by decide) (not_le.mp c14).le c16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c20 : x ^ 4 ≤ (2 : ℝ) ^ 20
    · exact ⟨431, window_mem x 16 20 431 32 hx2 (by norm_num) (by decide) (not_le.mp c16).le c20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases c24 : x ^ 4 ≤ (2 : ℝ) ^ 24
    · exact ⟨653, window_mem x 20 24 653 64 hx2 (by norm_num) (by decide) (not_le.mp c20).le c24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    exact ⟨937, window_mem x 24 27 937 108 hx2 (by norm_num) (by decide) (not_le.mp c24).le h27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨p, hp⟩ := hmem
  have hcard : 1 ≤ ({q ∈ Finset.Ioc ⌊(x + (61 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime q ∧ Odd q}).card := Finset.card_pos.mpr ⟨p, hp⟩
  have hc : (1 : ℝ) ≤ (({q ∈ Finset.Ioc ⌊(x + (61 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime q ∧ Odd q}).card : ℝ) := by exact_mod_cast hcard
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog5 : Real.log x ≤ 5 := by
    have h := Real.log_le_log (by positivity) h27
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  nlinarith [hc, hlog0, hlog5]
