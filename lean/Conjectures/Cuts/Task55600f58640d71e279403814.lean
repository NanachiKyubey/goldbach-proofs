import Mathlib

-- Take N to be the integer floor of t * m / a, then divide N by m with remainder:
-- N = m * q + j with 0 <= j < m. The cell [a*N/m, a*(N+1)/m] contains t and its left
-- endpoint is a*q + a*j/m.

theorem Conjectures.Cuts.Task55600f58640d71e279403814 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (0 : ℕ) < x3 → ∀ (x5 : ℝ), ∃ (x6 : ℤ), ∃ x7 < x3, x1 * ↑x6 + x1 * ↑x7 / ↑x3 ≤ x5 ∧ x5 ≤ x1 * ↑x6 + x1 * ↑x7 / ↑x3 + x1 / ↑x3) := by
  intro a ha m hm t
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊t * m / a⌋ := ⟨_, rfl⟩
  have h0 : 0 ≤ N % (m : ℤ) := Int.emod_nonneg N (ne_of_gt hmz)
  have h1 : N % (m : ℤ) < m := Int.emod_lt_of_pos N hmz
  refine ⟨N / (m : ℤ), (N % (m : ℤ)).toNat, ?_, ?_⟩
  · omega
  have hj : (((N % (m : ℤ)).toNat : ℕ) : ℝ) = ((N % (m : ℤ) : ℤ) : ℝ) := by
    have h : (((N % (m : ℤ)).toNat : ℕ) : ℤ) = N % (m : ℤ) := Int.toNat_of_nonneg h0
    exact_mod_cast h
  have hdecomp : (N : ℝ) = (m : ℝ) * ((N / (m : ℤ) : ℤ) : ℝ) + ((N % (m : ℤ) : ℤ) : ℝ) := by
    have h := Int.mul_ediv_add_emod N (m : ℤ)
    exact_mod_cast h.symm
  have hfl : (N : ℝ) ≤ t * m / a := by
    rw [hN]
    exact Int.floor_le _
  have hlt : t * m / a < (N : ℝ) + 1 := by
    rw [hN]
    exact Int.lt_floor_add_one _
  have key : a * ((N / (m : ℤ) : ℤ) : ℝ) + a * (((N % (m : ℤ)).toNat : ℕ) : ℝ) / m
      = a * N / m := by
    rw [hj, hdecomp]
    field_simp
  rw [key]
  rw [le_div_iff₀ ha] at hfl
  rw [div_lt_iff₀ ha] at hlt
  constructor
  · rw [div_le_iff₀ hm']
    linarith
  · have h : a * (N : ℝ) / m + a / m = a * ((N : ℝ) + 1) / m := by ring
    rw [h, le_div_iff₀ hm']
    linarith
