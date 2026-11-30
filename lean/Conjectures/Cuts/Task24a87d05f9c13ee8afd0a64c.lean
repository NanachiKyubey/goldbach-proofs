import Mathlib

private theorem richert_list_lower (ps : List ℕ) (d : ℝ) :
    (ps.length : ℝ) - 2 * (ps.map (fun p : ℕ => Real.log (p : ℝ))).sum / d ≤
      (ps.map (fun p : ℕ => max 0 (1 - 2 * Real.log (p : ℝ) / d))).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons,
      List.sum_cons, mul_add, add_div]
    linarith only [ih, le_max_right 0 (1 - 2 * Real.log (p : ℝ) / d)]

theorem Conjectures.Cuts.Task24a87d05f9c13ee8afd0a64c : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (3 : ℕ) ≤ x1.primeFactorsList.length → (1 : ℝ) ≤ (fun (x4 : ℕ) => (List.map (fun (x5 : ℕ) => Max.max (0 : ℝ) ((1 : ℝ) - (2 : ℝ) * Real.log ↑x5 / Real.log ↑x4)) x4.primeFactorsList).sum) x1) := by
  intro m hm hlen
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hsum : (m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))).sum = Real.log (m : ℝ) := by
    have hprod : (m.primeFactorsList.map (fun p : ℕ => (p : ℝ))).prod = (m : ℝ) := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList (by omega : m ≠ 0)]
    rw [← hprod, Real.log_list_prod]
    · simp only [List.map_map, Function.comp_def]
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  have h := richert_list_lower m.primeFactorsList (Real.log (m : ℝ))
  rw [hsum, mul_div_cancel_right₀ _ hlog.ne'] at h
  linarith only [h, (show (3 : ℝ) ≤ m.primeFactorsList.length by exact_mod_cast hlen)]
