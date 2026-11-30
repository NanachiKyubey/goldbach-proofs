import Mathlib

theorem Conjectures.Cuts.Taskada56deb36cf5d0897f450b2 : (∀ (x1 x2 : ℕ), Nat.Prime x1 → (0 : ℕ) < x2 → (0 : ℝ) < Real.log ↑(x1 ^ x2)) := by
  intro p k hp hk
  have hp1 : (1 : ℕ) < p := hp.one_lt
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have h1 : (1 : ℕ) < p ^ k := Nat.one_lt_pow hk0 hp1
  have h2 : (1 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h1
  exact Real.log_pos h2
