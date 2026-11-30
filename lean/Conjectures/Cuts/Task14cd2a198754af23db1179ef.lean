import Mathlib

theorem Conjectures.Cuts.Task14cd2a198754af23db1179ef : (∀ (x1 x2 : ℕ), (2 : ℕ) ≤ x1 → Nat.Prime x2 → x2 + x2 ≠ (2 : ℕ) * x1 ^ (6 : ℕ)) := by
  intro x1 x2 h1 hp h
  have hx : x2 = x1 ^ 6 := by omega
  subst hx
  have h1' : 1 < x1 := by omega
  have hdvd : x1 ∣ x1 ^ 6 := dvd_pow_self x1 (by norm_num)
  have hlt : x1 < x1 ^ 6 := by
    simpa using Nat.pow_lt_pow_right h1' (by norm_num : (1 : ℕ) < 6)
  rcases hp.eq_one_or_self_of_dvd x1 hdvd with h2 | h2
  · omega
  · omega
