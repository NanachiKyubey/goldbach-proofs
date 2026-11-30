import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

theorem Conjectures.Cuts.Taskb28c0245593f7e9bf3226310 : (∀ (x1 x2 : ℕ), Nat.Prime x1 → Nat.Prime x2 → x1 < x2 → ∀ (x6 : ℕ → ℕ → ℝ), ∑ x7 ∈ (x1 * x2).divisors with Nat.Prime x7 ∧ Nat.Prime (x1 * x2 / x7), x6 x7 (x1 * x2 / x7) = x6 x1 x2 + x6 x2 x1) := by
  intro p q hp hq hpq f
  have hpos : 0 < p * q := mul_pos hp.pos hq.pos
  have hset : ((p * q).divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (p * q / d)))
      = {p, q} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hdp, -⟩
      rcases (Nat.Prime.dvd_mul hdp).mp hdvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hdp hp).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hdp hq).mp h)
    · rintro (hd | hd)
      · rw [hd]
        exact ⟨⟨dvd_mul_right p q, hpos.ne'⟩, hp, by rwa [Nat.mul_div_cancel_left q hp.pos]⟩
      · rw [hd]
        exact ⟨⟨dvd_mul_left q p, hpos.ne'⟩, hq, by rw [mul_comm, Nat.mul_div_cancel_left p hq.pos]; exact hp⟩
  rw [hset, Finset.sum_pair (ne_of_lt hpq), Nat.mul_div_cancel_left q hp.pos,
    mul_comm p q, Nat.mul_div_cancel_left p hq.pos]
