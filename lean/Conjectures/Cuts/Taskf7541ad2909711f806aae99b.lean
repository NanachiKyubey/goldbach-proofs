import Mathlib

theorem Conjectures.Cuts.Taskf7541ad2909711f806aae99b : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ↑x1 ≤ (10 : ℝ) ^ (14 : ℕ) → (∀ (x4 : ℕ), IsPrimePow x4 → x4 ≤ x1 → Chebyshev.psi ↑x4 ≤ ↑x4 + 0.94 * √↑x4) → Chebyshev.psi ↑x1 ≤ ↑x1 + 0.94 * √↑x1) := by
  intro n hn hn14 hbound
  let q := Nat.findGreatest IsPrimePow n
  have hq_le : q ≤ n := Nat.findGreatest_le n
  have hq : IsPrimePow q :=
    Nat.findGreatest_spec (m := 2) hn (Nat.Prime.isPrimePow (by norm_num))
  have hmax : ∀ m, m ≤ n → IsPrimePow m → m ≤ q :=
    fun m hm hpm => Nat.le_findGreatest hm hpm
  have hn0 : n ≠ 0 := by omega
  have hlog : ∀ p, p.Prime → Nat.log p n = Nat.log p q := by
    intro p hpp
    refine le_antisymm ?_ (Nat.log_mono_right hq_le)
    by_contra hc
    have hlt : Nat.log p q < Nat.log p n := not_le.mp hc
    have he_le : Nat.log p q + 1 ≤ Nat.log p n := by omega
    have h1 : p ^ (Nat.log p q + 1) ≤ p ^ Nat.log p n :=
      Nat.pow_le_pow_right hpp.pos he_le
    have h2 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn0
    have h3 : p ^ (Nat.log p q + 1) ≤ n := le_trans h1 h2
    have h4 : q < p ^ (Nat.log p q + 1) := by
      have h := Nat.lt_pow_succ_log_self hpp.one_lt q
      simpa [Nat.succ_eq_add_one] using h
    have h5 : IsPrimePow (p ^ (Nat.log p q + 1)) := by
      rw [IsPrimePow]
      exact ⟨p, Nat.log p q + 1, Nat.prime_iff.mp hpp, by omega, rfl⟩
    have h6 : p ^ (Nat.log p q + 1) ≤ q := hmax _ h3 h5
    omega
  have hpsi : Chebyshev.psi (n : ℝ) = Chebyshev.psi (q : ℝ) := by
    rw [Chebyshev.psi_eq_sum_mul_log_prime n, Chebyshev.psi_eq_sum_mul_log_prime q]
    have hprimes : n.primesLE = q.primesLE := by
      ext p
      rw [Nat.mem_primesLE, Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        exact ⟨hmax p hpn (Nat.Prime.isPrimePow hpp), hpp⟩
      · rintro ⟨hpq, hpp⟩
        exact ⟨le_trans hpq hq_le, hpp⟩
    rw [hprimes]
    refine Finset.sum_congr rfl ?_
    intro p hp_mem
    rw [hlog p (Nat.mem_primesLE.mp hp_mem).2]
  have hboundq : Chebyshev.psi (q : ℝ) ≤ (q : ℝ) + 0.94 * √(q : ℝ) :=
    hbound q hq hq_le
  rw [hpsi]
  have hstep : (q : ℝ) + 0.94 * Real.sqrt (q : ℝ) ≤
      (n : ℝ) + 0.94 * Real.sqrt (n : ℝ) := by
    have hqn : (q : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hq_le
    have hsq : Real.sqrt (q : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hqn
    have h0 : (0 : ℝ) ≤ 0.94 := by norm_num
    have := mul_le_mul_of_nonneg_left hsq h0
    linarith
  linarith
