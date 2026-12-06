import GoldbachBridge.ShortTest

namespace GoldbachBridge.RoughReflection

/-- Accumulating factors that are at most A crosses A with a divisor at most A². -/
theorem divisor_between_of_small_factors {A : ℕ} (hA : 1 ≤ A) (xs : List ℕ)
    (hsmall : ∀ x ∈ xs, x ≤ A) (hprod : A ≤ xs.prod) :
    ∃ d, d ∣ xs.prod ∧ A ≤ d ∧ d ≤ A*A := by
  induction xs with
  | nil =>
    exact ⟨1, one_dvd _, hprod, Nat.mul_pos hA hA⟩
  | cons x xs ih =>
    by_cases htail : A ≤ xs.prod
    · obtain ⟨d, hd, hlo, hhi⟩ := ih (fun t ht => hsmall t (List.mem_cons_of_mem _ ht)) htail
      exact ⟨d, hd.trans (dvd_mul_left _ _), hlo, hhi⟩
    · exact ⟨(x::xs).prod, dvd_rfl, hprod,
        Nat.mul_le_mul (hsmall x (List.mem_cons_self ..)) (le_of_lt (lt_of_not_ge htail))⟩

/-- Every smooth integer of sufficient size has a factor in the indicated range.
This includes repeated prime factors. -/
theorem balanced_factor_of_bounded_primes {A m : ℕ} (hA : 1 ≤ A) (ham : A ≤ m)
    (hsmooth : ∀ p, p.Prime → p ∣ m → p ≤ A*A) :
    ∃ a b, a*b = m ∧ A ≤ a ∧ a ≤ A*A := by
  have hm : m ≠ 0 := by omega
  by_cases h : ∃ p, p.Prime ∧ p ∣ m ∧ A ≤ p
  · obtain ⟨p, hp, hd, hlo⟩ := h
    obtain ⟨b, hb⟩ := hd
    exact ⟨p, b, hb.symm, hlo, hsmooth p hp ⟨b, hb⟩⟩
  · have hsmall : ∀ x ∈ m.primeFactorsList, x ≤ A := by
      intro x hx
      have hp := Nat.prime_of_mem_primeFactorsList hx
      have hd := Nat.dvd_of_mem_primeFactorsList hx
      exact le_of_not_ge (fun hax => h ⟨x, hp, hd, hax⟩)
    obtain ⟨a, hd, hlo, hhi⟩ := divisor_between_of_small_factors hA m.primeFactorsList
      hsmall (by simpa [Nat.prod_primeFactorsList hm] using ham)
    rw [Nat.prod_primeFactorsList hm] at hd
    obtain ⟨b, hb⟩ := hd
    exact ⟨a, b, hb.symm, hlo, hhi⟩

/-- Exact row identity before either the GRH estimate or the thin-strip sieve.
Real weights allow arbitrary centering on each row. -/
theorem centered_half_decomposition {ι : Type*} (rows : Finset ι)
    (m : ι → ℕ) (z T : ℕ) (actual model : ι → ℝ) :
    (∑ i ∈ rows, actual i * (signAt z (m i) : ℝ)) =
      (∑ i ∈ rows, model i * (signAt z (m i) : ℝ)) +
      (∑ i ∈ rows, (actual i - model i) * (halfApprox z T (m i) : ℝ)) +
      ∑ i ∈ rows, (actual i - model i) * (halfTail z T (m i) : ℝ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast [halfTail]
  ring

end GoldbachBridge.RoughReflection
