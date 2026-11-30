import Mathlib

theorem Conjectures.Cuts.Taskd8191ca6fc2821beada95a69 : (∀ m p q : ℕ, 1 ≤ m → Nat.Prime p → Nat.Prime q → p+q=6*m+4 →
    p=3 ∨ q=3 ∨ ∃ a b : ℕ, p=6*a+5 ∧ q=6*b+5 ∧ a+b+1=m) := by
  intro m p q hm hp hq hs
  by_cases h3p : p=3
  · exact Or.inl h3p
  by_cases h3q : q=3
  · exact Or.inr (Or.inl h3q)
  right; right
  have oddp := hp.eq_two_or_odd
  have oddq := hq.eq_two_or_odd
  have p3 : ¬3 ∣ p := fun hd => h3p (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have q3 : ¬3 ∣ q := fun hd => h3q (((Nat.dvd_prime hq).mp hd).resolve_left (by decide)).symm
  have residues (k : ℕ) (odd : k % 2 = 1) (h3 : ¬3 ∣ k) : k % 6 = 1 ∨ k % 6 = 5 := by
    have ho : (k % 6) % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    have ht : (k % 6) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
      exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have bound := Nat.mod_lt k (by decide : 0 < 6)
    interval_cases h : k % 6 <;> simp_all
  have rp := residues p (by omega) p3
  have rq := residues q (by omega) q3
  have sumres : (p % 6 + q % 6) % 6 = 4 := by rw [←Nat.add_mod,hs]; omega
  have modp : p % 6 = 5 := by rcases rp with h|h <;> rcases rq with j|j <;> simp_all
  have modq : q % 6 = 5 := by rcases rq with j|j <;> simp_all
  exact ⟨p/6,q/6,by omega,by omega,by omega⟩
