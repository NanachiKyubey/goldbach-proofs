import Mathlib

-- child 1 zh: 旧论文对应的模 6 余 4 坏目标类具有指定指数的幂节省。
-- child 1 en: The old-paper residue class four modulo six has the specified power-saving exceptional bound.
-- child 2 zh: 其余偶数坏目标类具有相同指数的幂节省。
-- child 2 en: All remaining even bad targets have the exceptional bound with the same exponent.

theorem Conjectures.Cuts.Cut1238b226cb2a49819b3a063c
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((({m ∈ {m ∈ Finset.Icc 4 X | Even m ∧ ¬ ∃ p ∈ Finset.range (m+1), ∃ q ∈ Finset.range (m+1),
    (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧
    (3 < q ∧ Nat.Prime q ∧ ¬ 9 ∣ q+2 ∧ ((q+2)/(if 3 ∣ q+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ p+q=m} | m % 6 = 4}).card : ℝ) ≤
          C*(X : ℝ)^(1-(1/10000 : ℝ))))
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((({m ∈ {m ∈ Finset.Icc 4 X | Even m ∧ ¬ ∃ p ∈ Finset.range (m+1), ∃ q ∈ Finset.range (m+1),
    (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧
    (3 < q ∧ Nat.Prime q ∧ ¬ 9 ∣ q+2 ∧ ((q+2)/(if 3 ∣ q+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ p+q=m} | ¬ m % 6 = 4}).card : ℝ) ≤
          C*(X : ℝ)^(1-(1/10000 : ℝ)))) :
    (by
      classical
      let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
      exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) := by
  classical
  obtain ⟨C₁, hC₁, hN₁⟩ := h₁
  obtain ⟨C₂, hC₂, hN₂⟩ := h₂
  refine ⟨C₁+C₂, add_pos hC₁ hC₂, ?_⟩
  intro X hX
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  let D := (Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p ∈ Finset.range (m+1), ∃ q ∈ Finset.range (m+1),
    (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧
    (3 < q ∧ Nat.Prime q ∧ ¬ 9 ∣ q+2 ∧ ((q+2)/(if 3 ∣ q+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ p+q=m)
  let B := (Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)
  have hleft := hN₁ X hX
  have hright := hN₂ X hX
  have hcard := Finset.card_filter_add_card_filter_not (s := D) (p := fun m => m % 6 = 4)
  have hcardR : (D.card : ℝ) = ((D.filter (fun m => m % 6 = 4)).card : ℝ) + ((D.filter (fun m => ¬ m % 6 = 4)).card : ℝ) := by
    exact_mod_cast hcard.symm
  have hsum : (D.card : ℝ) ≤ (C₁+C₂)*(X : ℝ)^(1-(1/10000 : ℝ)) := by
    rw [hcardR]
    calc
      _ ≤ C₁*(X : ℝ)^(1-(1/10000 : ℝ)) + C₂*(X : ℝ)^(1-(1/10000 : ℝ)) := add_le_add hleft hright
      _ = (C₁+C₂)*(X : ℝ)^(1-(1/10000 : ℝ)) := by ring
  have hrepr (m : ℕ) :
      (∃ p ∈ Finset.range (m+1), ∃ q ∈ Finset.range (m+1), ok p ∧ ok q ∧ p+q=m) ↔
      (∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m) := by
    constructor
    · rintro ⟨p, hp, q, hq, hok⟩
      exact ⟨p, q, hok⟩
    · rintro ⟨p, q, hok⟩
      have heq : p+q=m := hok.2.2
      have hp_le : p ≤ m := by omega
      have hq_le : q ≤ m := by omega
      exact ⟨p, Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), q,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), hok⟩
  have hbad (m : ℕ) : (Even m ∧ ¬ ∃ p ∈ Finset.range (m+1), ∃ q ∈ Finset.range (m+1),
    (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧
    (3 < q ∧ Nat.Prime q ∧ ¬ 9 ∣ q+2 ∧ ((q+2)/(if 3 ∣ q+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ p+q=m) ↔ (Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m) := by
    exact and_congr Iff.rfl (not_congr (hrepr m))
  have hsets : D = B := by
    ext m
    simp only [D, B, Finset.mem_filter]
    exact and_congr Iff.rfl (hbad m)
  rw [hsets] at hsum
  convert hsum using 1
