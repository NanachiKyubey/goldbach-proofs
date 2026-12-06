import Goldbach.ParityQuatCount

/-!
# Jacobi's four-square count for odd numbers: `r₄(M) = 8 σ(M)`

From the Hecke recursion `card_Sq_mul_prime` (`ParityQuatCount`) by strong induction on `M`.
-/

open scoped Quaternion
open Finset

namespace Goldbach.Parity

noncomputable section

lemma geom_step (p i : ℕ) :
    ∑ l ∈ range (i + 2), p ^ l = p * ∑ l ∈ range (i + 1), p ^ l + 1 := by
  rw [sum_range_succ' _ (i + 1), mul_sum]
  simp only [pow_succ, pow_zero]
  congr 1
  refine sum_congr rfl (fun l _ => ?_)
  ring

/-- `σ(p² k) + p σ(k) = (p + 1) σ(p k)`, the Hecke relation for `σ` at the prime `p`. -/
lemma sigma_hecke {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) :
    ArithmeticFunction.sigma 1 (p * (p * k)) + p * ArithmeticFunction.sigma 1 k =
      (p + 1) * ArithmeticFunction.sigma 1 (p * k) := by
  obtain ⟨j, k', hk', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.ne_one
  have hcop : ∀ i : ℕ, Nat.Coprime (p ^ i) k' := fun i =>
    Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hp).2 hk')
  have e1 : p * (p * (p ^ j * k')) = p ^ (j + 2) * k' := by ring
  have e2 : p * (p ^ j * k') = p ^ (j + 1) * k' := by ring
  rw [e1, e2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
    ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have g1 := geom_step p (j + 1)
  have g0 := geom_step p j
  have : ∑ l ∈ range (j + 2 + 1), p ^ l + p * ∑ l ∈ range (j + 1), p ^ l =
      (p + 1) * ∑ l ∈ range (j + 1 + 1), p ^ l := by
    rw [g1, g0]
    rw [g0] at g1
    ring
  calc (∑ l ∈ range (j + 2 + 1), p ^ l) * ArithmeticFunction.sigma 1 k' +
      p * ((∑ l ∈ range (j + 1), p ^ l) * ArithmeticFunction.sigma 1 k')
      = (∑ l ∈ range (j + 2 + 1), p ^ l + p * ∑ l ∈ range (j + 1), p ^ l) *
          ArithmeticFunction.sigma 1 k' := by ring
    _ = (p + 1) * ((∑ l ∈ range (j + 1 + 1), p ^ l) * ArithmeticFunction.sigma 1 k') := by
          rw [this]; ring

lemma card_sq4_one : (sq4 1).card = 8 := by
  unfold sq4 box4
  decide +kernel

lemma card_Sq_one : (Sq 1).card = 8 := by
  rw [card_Sq]; exact card_sq4_one

theorem card_Sq_odd : ∀ M : ℕ, M % 2 = 1 → (Sq M).card = 8 * ArithmeticFunction.sigma 1 M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM
    by_cases h1 : M = 1
    · subst h1
      rw [card_Sq_one]
      simp
    · have hM0 : M ≠ 0 := by omega
      have hp : M.minFac.Prime := Nat.minFac_prime h1
      have hp2 : M.minFac ≠ 2 := by
        intro h
        have : 2 ∣ M := h ▸ Nat.minFac_dvd M
        omega
      obtain ⟨n, hn⟩ := Nat.minFac_dvd M
      generalize M.minFac = p at hp hp2 hn
      have hp2' : 2 ≤ p := hp.two_le
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hM0 hn
      have hnM : n < M := by rw [hn]; nlinarith [Nat.pos_of_ne_zero hn0]
      have hnodd : n % 2 = 1 := by
        rcases Nat.even_or_odd n with he | ho
        · exfalso
          have : 2 ∣ M := by rw [hn]; exact Dvd.dvd.mul_left (even_iff_two_dvd.1 he) p
          omega
        · exact Nat.odd_iff.1 ho
      have hcard := card_Sq_mul_prime hp hp2 n
      rw [← hn] at hcard
      by_cases hdvd : p ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        have hk0 : k ≠ 0 := by rintro rfl; simp at hn0
        have hkn : k < M := by
          rw [hn]; nlinarith [Nat.pos_of_ne_zero hk0, hp.two_le]
        have hkodd : k % 2 = 1 := by
          rcases Nat.even_or_odd k with he | ho
          · exfalso
            have : 2 ∣ p * k := Dvd.dvd.mul_left (even_iff_two_dvd.1 he) p
            omega
          · exact Nat.odd_iff.1 ho
        have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
        rw [if_pos (dvd_mul_right p k), hdiv] at hcard
        have i1 := ih (p * k) hnM hnodd
        have i2 := ih k hkn hkodd
        rw [i1, i2] at hcard
        have hs := sigma_hecke hp k hk0
        rw [← hn] at hs
        nlinarith [hcard, hs]
      · rw [if_neg hdvd] at hcard
        have i1 := ih n hnM hnodd
        rw [i1] at hcard
        have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hdvd
        have hσ : ArithmeticFunction.sigma 1 M = (p + 1) * ArithmeticFunction.sigma 1 n := by
          rw [hn, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
            sigma_one_prime hp]
        rw [hσ]
        nlinarith [hcard]

/-- Jacobi's four-square count for odd numbers. -/
theorem jacobiOdd : JacobiOdd := by
  intro M hM
  rw [← card_Sq]
  exact card_Sq_odd M hM

end

end Goldbach.Parity
