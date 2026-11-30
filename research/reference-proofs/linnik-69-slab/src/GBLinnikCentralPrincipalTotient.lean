import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GBLinnikCentralPrincipalGamma

private def evenFactor (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private theorem evenFactor_mul {a b : ℕ} (h : a.Coprime b) :
    evenFactor (a*b) = evenFactor a * evenFactor b := by
  have hd := Nat.prime_two.dvd_mul (m := a) (n := b)
  by_cases ha : 2 ∣ a <;> by_cases hb : 2 ∣ b
  · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ha hb h).elim
  all_goals simp [evenFactor, hd, ha, hb]

private theorem le_evenFactor_totient_sq (n : ℕ) :
    n ≤ evenFactor n * n.totient^2 := by
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n => n ≤ evenFactor n * n.totient^2) ?_ (by simp) (by simp [evenFactor]) ?_ n
  · intro p k hp hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp,pow_succ,mul_pow]
    have hj : 1 ≤ p^j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hJ : p^j ≤ (p^j)^2 := by simpa [pow_two] using Nat.mul_le_mul_left (p^j) hj
    by_cases h : p = 2
    · subst p
      have hd : 2 ∣ 2^j*2 := dvd_mul_left _ _
      simp only [evenFactor, hd, if_pos, Nat.reduceSub, one_pow, mul_one]
      exact (show 2^j*2 = 2*2^j by ac_rfl).le.trans (Nat.mul_le_mul_left 2 hJ)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hL : p ≤ (p-1)^2 := by
        have hB : p ≤ 2*(p-1) := by omega
        have hC : 2 ≤ p-1 := by omega
        exact hB.trans (by simpa [pow_two] using Nat.mul_le_mul_right (p-1) hC)
      have hF : 1 ≤ evenFactor (p^j*p) := by unfold evenFactor; split <;> omega
      calc
        p^j*p ≤ (p^j)^2*(p-1)^2 := Nat.mul_le_mul hJ hL
        _ ≤ evenFactor (p^j*p)*((p^j)^2*(p-1)^2) := by
          simpa using (Nat.mul_le_mul_right ((p^j)^2*(p-1)^2) hF)
  · intro a b _ _ hc ha hb
    rw [evenFactor_mul hc, Nat.totient_mul hc,mul_pow]
    calc
      a*b ≤ (evenFactor a*a.totient^2)*(evenFactor b*b.totient^2) := Nat.mul_le_mul ha hb
      _ = _ := by ring

theorem le_twice_totient_sq (q : ℕ) : q ≤ 2*q.totient^2 :=
  (le_evenFactor_totient_sq q).trans (Nat.mul_le_mul_right _ (by unfold evenFactor; split <;> omega))

#print axioms le_twice_totient_sq
end GBLinnikCentralPrincipalGamma
