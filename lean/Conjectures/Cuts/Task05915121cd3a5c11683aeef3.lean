import Mathlib
import Conjectures.QuadraticPrimes.SieveMobiusCount

/-!
# Möbius expansion of the quadratic survivors over a dyadic block

For every `n`, the window `Finset.Ioc (n / 2) n` and the cutoff `z = Nat.nthRoot 5 (n ^ 2)`, the
count of window points `k` with `z < (4 * k ^ 2 + 1).minFac` is expanded by Möbius inversion over
the divisors of `primorial z`.  The pointwise Möbius expansion is the accepted lemma
`Conjectures.QuadraticPrimes.SieveMobiusCount_aux.main`; the remaining work is the identification
of the coprimality condition `Nat.Coprime (4 * k ^ 2 + 1) (primorial z)` with the roughness
condition `z < (4 * k ^ 2 + 1).minFac`, and the exchange of the outer block sum.
-/

namespace Conjectures.Cuts.Task05915121cd3a5c11683aeef3_aux

open Finset

/-- The quadratic value of the sieve. -/
def f (k : ℕ) : ℕ := 4 * k ^ 2 + 1

lemma one_lt_f {k : ℕ} (hk : 1 ≤ k) : 1 < f k := by
  unfold f
  nlinarith

/-- Coprimality to the primorial is the same as roughness of the smallest prime factor. -/
lemma coprime_primorial_iff {m z : ℕ} (hm : 1 < m) :
    Nat.Coprime m (primorial z) ↔ z < m.minFac := by
  constructor
  · intro hcop
    by_contra hle
    have hle' : m.minFac ≤ z := Nat.le_of_not_lt hle
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    have hpz : m.minFac ∣ primorial z := hp.dvd_primorial_iff.mpr hle'
    have hg : m.minFac ∣ Nat.gcd m (primorial z) := Nat.dvd_gcd hpm hpz
    have hg1 : Nat.gcd m (primorial z) = 1 := hcop
    rw [hg1] at hg
    exact hp.not_dvd_one hg
  · intro hz
    have hg1 : Nat.gcd m (primorial z) = 1 := by
      by_contra hg
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_left m (primorial z))
      have hpz : p ∣ primorial z := dvd_trans hpg (Nat.gcd_dvd_right m (primorial z))
      have hple : p ≤ z := hp.dvd_primorial_iff.mp hpz
      have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
      omega
    exact hg1

/-- Pointwise Möbius expansion of the rough window count. -/
lemma pointwise (n : ℕ) :
    (((Ioc (n / 2) n).filter (fun k => Nat.nthRoot 5 (n ^ 2) < (f k).minFac)).card : ℝ) =
      ∑ d ∈ (primorial (Nat.nthRoot 5 (n ^ 2))).divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (((Ioc (n / 2) n).filter (fun k => d ∣ f k)).card : ℝ) := by
  have hset : (Ioc (n / 2) n).filter (fun k => Nat.nthRoot 5 (n ^ 2) < (f k).minFac) =
      (Ioc (n / 2) n).filter
        (fun k => Nat.Coprime (f k) (primorial (Nat.nthRoot 5 (n ^ 2)))) := by
    refine filter_congr fun k hk => ?_
    have hk1 : 1 ≤ k := by
      have := mem_Ioc.mp hk
      omega
    exact (coprime_primorial_iff (one_lt_f hk1)).symm
  have hZ := Conjectures.QuadraticPrimes.SieveMobiusCount_aux.main f (Ioc (n / 2) n)
    (primorial (Nat.nthRoot 5 (n ^ 2))) (primorial_ne_zero (Nat.nthRoot 5 (n ^ 2)))
  have hR := congrArg (fun t : ℤ => (t : ℝ)) hZ
  rw [hset]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hR

end Conjectures.Cuts.Task05915121cd3a5c11683aeef3_aux

theorem Conjectures.Cuts.Task05915121cd3a5c11683aeef3 :
∀ (x1 : ℕ),   (1 : ℕ) ≤ x1 →     have x3 : Finset ℕ := Finset.Ioc x1 ((2 : ℕ) * x1);     have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.Ioc (x4 / (2 : ℕ)) x4;     have x5 : ℕ → ℕ := fun (x5 : ℕ) => (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ);     have x6 : ℕ → ℕ := fun (x6 : ℕ) => Nat.nthRoot (5 : ℕ) (x6 ^ (2 : ℕ));     have x7 : ℕ → ℝ := fun (x7 : ℕ) => ↑{x8 ∈ x4 x7 | x6 x7 < (x5 x8).minFac}.card;     have x8 : ℝ := ∑ x8 ∈ x3, ∑ x9 ∈ (primorial (x6 x8)).divisors, ↑(ArithmeticFunction.moebius x9) * ↑{x10 ∈ x4 x8 | x9 ∣ x5 x10}.card;     ∑ x9 ∈ x3, x7 x9 = x8 := by
  intro x1 _
  exact Finset.sum_congr rfl fun n _ =>
    Conjectures.Cuts.Task05915121cd3a5c11683aeef3_aux.pointwise n
