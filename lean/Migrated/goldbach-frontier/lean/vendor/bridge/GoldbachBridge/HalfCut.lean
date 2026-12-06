import GoldbachBridge.CofactorTail
import Mathlib.Tactic.NormNum

/-! A short-divisor approximation to the opposite signed weight.
All finite cutoffs use d ≤ T, and the small-prime core uses p < z. -/
namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

def shortDivisors (T m : ℕ) : Finset ℕ := m.divisors.filter (· ≤ T)

def halfApprox (z T m : ℕ) : ℤ :=
  2 * clipMu (T + 1) m - clipMu (T + 1) (smallCore z m)

def halfTail (z T m : ℕ) : ℤ := signAt z m - halfApprox z T m

theorem clipMu_sum_short (T m : ℕ) :
    clipMu (T+1) m = ∑ d ∈ shortDivisors T m, moebius d := by
  simp [clipMu, shortDivisors, Finset.sum_filter]

/-- A prime larger than the cutoff cannot appear in a small divisor. -/
theorem shortDivisors_large_prime {p h T : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hcut : h ≤ T) (hlarge : T < p) : shortDivisors T (p*h) = h.divisors := by
  ext d
  simp only [shortDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hdT⟩
    have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp.pos hh)
    have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
      intro hpd
      have := Nat.le_of_dvd hdpos hpd
      omega)).symm
    exact ⟨hcop.dvd_of_dvd_mul_left hd, hh.ne'⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨hd.trans (dvd_mul_left h p), (Nat.mul_pos hp.pos hh).ne'⟩,
      (Nat.le_of_dvd hh hd).trans hcut⟩

private theorem clipMu_full {T h : ℕ} (hh : 0 < h) (hcut : h ≤ T) :
    clipMu (T+1) h = if h = 1 then 1 else 0 := by
  rw [clipMu_sum_short]
  have heq : shortDivisors T h = h.divisors := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    exact (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hd)).trans hcut
  rw [heq, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private theorem core_le {z h : ℕ} (hh : 0 < h) : smallCore z h ≤ h := by
  apply Nat.le_of_dvd hh
  exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
    h.prod_primeFactors_dvd

private theorem core_pos' (z h : ℕ) : 0 < smallCore z h := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem core_large_prime {z p h : ℕ} (hp : p.Prime) (hh : 0 < h) (hzp : z ≤ p) :
    smallCore z (p*h) = smallCore z h := by
  simp [smallCore, Nat.primeFactors_mul hp.ne_zero hh.ne', hp.primeFactors,
    Finset.filter_insert, not_lt_of_ge hzp]

theorem sign_as_indicators {z m : ℕ} (hm : z ≤ m) :
    signAt z m = 2 * (if m.Prime then 1 else 0) - gate z m := by
  by_cases hp : m.Prime
  · simp [signAt, primeHit, compHit, gate, hp, hm]
  · by_cases hr : z ≤ m.minFac <;> simp [signAt, primeHit, compHit, gate, hp, hr]

/-- Exact elimination of every integer with a large prime factor and a short
complement. The short complement may have arbitrarily many prime factors. -/
theorem halfTail_large_prime {z T p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hcut : h ≤ T) (hlarge : T < p) (hzp : z ≤ p) : halfTail z T (p*h) = 0 := by
  have hpm := Nat.le_mul_of_pos_right p hh
  have hpm1 : 1 < p*h := lt_of_lt_of_le hp.one_lt hpm
  have hfull : clipMu (T+1) (p*h) = if h = 1 then 1 else 0 := by
    rw [clipMu_sum_short, shortDivisors_large_prime hp hh hcut hlarge,
      ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hcore := core_large_prime hp hh hzp
  have hbound : smallCore z (p*h) ≤ T := hcore ▸ (core_le hh).trans hcut
  have hcorefull := clipMu_full (core_pos' z (p*h)) hbound
  have hprime : (p*h).Prime ↔ h = 1 := by
    simp [Nat.prime_mul_iff, hp, hp.ne_one]
  rw [halfTail, halfApprox, hfull, hcorefull, sign_as_indicators (hzp.trans hpm)]
  simp only [hprime, smallCore_eq_one_iff hpm1, gate]
  ring

theorem halfTail_prime {z T p : ℕ} (hp : p.Prime) (hT : 0 < T)
    (hlarge : T < p) (hzp : z ≤ p) : halfTail z T p = 0 := by
  simpa using halfTail_large_prime (h := 1) hp (by decide) hT hlarge hzp

/-- On a composite whose least prime factor exceeds T, the finite residual is −2. -/
theorem halfTail_above {z T m : ℕ} (hT : 0 < T) (hz : z ≤ T+1)
    (hm : 1 < m) (hc : ¬m.Prime) (hr : T < m.minFac) : halfTail z T m = -2 := by
  have hrough : T+1 ≤ m.minFac := hr
  have hzrough := hz.trans hrough
  have hclip := clipMu_smallCore (z := T+1) (m := m) (by omega)
  rw [(smallCore_eq_one_iff hm).mpr hrough] at hclip
  rw [halfTail, halfApprox, ← hclip, (smallCore_eq_one_iff hm).mpr hzrough]
  simp [signAt, primeHit, compHit, hc, hzrough, clipMu, (show 1 ≤ T by omega)]

/-- Except for the thin range in which both factors exceed T, no semiprime
survives. The statement includes prime squares. -/
theorem halfTail_semiprime {z T p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hT : 0 < T) (hz : z ≤ T) (hpq : p ≤ q) (hprod : T*T < p*q) :
    halfTail z T (p*q) = if p ≤ T then 0 else -2 := by
  by_cases hpt : p ≤ T
  · have hqt : T < q := by
      by_contra! h
      exact (not_le_of_gt hprod) (Nat.mul_le_mul hpt h)
    rw [if_pos hpt, Nat.mul_comm p q]
    exact halfTail_large_prime hq hp.pos hpt hqt (hz.trans hqt.le)
  · rw [if_neg hpt]
    have hm : 1 < p*q := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ hq.pos)
    have hcomp : ¬ (p*q).Prime := by simp [Nat.prime_mul_iff, hp, hq, hp.ne_one, hq.ne_one]
    have hr : T < (p*q).minFac := by
      have pp := Nat.minFac_prime (n := p*q) (by omega)
      rcases (pp.dvd_mul.mp (Nat.minFac_dvd (p*q))) with ha | hb
      · have := (Nat.prime_dvd_prime_iff_eq pp hp).mp ha
        omega
      · have := (Nat.prime_dvd_prime_iff_eq pp hq).mp hb
        omega
    exact halfTail_above hT (by omega) hm hcomp hr

/-- The sign of the open upper bound permits aggregation over all three bands. -/
theorem goldbach_of_smooth_margin {N y z : ℕ} {U model err discard : ℝ}
    (hU : 0 < U) (hy : y ≤ z)
    (hstart : (6059 / 5000 : ℝ)*U ≤ (excess (central N) N z y : ℝ))
    (hm : model ≤ (858 / 1000 : ℝ)*U) (he : err ≤ (6/25 : ℝ)*U)
    (hd : discard ≤ (1073 / 10000 : ℝ)*U)
    (hcover : (loss (central N) N z y z : ℝ) ≤ model + err + discard) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p + q = N := by
  apply goldbach_of_loss_lt (central N) N z y (central_reflect N) hy
  exact_mod_cast (show (loss (central N) N z y z : ℝ) < (excess (central N) N z y : ℝ) by
    linarith)

end GoldbachBridge.RoughReflection
