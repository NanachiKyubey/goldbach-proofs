import Goldbach.SieveRangeDefs
import Goldbach.GeneralModel

/-! Local divisor weights for the mixed model. -/

namespace Goldbach

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

namespace SieveRangeGap

private lemma squarefree_divisor_sum {r : ℕ} (hr : Squarefree r) :
    (∑ d ∈ r.divisors, (μ d : ℝ) * ((d : ℝ) / d.totient)) = (μ r : ℝ) / r.totient := by
  let f : ArithmeticFunction ℝ := ⟨fun d => (μ d : ℝ) * ((d : ℝ) / d.totient), by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro j k hjk
    change (μ (j * k) : ℝ) * ((↑(j * k) : ℝ) / (j * k).totient) = f j * f k
    rw [isMultiplicative_moebius.map_mul_of_coprime hjk, Nat.totient_mul hjk]
    simp only [f, ArithmeticFunction.coe_mk, Int.cast_mul, Nat.cast_mul, div_eq_mul_inv, mul_inv]
    ring
  change (∑ d ∈ r.divisors, f d) = _
  rw [← hf.prodPrimeFactors_one_add_of_squarefree hr, ← isMultiplicative_moebius.prod_primeFactors hr,
    ModelCount.totient_eq_prod_of_squarefree r hr, Int.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun q hq => ?_
  have hp := Nat.prime_of_mem_primeFactors hq
  have hne : (q : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < q := Nat.one_lt_cast.mpr hp.one_lt
    linarith
  simp only [f, ArithmeticFunction.coe_mk, moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one, Int.cast_neg, Int.cast_one]
  field_simp
  ring

private lemma density_at_modulus {n q : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ q.divisors.filter (fun d => n.Coprime d),
      (d : ℝ) / d.totient * ((μ q : ℝ) * (μ (q / d) : ℝ) / q.totient)) =
      (μ q : ℝ) ^ 2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ) ^ 2 := by
  by_cases hq : Squarefree q
  · let g := q.gcd n
    let r := q / g
    have hgr : g * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    have hsq : Squarefree (g * r) := hgr ▸ hq
    have hr := hsq.of_mul_right
    have hrn : r.Coprime n := Nat.coprime_div_gcd_of_squarefree hq hn
    have hdiv : q.divisors.filter (fun d => n.Coprime d) = r.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdq, _⟩, hnd⟩
        have hdg := hnd.symm.coprime_dvd_right (Nat.gcd_dvd_right q n)
        exact ⟨hdg.dvd_of_dvd_mul_left (hgr.symm ▸ hdq), hr.ne_zero⟩
      · rintro ⟨hdr, _⟩
        exact ⟨⟨hgr ▸ dvd_mul_of_dvd_right hdr g, hq.ne_zero⟩, (hrn.coprime_dvd_left hdr).symm⟩
    have hterm (d : ℕ) (hd : d ∈ r.divisors) :
        (μ q : ℝ) * (μ (q / d) : ℝ) = (μ d : ℝ) := by
      have hdq : d ∣ q := (Nat.mem_divisors.mp (mem_filter.mp (hdiv.symm ▸ hd)).1).1
      have hdprod : d * (q / d) = q := Nat.mul_div_cancel' hdq
      have hsq' : Squarefree (d * (q / d)) := by rw [hdprod]; exact hq
      have hμ := moebius_sq_eq_one_of_squarefree hsq'.of_mul_right
      have hμ' : (μ (q / d) : ℝ) ^ 2 = 1 := by exact_mod_cast hμ
      have hm := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq')
      rw [hdprod] at hm
      rw [hm, Int.cast_mul, mul_assoc, ← sq, hμ', mul_one]
    have htot : (q.totient : ℝ) = (g.totient : ℝ) * (r.totient : ℝ) := by
      rw [← hgr, Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq), Nat.cast_mul]
    rw [hdiv, sum_congr rfl (fun d hd => by rw [hterm d hd])]
    have hmove : (∑ d ∈ r.divisors, (d : ℝ) / d.totient * ((μ d : ℝ) / q.totient)) =
        (∑ d ∈ r.divisors, (μ d : ℝ) * ((d : ℝ) / d.totient)) / q.totient := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    have hright : (μ q : ℝ) ^ 2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ) ^ 2 =
        (g.totient : ℝ)⁻¹ * ((μ r : ℝ) * ((r.totient : ℝ) ^ 2)⁻¹) := by
      rw [GeneralTargets.ramanujanInt_cast_eq hq.ne_zero]
      have hqg : (g * r).gcd n = g := by rw [hgr]
      have ht := ModelCount.term_mul g r n hsq hqg
      rw [hgr] at ht
      calc
        _ = ((μ q : ℝ) / q.totient) ^ 2 * ModelCount.ram q n := by ring
        _ = _ := ht
    rw [hmove, squarefree_divisor_sum hr, hright, htot]
    ring
  · simp [moebius_eq_zero_of_not_squarefree hq]

end SieveRangeGap

open SieveRangeGap

/-- The truncated series is the unit-class local factor of the divisor model. -/
theorem sr_model_density_of : sr_model_density := by
  intro R n _hR hn
  unfold singularTrunc
  calc
    (∑ d ∈ (Icc 1 R).filter (fun d => n.Coprime d), modelWeight R d / (d.totient : ℝ)) =
        ∑ d ∈ (Icc 1 R).filter (fun d => n.Coprime d),
          ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ q),
            (d : ℝ) / d.totient * ((μ q : ℝ) * (μ (q / d) : ℝ) / q.totient) := by
      refine sum_congr rfl fun d _ => ?_
      rw [modelWeight, mul_div_right_comm, mul_sum]
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ q.divisors.filter (fun d => n.Coprime d),
          (d : ℝ) / d.totient * ((μ q : ℝ) * (μ (q / d) : ℝ) / q.totient) := by
      refine sum_comm' (h := fun d q => ?_)
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, hc⟩, hq, hdq⟩
        exact ⟨⟨⟨hdq, by omega⟩, hc⟩, hq⟩
      · rintro ⟨⟨⟨hdq, hq₀⟩, hc⟩, hq⟩
        have hqpos := Nat.pos_of_ne_zero hq₀
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdq hqpos, (Nat.le_of_dvd hqpos hdq).trans hq.2⟩, hc⟩,
          hq, hdq⟩
    _ = _ := sum_congr rfl fun _ _ => density_at_modulus (by omega)

end Goldbach
