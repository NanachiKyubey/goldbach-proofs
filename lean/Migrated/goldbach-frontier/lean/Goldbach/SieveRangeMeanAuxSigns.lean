import Goldbach.SieveRangeDefs

/-! Pointwise properties of the signed rough-number minorant. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRangeMean

lemma phi_eq_one_iff {z n : ℕ} :
    srPhi z n = 1 ↔ 0 < n ∧ ∀ q ∈ n.primeFactors, z ≤ q := by
  unfold srPhi
  split_ifs <;> simp_all

private lemma phi_div_mark {X n q : ℕ} {p : SRParams} (hq : q ∈ srMarks X p n) :
    srPhi (srZ X p) (n / q) = srPhi (srZ X p) n := by
  obtain ⟨hqf, hz, _⟩ := mem_filter.mp hq
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hqf
  obtain ⟨u, rfl⟩ := hd
  have hu : u ≠ 0 := right_ne_zero_of_mul hn
  simp [srPhi, Nat.mul_div_cancel_left u hp.pos, Nat.pos_of_ne_zero hu,
    Nat.pos_of_ne_zero hn, Nat.primeFactors_mul hp.ne_zero hu, hp.primeFactors, hz]

lemma weight_in_interval {X n : ℕ} {p : SRParams} (hn : n ∈ srI X) :
    srW X p n = Real.log (x X) * (srPhi (srZ X p) n * (1 - (srMarks X p n).card)) := by
  rw [srW, if_pos hn]
  have hs : ∑ q ∈ srMarks X p n, srPhi (srZ X p) (n / q) =
      ∑ _q ∈ srMarks X p n, srPhi (srZ X p) n :=
    sum_congr rfl fun _ hq => phi_div_mark hq
  rw [hs, sum_const, nsmul_eq_mul]
  ring

lemma marks_card_le_length (X : ℕ) (p : SRParams) (n : ℕ) :
    (srMarks X p n).card ≤ n.primeFactorsList.length :=
  (card_filter_le _ _).trans n.primeFactorsList.toFinset_card_le

private lemma rough_length_le_three {X n : ℕ} {p : SRParams} (hX : 1 < X)
    (hn : n ≤ X) (hrough : srPhi (srZ X p) n = 1) :
    n.primeFactorsList.length ≤ 3 := by
  obtain ⟨hnpos, hz⟩ := phi_eq_one_iff.mp hrough
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 ≤ x X := Nat.cast_nonneg X
  have hZ : x X ^ p.t ≤ (srZ X p : ℝ) := Nat.le_ceil _
  have hZ₁ : 1 ≤ srZ X p := Nat.one_le_cast.mp
    ((Real.one_le_rpow hx.le (by linarith only [p.quarter_lt])).trans hZ)
  have hprod : srZ X p ^ n.primeFactorsList.length ≤ n := calc
    _ ≤ n.primeFactorsList.prod := n.primeFactorsList.pow_card_le_prod (srZ X p) fun q hq =>
      hz q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
    _ = n := Nat.prod_primeFactorsList hnpos.ne'
  have hlarge : x X < ((srZ X p : ℝ) ^ 4 : ℝ) := calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < x X ^ (p.t * (4 : ℕ)) := Real.rpow_lt_rpow_of_exponent_lt hx
      (by norm_num; linarith only [p.quarter_lt])
    _ = (x X ^ p.t) ^ (4 : ℕ) := Real.rpow_mul_natCast hx₀ _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hx₀ _) hZ _
  by_contra! h
  have hsmall : srZ X p ^ (4 : ℕ) ≤ X :=
    (pow_le_pow_right₀ hZ₁ (show 4 ≤ n.primeFactorsList.length by omega)).trans (hprod.trans hn)
  change (X : ℝ) < _ at hlarge
  exact hlarge.not_ge (by exact_mod_cast hsmall)

private lemma two_le_length_of_composite {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  by_contra! h
  cases hlist : n.primeFactorsList with
  | nil => exact (Nat.primeFactorsList_ne_nil n).mpr hn hlist
  | cons q rest =>
    have hrest : rest = [] := by
      simp only [hlist, List.length_cons] at h
      exact List.length_eq_zero_iff.mp (by omega)
    subst rest
    have hq : q ∈ n.primeFactorsList := by simp [hlist]
    have heq : q = n := by
      simpa [hlist] using Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    exact hp (heq ▸ Nat.prime_of_mem_primeFactorsList hq)

private lemma weight_prime {X n : ℕ} {p : SRParams} (hX : 16 ≤ X)
    (hn : n ∈ srI X) (hp : n.Prime) :
    srW X p n = Real.log (x X) := by
  have hlo := (mem_Ioc.mp hn).1
  have hXn : X < 4 * n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hlo |>.trans_eq
    (Nat.mul_comm n 4)
  have hx : (16 : ℝ) ≤ x X := Nat.cast_le.mpr hX
  have hx₁ : 1 ≤ x X := by linarith
  have hx₀ : 0 ≤ x X := Nat.cast_nonneg X
  have hxn : x X < 4 * n := by
    change (X : ℝ) < 4 * n
    exact_mod_cast hXn
  have hpow : x X ^ p.t ≤ (n : ℝ) := calc
    _ ≤ Real.sqrt (x X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [p.t_lt_a, p.a_le_third])
    _ ≤ x X / 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]⟩
    _ ≤ _ := by linarith only [hxn]
  have hz : srZ X p ≤ n := Nat.ceil_le.mpr hpow
  have hj : (X / 2).sqrt < n := by
    apply Nat.sqrt_lt'.mpr
    have hsmall : X / 2 < 2 * n := by omega
    have hsq : 2 * n ≤ n ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right n hp.two_le
    exact hsmall.trans_le hsq
  rw [weight_in_interval hn]
  have hphi : srPhi (srZ X p) n = 1 := phi_eq_one_iff.mpr
    ⟨hp.pos, by simpa [hp.primeFactors] using hz⟩
  have hempty : srMarks X p n = ∅ := by
    simp [srMarks, hp.primeFactors, hz, hj]
  simp [hphi, hempty]

private lemma composite_marks_nonempty {X n : ℕ} {p : SRParams}
    (hn : 1 < n) (hhi : n ≤ X / 2) (hp : ¬ n.Prime) (hrough : srPhi (srZ X p) n = 1) :
    (srMarks X p n).Nonempty := by
  have hmin := (Nat.minFac_prime (show n ≠ 1 by omega)).mem_primeFactors
    (Nat.minFac_dvd n) (show n ≠ 0 by omega)
  refine ⟨n.minFac, mem_filter.mpr ⟨hmin, (phi_eq_one_iff.mp hrough).2 _ hmin, ?_⟩⟩
  exact Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hp).trans hhi)

end SieveRangeMean

open SieveRangeMean

/-- Signs and size of the minorant, with the composite factor count taken with multiplicity. -/
theorem sr_signs_of : sr_signs := by
  intro p
  refine ⟨16, by decide, ?_⟩
  intro X hX n
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  by_cases hn : n ∈ srI X
  · have hhi := (mem_Ioc.mp hn).2
    have hn₁ : 1 < n := by
      have := (mem_Ioc.mp hn).1
      omega
    have hprime : n.Prime → srW X p n = Real.log (x X) := weight_prime hX hn
    by_cases hrough : srPhi (srZ X p) n = 1
    · have hlen := rough_length_le_three (show 1 < X by omega) (show n ≤ X by omega) hrough
      have hcard : ((srMarks X p n).card : ℝ) ≤ 3 :=
        Nat.cast_le.mpr ((marks_card_le_length X p n).trans hlen)
      have hW := weight_in_interval hn (p := p)
      rw [hrough, one_mul] at hW
      refine ⟨?_, fun _ => hprime, ?_, fun _ => hrough, ?_⟩
      · rw [hW, abs_mul, abs_of_nonneg hlog, mul_comm (2 : ℝ)]
        have hcard₀ : (0 : ℝ) ≤ (srMarks X p n).card := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith only [hcard], by linarith only [hcard₀]⟩) hlog
      · intro hp
        have hmark : (1 : ℝ) ≤ (srMarks X p n).card :=
          Nat.one_le_cast.mpr (card_pos.mpr (composite_marks_nonempty hn₁ hhi hp hrough))
        rw [hW]
        exact mul_nonpos_of_nonneg_of_nonpos hlog (sub_nonpos.mpr hmark)
      · intro _ hp _
        have := two_le_length_of_composite hn₁ hp
        omega
    · have hphi : srPhi (srZ X p) n = 0 := by
        unfold srPhi at *
        split_ifs at hrough ⊢ <;> simp_all
      have hW : srW X p n = 0 := by rw [weight_in_interval hn, hphi, zero_mul, mul_zero]
      exact ⟨by rw [hW, abs_zero]; positivity, fun _ => hprime, fun _ => hW.le,
        fun h => (h hW).elim, fun _ _ h => (hrough h).elim⟩
  · have hW : srW X p n = 0 := if_neg hn
    exact ⟨by rw [hW, abs_zero]; positivity, fun h => (hn h).elim, fun _ => hW.le,
      fun h => (h hW).elim, fun h => (hn h).elim⟩

end
end Goldbach
