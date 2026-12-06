import Goldbach.SieveRange2Defs

/-! Pointwise properties of the stage-2 minorant. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange2Mean

open SieveRangeMean (phi_eq_one_iff)

lemma t_pos {t : ℝ} (ht : sr2Range t) : 0 < t :=
  (by norm_num [sr2T₀] : 0 < sr2T₀).trans ht.1

lemma mem_marks_iff {X n q : ℕ} {t : ℝ} (hn : n ≠ 0) :
    q ∈ sr2Marks X t n ↔ q ∈ sr2Band X t ∧ q ∣ n := by
  simp only [sr2Marks, sr2Band, mem_filter, mem_Icc, Nat.mem_primeFactors]
  tauto

lemma phi_div_of_prime_dvd {z n q : ℕ} (hp : q.Prime) (hd : q ∣ n) (hn : n ≠ 0)
    (hz : z ≤ q) : srPhi z (n / q) = srPhi z n := by
  obtain ⟨u, rfl⟩ := hd
  have hu : u ≠ 0 := right_ne_zero_of_mul hn
  simp [srPhi, Nat.mul_div_cancel_left u hp.pos, Nat.pos_of_ne_zero hu,
    Nat.pos_of_ne_zero hn, Nat.primeFactors_mul hp.ne_zero hu, hp.primeFactors, hz]

lemma weight_in_interval {X n : ℕ} {t : ℝ} (hn : n ∈ srI X) :
    sr2W X t n = Real.log (x X) * (srPhi (sr2Z X t) n * (1 - (sr2Marks X t n).card)) := by
  rw [sr2W, if_pos hn]
  have hs : ∑ q ∈ sr2Marks X t n, srPhi (sr2Z X t) (n / q) =
      ∑ _q ∈ sr2Marks X t n, srPhi (sr2Z X t) n := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hqf, hz, _⟩ := mem_filter.mp hq
    obtain ⟨hp, hd, hn₀⟩ := Nat.mem_primeFactors.mp hqf
    exact phi_div_of_prime_dvd hp hd hn₀ hz
  rw [hs, sum_const, nsmul_eq_mul]
  ring

private lemma rough_length_le {X n : ℕ} {t : ℝ} (hX : 1 < X) (ht : 0 < t)
    (hn : n ≤ X) (hrough : srPhi (sr2Z X t) n = 1) :
    n.primeFactorsList.length ≤ ⌊1 / t⌋₊ := by
  obtain ⟨hnpos, hz⟩ := phi_eq_one_iff.mp hrough
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 ≤ x X := Nat.cast_nonneg X
  have hprod : sr2Z X t ^ n.primeFactorsList.length ≤ n := calc
    _ ≤ n.primeFactorsList.prod := n.primeFactorsList.pow_card_le_prod (sr2Z X t) fun q hq =>
      hz q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
    _ = n := Nat.prod_primeFactorsList hnpos.ne'
  have hpow : x X ^ (t * (n.primeFactorsList.length : ℝ)) ≤ x X := calc
    _ = (x X ^ t) ^ n.primeFactorsList.length := Real.rpow_mul_natCast hx₀ _ _
    _ ≤ (sr2Z X t : ℝ) ^ n.primeFactorsList.length :=
      pow_le_pow_left₀ (Real.rpow_nonneg hx₀ _) (Nat.le_ceil _) _
    _ ≤ x X := by
      change (sr2Z X t : ℝ) ^ _ ≤ (X : ℝ)
      exact_mod_cast hprod.trans hn
  apply (Nat.le_floor_iff (by positivity)).mpr
  apply (le_div_iff₀ ht).mpr
  by_contra! h
  have hgt : x X < x X ^ (t * (n.primeFactorsList.length : ℝ)) := calc
    _ = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by rwa [mul_comm])
  exact hgt.not_ge hpow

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

private lemma weight_prime {X n : ℕ} {t : ℝ} (ht : sr2Range t) (hX : 16 ≤ X)
    (hn : n ∈ srI X) (hp : n.Prime) : sr2W X t n = Real.log (x X) := by
  have hlo := (mem_Ioc.mp hn).1
  have hXn : X < 4 * n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hlo |>.trans_eq
    (Nat.mul_comm n 4)
  have hx : (16 : ℝ) ≤ x X := Nat.cast_le.mpr hX
  have hx₁ : 1 ≤ x X := by linarith
  have hx₀ : 0 ≤ x X := Nat.cast_nonneg X
  have hxn : x X < 4 * n := by
    change (X : ℝ) < 4 * n
    exact_mod_cast hXn
  have hpow : x X ^ t ≤ (n : ℝ) := calc
    _ ≤ Real.sqrt (x X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [ht.2])
    _ ≤ x X / 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]⟩
    _ ≤ _ := by linarith only [hxn]
  have hz : sr2Z X t ≤ n := Nat.ceil_le.mpr hpow
  have hj : (X / 2).sqrt < n := by
    apply Nat.sqrt_lt'.mpr
    have hsmall : X / 2 < 2 * n := by omega
    have hsq : 2 * n ≤ n ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right n hp.two_le
    exact hsmall.trans_le hsq
  have hphi : srPhi (sr2Z X t) n = 1 := phi_eq_one_iff.mpr
    ⟨hp.pos, by simpa [hp.primeFactors] using hz⟩
  have hempty : sr2Marks X t n = ∅ := by simp [sr2Marks, hp.primeFactors, hz, hj]
  rw [weight_in_interval hn]
  simp [hphi, hempty]

private lemma composite_marks_nonempty {X n : ℕ} {t : ℝ}
    (hn : 1 < n) (hhi : n ≤ X / 2) (hp : ¬ n.Prime) (hrough : srPhi (sr2Z X t) n = 1) :
    (sr2Marks X t n).Nonempty := by
  have hmin := (Nat.minFac_prime (show n ≠ 1 by omega)).mem_primeFactors
    (Nat.minFac_dvd n) (show n ≠ 0 by omega)
  refine ⟨n.minFac, mem_filter.mpr ⟨hmin, (phi_eq_one_iff.mp hrough).2 _ hmin, ?_⟩⟩
  exact Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hp).trans hhi)

end SieveRange2Mean

open SieveRange2Mean

theorem sr2_signs_of : sr2_signs := by
  intro t ht
  refine ⟨16, by decide, ?_⟩
  intro X hX n
  have ht₀ := t_pos ht
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hbudget : 0 ≤ (1 / t + 1) * Real.log (x X) := by positivity
  by_cases hn : n ∈ srI X
  · have hhi := (mem_Ioc.mp hn).2
    have hn₁ : 1 < n := by
      have := (mem_Ioc.mp hn).1
      omega
    have hprime : n.Prime → sr2W X t n = Real.log (x X) := weight_prime ht hX hn
    by_cases hrough : srPhi (sr2Z X t) n = 1
    · have hlen := rough_length_le (show 1 < X by omega) ht₀ (show n ≤ X by omega) hrough
      have hcardN : (sr2Marks X t n).card ≤ n.primeFactorsList.length :=
        (card_filter_le _ _).trans n.primeFactorsList.toFinset_card_le
      have hcard : ((sr2Marks X t n).card : ℝ) ≤ 1 / t :=
        (Nat.cast_le.mpr (hcardN.trans hlen)).trans (Nat.floor_le (by positivity))
      have hW := weight_in_interval hn (t := t)
      rw [hrough, one_mul] at hW
      refine ⟨?_, fun _ => hprime, ?_, fun _ => hrough, ?_⟩
      · rw [hW, abs_mul, abs_of_nonneg hlog, mul_comm (1 / t + 1)]
        have hcard₀ : (0 : ℝ) ≤ (sr2Marks X t n).card := Nat.cast_nonneg _
        have hinv : 0 ≤ 1 / t := by positivity
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith, by linarith⟩) hlog
      · intro hp
        have hmark : (1 : ℝ) ≤ (sr2Marks X t n).card :=
          Nat.one_le_cast.mpr (card_pos.mpr (composite_marks_nonempty hn₁ hhi hp hrough))
        rw [hW]
        exact mul_nonpos_of_nonneg_of_nonpos hlog (sub_nonpos.mpr hmark)
      · exact fun _ hp _ => ⟨two_le_length_of_composite hn₁ hp, hlen⟩
    · have hphi : srPhi (sr2Z X t) n = 0 := by
        unfold srPhi at *
        split_ifs at hrough ⊢ <;> simp_all
      have hW : sr2W X t n = 0 := by rw [weight_in_interval hn, hphi, zero_mul, mul_zero]
      exact ⟨by simpa [hW] using hbudget, fun _ => hprime, fun _ => hW.le,
        fun h => (h hW).elim, fun _ _ h => (hrough h).elim⟩
  · have hW : sr2W X t n = 0 := if_neg hn
    exact ⟨by simpa [hW] using hbudget, fun h => (hn h).elim, fun _ => hW.le,
      fun h => (h hW).elim, fun h => (hn h).elim⟩

end
end Goldbach
