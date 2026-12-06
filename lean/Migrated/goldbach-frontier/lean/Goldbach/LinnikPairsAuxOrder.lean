import Goldbach.LinnikDefs

/-! Averaging the divisor weights over ordered, distinct powers of two. -/

namespace Goldbach

open Finset Linnik
open scoped Classical

noncomputable section

namespace LinnikPairs

lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs
  · refine prod_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  · exact le_rfl

lemma localMass_nonneg (n : ℕ) : 0 ≤ localMass n :=
  sum_nonneg fun _ _ => hWeight_nonneg _

lemma orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d :=
  div_nonneg (hWeight_nonneg _) (Nat.cast_nonneg _)

lemma sigma_nonneg : 0 ≤ sigma := tsum_nonneg orderTerm_nonneg

lemma C₂_nonneg : 0 ≤ C₂ := by
  apply tprod_nonneg
  intro p
  unfold twinFactor
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    have hden : 1 ≤ ((p : ℝ) - 1)^2 := by
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    exact sub_nonneg.mpr (div_le_one (zero_lt_one.trans_le hden) |>.mpr hden)
  · exact zero_le_one

lemma series_nonneg (h : ℕ) : 0 ≤ series h := by
  unfold series
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) (localMass_nonneg _)
  · exact le_rfl

lemma dist_two_pow_pos {ν μ : ℕ} (h : ν ≠ μ) : 0 < Nat.dist (2^ν) (2^μ) :=
  Nat.pos_of_ne_zero fun heq =>
    h (Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) (Nat.eq_of_dist_eq_zero heq))

lemma dist_two_pow_le {ν μ l : ℕ} (hν : ν ≤ l) (hμ : μ ≤ l) :
    Nat.dist (2^ν) (2^μ) ≤ 2^l := by
  have Hν : (2 : ℕ)^ν ≤ 2^l := Nat.pow_le_pow_right (by decide) hν
  have Hμ : (2 : ℕ)^μ ≤ 2^l := Nat.pow_le_pow_right (by decide) hμ
  rcases le_total ((2 : ℕ)^ν) ((2 : ℕ)^μ) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.sub_le _ _).trans Hμ
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.sub_le _ _).trans Hν

lemma dist_two_pow_even {ν μ : ℕ} (hν : 0 < ν) (hμ : 0 < μ) :
    Even (Nat.dist (2^ν) (2^μ)) := by
  have hν' : 2 ∣ (2 : ℕ)^ν := dvd_pow_self 2 hν.ne'
  have hμ' : 2 ∣ (2 : ℕ)^μ := dvd_pow_self 2 hμ.ne'
  unfold Nat.dist
  exact even_iff_two_dvd.mpr (dvd_add (Nat.dvd_sub hν' hμ') (Nat.dvd_sub hμ' hν'))

private lemma ord_pos {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁]
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have h := orderOf_pos u
  rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_two] at h

private lemma dvd_dist_two_pow {d : ℕ} (hd : Odd d) (ν μ : ℕ) :
    d ∣ Nat.dist (2^ν) (2^μ) ↔ ord d ∣ Nat.dist ν μ := by
  wlog h : μ ≤ ν
  · rw [Nat.dist_comm (2^ν) (2^μ), Nat.dist_comm ν μ]
    exact this hd μ ν (by omega)
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  have hle : (2 : ℕ)^μ ≤ 2^ν := Nat.pow_le_pow_right (by decide) h
  rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right hle,
    ← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_two, ord, if_neg hd₁, orderOf_dvd_iff_pow_eq_one]
  have hpow : (2 : ZMod d)^ν = (2 : ZMod d)^(ν - μ) * (2 : ZMod d)^μ := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hu : IsUnit (2 : ZMod d) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_two] using
      (ZMod.unitOfCoprime 2 hd.coprime_two_left).isUnit
  constructor
  · intro he
    apply (hu.pow μ).mul_right_cancel
    rw [← hpow, ← he, one_mul]
  · intro he
    rw [hpow, he, one_mul]

private lemma order_row_card (l ν o : ℕ) (hν : ν ∈ Icc 1 l) (ho : 0 < o) :
    (((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)).card ≤ (l - 1) / o := by
  let A := ((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)
  change A.card ≤ _
  rw [← card_filter_add_card_filter_not (s := A) (fun μ => μ < ν)]
  have hν' := mem_Icc.mp hν
  have h₁ : (A.filter (fun μ => μ < ν)).card ≤ (ν - 1) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => ν - μ) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hlt⟩ := mem_filter.mp hm
      have hm₁ := (mem_Icc.mp (mem_of_mem_erase (mem_filter.mp hmA).1)).1
      have hdvd := (mem_filter.mp hmA).2
      rw [Nat.dist_eq_sub_of_le_right hlt.le] at hdvd
      change ν - m ∈ (range (ν - 1).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt hlt, hdvd⟩
    · intro m hm k hk he
      have hmlt := (mem_filter.mp hm).2
      have hklt := (mem_filter.mp hk).2
      change ν - m = ν - k at he
      omega
  have h₂ : (A.filter (fun μ => ¬μ < ν)).card ≤ (l - ν) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => μ - ν) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hle⟩ := mem_filter.mp hm
      have hle' : ν ≤ m := by omega
      obtain ⟨hmS, hdvd⟩ := mem_filter.mp hmA
      obtain ⟨hne, hmI⟩ := mem_erase.mp hmS
      have hm₂ := (mem_Icc.mp hmI).2
      rw [Nat.dist_eq_sub_of_le hle'] at hdvd
      change m - ν ∈ (range (l - ν).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle' hne.symm),
        hdvd⟩
    · intro m hm k hk he
      have hm' := (mem_filter.mp hm).2
      have hk' := (mem_filter.mp hk).2
      change m - ν = k - ν at he
      omega
  refine (add_le_add h₁ h₂).trans ?_
  apply (Nat.le_div_iff_mul_le ho).2
  rw [add_mul]
  have h₃ := Nat.div_mul_le_self (ν - 1) o
  have h₄ := Nat.div_mul_le_self (l - ν) o
  omega

private lemma order_row_bound (l ν d : ℕ) (hν : ν ∈ Icc 1 l) :
    (∑ μ ∈ (Icc 1 l).erase ν, if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0)
      ≤ (l : ℝ) * orderTerm d := by
  by_cases hd : eligible d
  · simp only [dvd_dist_two_pow hd.1, ← sum_filter, sum_const, nsmul_eq_mul]
    have hpos := ord_pos hd.1
    have hcard := order_row_card l ν (ord d) hν hpos
    have hcast : ((((Icc 1 l).erase ν).filter (fun μ => ord d ∣ Nat.dist ν μ)).card : ℝ) ≤
        (l : ℝ) / (ord d : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hpos)).2
      exact_mod_cast ((Nat.le_div_iff_mul_le hpos).mp hcard).trans (Nat.sub_le l 1)
    calc
      _ ≤ ((l : ℝ) / ord d) * hWeight d := mul_le_mul_of_nonneg_right hcast (hWeight_nonneg d)
      _ = _ := by unfold orderTerm; ring
  · simp [orderTerm, hWeight, hd]

end LinnikPairs

open LinnikPairs

theorem lk_order_average_of (hsum : lk_order_sum) : lk_order_average := by
  intro l _
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  change (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2^ν) (2^μ))) ≤ _
  calc
    _ = ∑ ν ∈ S, ∑ μ ∈ S.erase ν, ∑ d ∈ B,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      let h := Nat.dist (2^ν) (2^μ)
      have hp : 0 < h := dist_two_pow_pos hne.symm
      have hb : h ≤ 2^l := dist_two_pow_le (mem_Icc.mp hν).2
        (mem_Icc.mp (mem_of_mem_erase hμ)).2
      have hset : h.divisors = B.filter (fun d => d ∣ h) := by
        ext d
        simp only [B, Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans hb⟩, hd⟩
        · rintro ⟨_, hd⟩
          exact ⟨hd, hp.ne'⟩
      rw [localMass, hset, sum_filter]
    _ = ∑ ν ∈ S, ∑ d ∈ B, ∑ μ ∈ S.erase ν,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S.erase ν,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 := sum_comm
    _ ≤ ∑ d ∈ B, ∑ _ν ∈ S, (l : ℝ) * orderTerm d :=
      sum_le_sum fun d _ => sum_le_sum fun ν hν => order_row_bound l ν d hν
    _ = (l : ℝ)^2 * ∑ d ∈ B, orderTerm d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp [S, Nat.card_Icc, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.1.sum_le_tsum B (fun d _ => orderTerm_nonneg d))
      (sq_nonneg _)

end
end Goldbach
