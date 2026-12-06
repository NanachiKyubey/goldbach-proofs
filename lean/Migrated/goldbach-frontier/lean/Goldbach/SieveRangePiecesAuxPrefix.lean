import Goldbach.SieveRangePiecesAuxBasic

/-! The stopped-divisor identity, by cancellation at the least small prime. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

private theorem smooth_one (X : ℕ) (p : SRParams) : srSmooth X p 1 := by
  simp [srSmooth]

private theorem smooth_of_dvd {X : ℕ} {p : SRParams} {k d : ℕ}
    (hk : srSmooth X p k) (hd : d ∣ k) : srSmooth X p d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hk.1
  refine ⟨hd0, hk.2.1.squarefree_of_dvd hd, fun q hq => hk.2.2 q ?_⟩
  obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hp, hqd.trans hd, hk.1.ne'⟩

private theorem mu_prime_mul {q d : ℕ} (hq : q.Prime) (hqd : ¬ q ∣ d) :
    srMu (q * d) = -srMu d := by
  simp [srMu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hq.coprime_iff_not_dvd.mpr hqd), ArithmeticFunction.moebius_apply_prime hq]

private theorem smooth_prime_mul {X : ℕ} {p : SRParams} {q d : ℕ}
    (hq : q.Prime) (hqZ : q < srZ X p) (hk : srSmooth X p d) (hqd : ¬ q ∣ d) :
    srSmooth X p (q * d) := by
  refine ⟨Nat.mul_pos hq.pos hk.1, (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hqd)).mpr
    ⟨hq.squarefree, hk.2.1⟩, ?_⟩
  rw [Nat.primeFactors_mul hq.ne_zero hk.1.ne', hq.primeFactors]
  intro l hl
  rcases mem_union.mp hl with hl | hl
  · simpa only [mem_singleton.mp hl] using hqZ
  · exact hk.2.2 l hl

private theorem least_of_dvd {X n d : ℕ} (hd1 : d ≠ 1) (hdn : d ∣ n) :
    n.minFac ≤ srLeast X d := by
  rw [srLeast, if_neg hd1]
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime hd1).two_le ((Nat.minFac_dvd d).trans hdn)

private theorem prefix_rough {X : ℕ} {p : SRParams} {n : ℕ} (hn : 0 < n)
    (hD : 1 < srD X p) (hrough : ∀ q ∈ n.primeFactors, srZ X p ≤ q) :
    srSmallSum X p n + srStoppedSum X p n = 1 := by
  have only_one (d : ℕ) (hd : d ∈ n.divisors) (hs : srSmooth X p d) : d = 1 := by
    by_contra h
    have hp := Nat.minFac_prime h
    have hdiv := Nat.minFac_dvd d
    exact (not_lt_of_ge (hrough _ (Nat.mem_primeFactors.mpr
      ⟨hp, hdiv.trans (Nat.dvd_of_mem_divisors hd), hn.ne'⟩)))
      (hs.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hs.1.ne'⟩))
  have hsmall : srSmallSum X p n = 1 := by
    unfold srSmallSum
    rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩)]
    · simp [srSmall, smooth_one, srMu, hD]
    · intro d hd hne
      exact if_neg fun h => hne (only_one d hd h.1)
  have hstop : srStoppedSum X p n = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdn, hsd, hsdD, _⟩ := mem_filter.mp hd
    have h := only_one d hdn hsd
    exact False.elim ((not_le_of_gt hD) (by simpa [h] using hsdD))
  simp [hsmall, hstop]

/-- A stopped term survives precisely when its least prime is the least prime of the input. -/
private theorem stopped_phi {X n d : ℕ} (hn : 0 < n) (hdn : d ∣ n) (hd1 : d ≠ 1) :
    srPhi (srLeast X d) (n / d) = if n.minFac ∣ d then 1 else 0 := by
  have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn)
    (Nat.pos_of_dvd_of_pos hdn hn)).ne'
  have hn1 : n ≠ 1 := by
    intro he
    have hdle := Nat.le_of_dvd hn hdn
    have hd0 := Nat.pos_of_dvd_of_pos hdn hn
    omega
  have hlo := least_of_dvd (X := X) hd1 hdn
  by_cases h : n.minFac ∣ d
  · have heq : srLeast X d = n.minFac := by
      rw [srLeast, if_neg hd1]
      exact le_antisymm (Nat.minFac_le_of_dvd (Nat.minFac_prime hn1).two_le h)
        (by simpa [srLeast, hd1] using hlo)
    rw [if_pos h, heq, srPhi, if_pos]
    refine ⟨Nat.pos_of_ne_zero hnd0, fun q hq => ?_⟩
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.minFac_le_of_dvd hqp.two_le (hqd.trans (Nat.div_dvd_of_dvd hdn))
  · have hp := Nat.minFac_prime hn1
    have hlt : n.minFac < srLeast X d := by
      apply lt_of_le_of_ne hlo
      intro he
      apply h
      rw [srLeast, if_neg hd1] at he
      exact he.symm ▸ Nat.minFac_dvd d
    have hqp : n.minFac ∣ n / d := (hp.dvd_mul.mp
      (by rw [Nat.mul_div_cancel' hdn]; exact Nat.minFac_dvd n :
        n.minFac ∣ d * (n / d))).resolve_left h
    rw [if_neg h, srPhi]
    exact if_neg fun hr => (not_le_of_gt hlt)
      (hr.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hqp, hnd0⟩))

private theorem prefix_nonrough {X : ℕ} {p : SRParams} {n : ℕ} (hn : 0 < n)
    (hD : 1 < srD X p) {q : ℕ} (hq : q = n.minFac) (hp : q.Prime) (hqZ : q < srZ X p) :
    srSmallSum X p n + srStoppedSum X p n = 0 := by
  let A := n.divisors.filter fun d => srSmooth X p d ∧ (d : ℝ) < srD X p ∧ ¬ q ∣ d
  let C := n.divisors.filter fun d => srSmooth X p d ∧ q ∣ d ∧ ((d / q : ℕ) : ℝ) < srD X p
  have hqn : q ∣ n := hq ▸ Nat.minFac_dvd n
  have hpair : (∑ d ∈ A, -srMu d) = ∑ d ∈ C, srMu d := by
    apply sum_nbij' (fun d => q * d) (fun d => d / q)
    · intro d hd
      obtain ⟨hdn, hs, hsmall, hqnd⟩ := mem_filter.mp hd
      have hdvd := (hp.coprime_iff_not_dvd.mpr hqnd).mul_dvd_of_dvd_of_dvd
        hqn (Nat.dvd_of_mem_divisors hdn)
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩,
        smooth_prime_mul hp hqZ hs hqnd, dvd_mul_right _ _, ?_⟩
      simpa [Nat.mul_div_cancel_left _ hp.pos] using hsmall
    · intro d hd
      obtain ⟨hdn, hs, hqd, hsmall⟩ := mem_filter.mp hd
      have he := Nat.mul_div_cancel' hqd
      have hdiv := Nat.div_dvd_of_dvd hqd
      have hc := Nat.coprime_of_squarefree_mul (he.symm ▸ hs.2.1)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv.trans (Nat.dvd_of_mem_divisors hdn), hn.ne'⟩,
        smooth_of_dvd hs hdiv, hsmall, hp.coprime_iff_not_dvd.mp hc⟩
    · intro d _
      exact Nat.mul_div_cancel_left _ hp.pos
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.mp hd).2.2.1
    · intro d hd
      exact (mu_prime_mul hp (mem_filter.mp hd).2.2.2).symm
  calc
    _ = (∑ d ∈ A, srMu d) + ∑ d ∈ C, srMu d := by
      simp only [A, C, srSmallSum, srStoppedSum, srSmall, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      by_cases hs : srSmooth X p d
      · have hnotstop : (d : ℝ) < srD X p → ¬ srStop X p d :=
          fun h ht => (not_le_of_gt h) ht.2.1
        by_cases hsmall : (d : ℝ) < srD X p
        · have hquot : ((d / q : ℕ) : ℝ) < srD X p :=
            (Nat.cast_le.mpr (Nat.div_le_self d q)).trans_lt hsmall
          by_cases hqd : q ∣ d <;>
            simp only [hs, hsmall, hnotstop hsmall, hqd, hquot, and_true, and_false,
              not_true_eq_false, not_false_eq_true, if_true, if_false, zero_add, add_zero]
        · have hd1 : d ≠ 1 := by
            intro he
            exact hsmall (by simpa [he] using hD)
          have hphi := stopped_phi (X := X) hn hdn hd1
          rw [← hq] at hphi
          by_cases hqd : q ∣ d
          · have he : srLeast X d = q := by
              have hlo := least_of_dvd (X := X) hd1 hdn
              rw [← hq] at hlo
              exact le_antisymm (by simpa [srLeast, hd1] using Nat.minFac_le_of_dvd hp.two_le hqd) hlo
            rw [if_pos hqd] at hphi
            rw [hphi]
            simp [srStop, hs, hsmall, le_of_not_gt hsmall, he, hqd]
          · simp [hs, hsmall, hqd, hphi]
      · have hnotstop : ¬ srStop X p d := fun hd => hs hd.1
        simp [hs, hnotstop]
    _ = 0 := by rw [← hpair, sum_neg_distrib, add_neg_cancel]

end SieveRangePieces

open SieveRangePieces

theorem sr_prefix_identity_of : sr_prefix_identity := by
  intro X p hX n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hD := D_gt_one hX p
  by_cases hrough : ∀ q ∈ n.primeFactors, srZ X p ≤ q
  · rw [srPhi, if_pos ⟨hn0, hrough⟩, prefix_rough hn0 hD hrough]
  · have hn1 : n ≠ 1 := by
      intro he
      exact hrough (by simp [he])
    have hmin : n.minFac < srZ X p := by
      by_contra! h
      apply hrough
      intro q hq
      obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact h.trans (Nat.minFac_le_of_dvd hp.two_le hqd)
    rw [srPhi, if_neg (fun h => hrough h.2),
      prefix_nonrough hn0 hD rfl (Nat.minFac_prime hn1) hmin]

end
end Goldbach
