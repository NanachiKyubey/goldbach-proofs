import Goldbach.SieveRange2PiecesAuxBasic
import Batteries.Tactic.OpenPrivate

/-! The stopped-divisor identity by cancellation at the least small prime. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (D_gt_one)

namespace SieveRange2Pieces

def smallSum (X : ℕ) (p : SRParams2) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, sr2Small X p d

def stoppedSum (X : ℕ) (p : SRParams2) (n : ℕ) : ℝ :=
  ∑ s ∈ n.divisors.filter (sr2Stop X p), srMu s * srPhi (srLeast X s) (n / s)

open private mu_prime_mul least_of_dvd stopped_phi from Goldbach.SieveRangePiecesAuxPrefix

private theorem smooth_one (X : ℕ) (t : ℝ) : sr2Smooth X t 1 := by
  simp [sr2Smooth]

private theorem smooth_of_dvd {X : ℕ} {t : ℝ} {k d : ℕ}
    (hk : sr2Smooth X t k) (hd : d ∣ k) : sr2Smooth X t d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hk.1
  refine ⟨hd0, hk.2.1.squarefree_of_dvd hd, fun q hq => hk.2.2 q ?_⟩
  obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hp, hqd.trans hd, hk.1.ne'⟩

private theorem smooth_prime_mul {X : ℕ} {t : ℝ} {q d : ℕ}
    (hq : q.Prime) (hqZ : q < sr2Z X t) (hk : sr2Smooth X t d) (hqd : ¬ q ∣ d) :
    sr2Smooth X t (q * d) := by
  refine ⟨Nat.mul_pos hq.pos hk.1, (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hqd)).mpr
    ⟨hq.squarefree, hk.2.1⟩, ?_⟩
  rw [Nat.primeFactors_mul hq.ne_zero hk.1.ne', hq.primeFactors]
  intro l hl
  rcases mem_union.mp hl with hl | hl
  · simpa only [mem_singleton.mp hl] using hqZ
  · exact hk.2.2 l hl

private theorem prefix_rough {X : ℕ} {p : SRParams2} {n : ℕ} (hn : 0 < n)
    (hD : 1 < srD X p.primeSide) (hrough : ∀ q ∈ n.primeFactors, sr2Z X p.t ≤ q) :
    smallSum X p n + stoppedSum X p n = 1 := by
  have only_one (d : ℕ) (hd : d ∈ n.divisors) (hs : sr2Smooth X p.t d) : d = 1 := by
    by_contra h
    have hp := Nat.minFac_prime h
    have hdiv := Nat.minFac_dvd d
    exact (not_lt_of_ge (hrough _ (Nat.mem_primeFactors.mpr
      ⟨hp, hdiv.trans (Nat.dvd_of_mem_divisors hd), hn.ne'⟩)))
      (hs.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hs.1.ne'⟩))
  have hsmall : smallSum X p n = 1 := by
    unfold smallSum
    rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩)]
    · simp [sr2Small, smooth_one, srMu, hD]
    · intro d hd hne
      exact if_neg fun h => hne (only_one d hd h.1)
  have hstop : stoppedSum X p n = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdn, hsd, hsdD, _⟩ := mem_filter.mp hd
    have h := only_one d hdn hsd
    exact False.elim ((not_le_of_gt hD) (by simpa [h] using hsdD))
  simp [hsmall, hstop]

private theorem prefix_nonrough {X : ℕ} {p : SRParams2} {n : ℕ} (hn : 0 < n)
    (hD : 1 < srD X p.primeSide) {q : ℕ} (hq : q = n.minFac) (hp : q.Prime)
    (hqZ : q < sr2Z X p.t) :
    smallSum X p n + stoppedSum X p n = 0 := by
  let A := n.divisors.filter fun d => sr2Smooth X p.t d ∧ (d : ℝ) < srD X p.primeSide ∧ ¬ q ∣ d
  let C := n.divisors.filter fun d => sr2Smooth X p.t d ∧ q ∣ d ∧ ((d / q : ℕ) : ℝ) < srD X p.primeSide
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
      simp only [A, C, smallSum, stoppedSum, sr2Small, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      by_cases hs : sr2Smooth X p.t d
      · have hnotstop : (d : ℝ) < srD X p.primeSide → ¬ sr2Stop X p d :=
          fun h ht => (not_le_of_gt h) ht.2.1
        by_cases hsmall : (d : ℝ) < srD X p.primeSide
        · have hquot : ((d / q : ℕ) : ℝ) < srD X p.primeSide :=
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
            simp [sr2Stop, hs, hsmall, le_of_not_gt hsmall, he, hqd]
          · simp [hs, hsmall, hqd, hphi]
      · have hnotstop : ¬ sr2Stop X p d := fun hd => hs hd.1
        simp [hs, hnotstop]
    _ = 0 := by rw [← hpair, sum_neg_distrib, add_neg_cancel]

end SieveRange2Pieces

open SieveRange2Pieces

theorem sr2_prefix_identity_of : sr2_prefix_identity := by
  intro X p hX n hn
  change srPhi (sr2Z X p.t) n = smallSum X p n + stoppedSum X p n
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hD := D_gt_one hX p.primeSide
  by_cases hrough : ∀ q ∈ n.primeFactors, sr2Z X p.t ≤ q
  · rw [srPhi, if_pos ⟨hn0, hrough⟩, prefix_rough (p := p) hn0 hD hrough]
  · have hn1 : n ≠ 1 := by
      intro he
      exact hrough (by simp [he])
    have hmin : n.minFac < sr2Z X p.t := by
      by_contra! h
      apply hrough
      intro q hq
      obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact h.trans (Nat.minFac_le_of_dvd hp.two_le hqd)
    rw [srPhi, if_neg (fun h => hrough h.2),
      prefix_nonrough (p := p) hn0 hD rfl (Nat.minFac_prime hn1) hmin]

end
end Goldbach
