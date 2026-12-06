import Goldbach.DoubleSieve5Defs
import Goldbach.SieveRangePiecesAuxPrefix
import Batteries.Tactic.OpenPrivate

/-! The stopping identity with an arbitrary real threshold and a strict prime cutoff. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DS5Pieces

/-- The squarefree divisors made up of primes strictly below the roughness cutoff. -/
def smallPrimes (z d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q < z

/-- In decreasing prime order, deleting the last prime puts the prefix below the threshold. -/
def firstCrossing (z : ℕ) (D : ℝ) (s : ℕ) : Prop :=
  smallPrimes z s ∧ D ≤ (s : ℝ) ∧ ((s / s.minFac : ℕ) : ℝ) < D

def unstopped (z : ℕ) (D : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => smallPrimes z d ∧ (d : ℝ) < D), srMu d

def stopped (z : ℕ) (D : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s * srPhi s.minFac (n / s)

open private mu_prime_mul stopped_phi from Goldbach.SieveRangePiecesAuxPrefix

private theorem smallPrimes_of_dvd {z k d : ℕ}
    (hk : smallPrimes z k) (hd : d ∣ k) : smallPrimes z d :=
  ⟨Nat.pos_of_dvd_of_pos hd hk.1, hk.2.1.squarefree_of_dvd hd,
    fun q hq => hk.2.2 q (Nat.primeFactors_mono hd hk.1.ne' hq)⟩

private theorem smallPrimes_prime_mul {z q d : ℕ}
    (hq : q.Prime) (hqz : q < z) (hd : smallPrimes z d) (hqd : ¬ q ∣ d) :
    smallPrimes z (q * d) := by
  refine ⟨Nat.mul_pos hq.pos hd.1,
    (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hqd)).mpr ⟨hq.squarefree, hd.2.1⟩, ?_⟩
  rw [Nat.primeFactors_mul hq.ne_zero hd.1.ne', hq.primeFactors]
  intro l hl
  rcases mem_union.mp hl with hl | hl
  · simpa only [mem_singleton.mp hl] using hqz
  · exact hd.2.2 l hl

theorem firstCrossing_ne_one {z s : ℕ} {D : ℝ} (hD : 1 < D)
    (hs : firstCrossing z D s) : s ≠ 1 := by
  rintro rfl
  exact hD.not_ge (by simpa using hs.2.1)

/-- Every stopped divisor belongs to the interval `[D,D z)`. -/
theorem firstCrossing_bounds {z s : ℕ} {D : ℝ} (hD : 1 < D)
    (hs : firstCrossing z D s) : D ≤ (s : ℝ) ∧ (s : ℝ) < D * z := by
  have hp := Nat.minFac_prime (firstCrossing_ne_one hD hs)
  have hz : (s.minFac : ℝ) < z :=
    Nat.cast_lt.mpr (hs.1.2.2 _ (Nat.mem_primeFactors.mpr
      ⟨hp, Nat.minFac_dvd s, hs.1.1.ne'⟩))
  have hmul : (s : ℝ) = ((s / s.minFac : ℕ) : ℝ) * s.minFac := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
  refine ⟨hs.2.1, ?_⟩
  rw [hmul]
  exact (mul_lt_mul_of_pos_right hs.2.2 (Nat.cast_pos.mpr hp.pos)).trans
    (mul_lt_mul_of_pos_left hz (zero_lt_one.trans hD))

theorem abs_unstopped_le_divisors (z : ℕ) (D : ℝ) (n : ℕ) :
    |unstopped z D n| ≤ (n.divisors.card : ℝ) := by
  unfold unstopped
  calc
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => smallPrimes z d ∧ (d : ℝ) < D), |srMu d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (fun d => smallPrimes z d ∧ (d : ℝ) < D), (1 : ℝ) :=
      sum_le_sum fun d _ => SieveRangePieces.abs_mu_le_one d
    _ ≤ _ := by simpa using
      (Nat.cast_le.mpr (card_filter_le n.divisors
        (fun d => smallPrimes z d ∧ (d : ℝ) < D)) :
          ((n.divisors.filter (fun d => smallPrimes z d ∧ (d : ℝ) < D)).card : ℝ)
          ≤ (n.divisors.card : ℝ))

private theorem prefix_rough {z n : ℕ} {D : ℝ} (hn : 0 < n) (hD : 1 < D)
    (hrough : ∀ q ∈ n.primeFactors, z ≤ q) : unstopped z D n + stopped z D n = 1 := by
  have only_one (d : ℕ) (hd : d ∈ n.divisors) (hs : smallPrimes z d) : d = 1 := by
    by_contra h
    have hp := Nat.minFac_prime h
    have hdiv := Nat.minFac_dvd d
    exact (not_lt_of_ge (hrough _ (Nat.mem_primeFactors.mpr
      ⟨hp, hdiv.trans (Nat.dvd_of_mem_divisors hd), hn.ne'⟩)))
      (hs.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hs.1.ne'⟩))
  have hsmall : unstopped z D n = 1 := by
    unfold unstopped
    have hs1 : smallPrimes z 1 := ⟨by decide, by simp, by simp only [Nat.primeFactors_one,
      notMem_empty, false_implies, implies_true]⟩
    rw [sum_eq_single_of_mem 1 (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩, hs1, by simpa using hD⟩)]
    · simp [srMu]
    · intro d hd hne
      exact (hne (only_one d (mem_filter.mp hd).1 (mem_filter.mp hd).2.1)).elim
  have hstop : stopped z D n = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdn, hs⟩ := mem_filter.mp hd
    exact (firstCrossing_ne_one hD hs (only_one d hdn hs.1)).elim
  rw [hsmall, hstop, add_zero]

private theorem prefix_nonrough {z n : ℕ} {D : ℝ} (hn : 0 < n) (hD : 1 < D)
    {q : ℕ} (hq : q = n.minFac) (hp : q.Prime) (hqz : q < z) :
    unstopped z D n + stopped z D n = 0 := by
  let A := n.divisors.filter fun d => smallPrimes z d ∧ (d : ℝ) < D ∧ ¬ q ∣ d
  let C := n.divisors.filter fun d => smallPrimes z d ∧ q ∣ d ∧ ((d / q : ℕ) : ℝ) < D
  have hqn : q ∣ n := hq ▸ Nat.minFac_dvd n
  have hpair : (∑ d ∈ A, -srMu d) = ∑ d ∈ C, srMu d := by
    apply sum_nbij' (fun d => q * d) (fun d => d / q)
    · intro d hd
      obtain ⟨hdn, hs, hsmall, hqnd⟩ := mem_filter.mp hd
      have hdvd := (hp.coprime_iff_not_dvd.mpr hqnd).mul_dvd_of_dvd_of_dvd
        hqn (Nat.dvd_of_mem_divisors hdn)
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩,
        smallPrimes_prime_mul hp hqz hs hqnd, dvd_mul_right _ _, ?_⟩
      simpa [Nat.mul_div_cancel_left _ hp.pos] using hsmall
    · intro d hd
      obtain ⟨hdn, hs, hqd, hsmall⟩ := mem_filter.mp hd
      have he := Nat.mul_div_cancel' hqd
      have hdiv := Nat.div_dvd_of_dvd hqd
      have hc := Nat.coprime_of_squarefree_mul (he.symm ▸ hs.2.1)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv.trans (Nat.dvd_of_mem_divisors hdn), hn.ne'⟩,
        smallPrimes_of_dvd hs hdiv, hsmall, hp.coprime_iff_not_dvd.mp hc⟩
    · intro d _
      exact Nat.mul_div_cancel_left _ hp.pos
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.mp hd).2.2.1
    · intro d hd
      exact (mu_prime_mul hp (mem_filter.mp hd).2.2.2).symm
  calc
    _ = (∑ d ∈ A, srMu d) + ∑ d ∈ C, srMu d := by
      simp only [A, C, unstopped, stopped, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      by_cases hs : smallPrimes z d
      · have hnotstop : (d : ℝ) < D → ¬ firstCrossing z D d :=
          fun h ht => h.not_ge ht.2.1
        by_cases hsmall : (d : ℝ) < D
        · have hquot : ((d / q : ℕ) : ℝ) < D :=
            (Nat.cast_le.mpr (Nat.div_le_self d q)).trans_lt hsmall
          by_cases hqd : q ∣ d <;>
            simp only [hs, hsmall, hnotstop hsmall, hqd, hquot, and_true, and_false,
              not_true_eq_false, not_false_eq_true, if_true, if_false, zero_add, add_zero]
        · have hd1 : d ≠ 1 := fun he => hsmall (by simpa [he] using hD)
          have hphi := stopped_phi (X := 0) hn hdn hd1
          rw [srLeast, if_neg hd1, ← hq] at hphi
          by_cases hqd : q ∣ d
          · have he : d.minFac = q := by
              exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le hqd)
                (hq ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime hd1).two_le
                  ((Nat.minFac_dvd d).trans hdn))
            rw [hphi, if_pos hqd]
            simp [firstCrossing, hs, hsmall, le_of_not_gt hsmall, he, hqd]
          · simp [hs, hsmall, hqd, hphi]
      · have hnotstop : ¬ firstCrossing z D d := fun hd => hs hd.1
        simp [hs, hnotstop]
    _ = 0 := by rw [← hpair, sum_neg_distrib, add_neg_cancel]

/-- The one-coordinate identity includes the residual unit and the zero input. -/
theorem prefix_identity (z : ℕ) {D : ℝ} (hD : 1 < D) (n : ℕ) :
    srPhi z n = unstopped z D n + stopped z D n := by
  by_cases hn : n = 0
  · simp [hn, srPhi, unstopped, stopped]
  have hn0 := Nat.pos_of_ne_zero hn
  by_cases hrough : ∀ q ∈ n.primeFactors, z ≤ q
  · rw [srPhi, if_pos ⟨hn0, hrough⟩, prefix_rough hn0 hD hrough]
  · have hn1 : n ≠ 1 := by
      intro he
      exact hrough (by simp [he])
    have hmin : n.minFac < z := by
      by_contra! h
      apply hrough
      intro q hq
      obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact h.trans (Nat.minFac_le_of_dvd hp.two_le hqd)
    rw [srPhi, if_neg (fun h => hrough h.2),
      prefix_nonrough hn0 hD rfl (Nat.minFac_prime hn1) hmin]

end DS5Pieces

theorem ds5_prefix_product : DS5Plan.prefixProduct := by
  intro z u v F G hu hv
  linear_combination (F u) * hv + (srPhi z v) * hu

/-- The stopped divisor stays on its own coordinate in each summand. -/
theorem ds5_two_prefix_identity (z u v : ℕ) {D : ℝ} (hD : 1 < D) :
    srPhi z u * srPhi z v =
      DS5Pieces.unstopped z D u * DS5Pieces.unstopped z D v +
      DS5Pieces.stopped z D u * srPhi z v +
      DS5Pieces.unstopped z D u * DS5Pieces.stopped z D v :=
  ds5_prefix_product z u v _ _ (DS5Pieces.prefix_identity z hD u)
    (DS5Pieces.prefix_identity z hD v)

end
end Goldbach
