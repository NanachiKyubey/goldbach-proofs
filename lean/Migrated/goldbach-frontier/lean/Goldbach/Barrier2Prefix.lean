import Goldbach.Barrier2Weight
import Goldbach.BarrierDecompose

/-! # The real-test decomposition and deterministic prefix control -/

namespace Goldbach.Barrier2

open Finset BarrierWeightAux

noncomputable section

def truncate (y : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ := if n ≤ y then c n else 0

lemma abs_truncate {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (y n : ℕ) :
    |truncate y c n| ≤ 1 := by
  unfold truncate
  split_ifs
  · exact hc n
  · norm_num

def edgeTest {N : ℕ} (e : Edge N) (y : ℕ) (c : ℕ → ℝ) : ℝ :=
  primeLog (left e) * (truncate y c (left e) - truncate y c (right e))

def gapTest {N : ℕ} (e : Edge N) (y : ℕ) (c : ℕ → ℝ) : ℝ :=
  (primeLog (right e) - primeLog (left e)) * truncate y c (right e)

def lossTest (N y : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 y, boundaryLoss N n * c n) + (∑ n ∈ Icc 1 y, partnerLoss N n * c n) +
    ∑ e : Edge N, gapTest e y c

private lemma sum_atom_mul {r : ℕ} (hr : 1 ≤ r) (y : ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ Icc 1 y, atom r n * c n = truncate y c r := by
  simp only [atom, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_Icc, hr, true_and, truncate]

lemma sum_transfer {N : ℕ} (e : Edge N) (y : ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ Icc 1 y, transfer e n * c n = edgeTest e y c := by
  simp_rw [transfer, mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib,
    sum_atom_mul (endpoints e).1.pos, sum_atom_mul (endpoints e).2.1.pos, edgeTest]

lemma sum_gapLoss {N : ℕ} (e : Edge N) (y : ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ Icc 1 y, gapLoss e n * c n = gapTest e y c := by
  simp_rw [gapLoss, mul_assoc, ← mul_sum, sum_atom_mul (endpoints e).2.1.pos, gapTest]

lemma sum_deviation (N y : ℕ) (c : ℕ → ℝ) (σ : Fin N → Fin 6) :
    ∑ n ∈ Icc 1 y, (weight N σ n - primeLog n) * c n =
      (∑ e : Edge N, sign (σ (choiceIndex e.1)) * edgeTest e y c) - lossTest N y c := by
  let A : Edge N → ℕ → ℝ := fun e n =>
    (sign (σ (choiceIndex e.1)) * transfer e n - gapLoss e n) * c n
  have hpoint (n : ℕ) : (weight N σ n - primeLog n) * c n =
      -(boundaryLoss N n * c n) - partnerLoss N n * c n + ∑ e, A e n := by
    unfold weight A
    rw [← sum_mul]
    ring
  have hsum (e : Edge N) : ∑ n ∈ Icc 1 y, A e n =
      sign (σ (choiceIndex e.1)) * edgeTest e y c - gapTest e y c := by
    simp_rw [A, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, sum_transfer, sum_gapLoss]
  simp only [hpoint, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [sum_comm]
  simp only [hsum, sum_sub_distrib]
  unfold lossTest
  ring

private lemma boundary_test_abs {N y : ℕ} (hy : y ≤ N) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |∑ n ∈ Icc 1 y, boundaryLoss N n * c n| ≤ Real.log N := by
  have h : -(BarrierDec.detD N y c) = ∑ n ∈ Icc 1 y, boundaryLoss N n * c n := by
    rw [BarrierDec.detD, ← sum_neg_distrib, BarrierDec.detSet, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · have he : (¬ BarrierDec.IsRand N n) ↔ N ≤ n ∨ 2 * n = N := by
        simp only [BarrierDec.IsRand, hp, true_and]
        omega
      by_cases hd : ¬ BarrierDec.IsRand N n
      · simp [boundaryLoss, hd, he.mp hd]
      · simp [boundaryLoss, hd, (not_congr he).mp hd]
    · simp [boundaryLoss, primeLog, hp]
  rw [← h, abs_neg]
  exact BarrierDec.detD_abs hy hc

private lemma partner_test_abs {N y : ℕ} (hy : y ≤ N) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |∑ n ∈ Icc 1 y, partnerLoss N n * c n| ≤ 4 * Real.log N := by
  have hnonneg (n : ℕ) : 0 ≤ partnerLoss N n := by
    unfold partnerLoss
    split_ifs
    · exact primeLog_nonneg n
    · rfl
  apply (abs_sum_le_sum_abs _ _).trans
  calc ∑ n ∈ Icc 1 y, |partnerLoss N n * c n| ≤ ∑ n ∈ Icc 1 y, partnerLoss N n := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (hnonneg n)]
        exact (mul_le_mul_of_nonneg_left (hc n) (hnonneg n)).trans_eq (mul_one _)
    _ = ∑ n ∈ (Icc 1 y).filter (· ∈ deletedPartners N), primeLog n := by
        rw [sum_filter]
        rfl
    _ ≤ ((deletedPartners N).card : ℝ) * Real.log N := by
        calc ∑ n ∈ (Icc 1 y).filter (· ∈ deletedPartners N), primeLog n
            ≤ ∑ n ∈ (Icc 1 y).filter (· ∈ deletedPartners N), Real.log N :=
              sum_le_sum fun n hn => primeLog_le_log ((mem_Icc.mp (mem_filter.mp hn).1).2.trans hy)
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (card_le_card (fun _ hn => (mem_filter.mp hn).2) : _ ≤ _))
                (Real.log_natCast_nonneg N)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast deletedPartners_card N)
      (Real.log_natCast_nonneg N)

/-- The sum of the clipped log gaps telescopes over a disjoint union of intervals. -/
private lemma sum_log_gaps (N : ℕ) :
    ∑ e : Edge N, (primeLog (right e) - primeLog (left e)) ≤ Real.log N := by
  by_cases hN : 1 ≤ N
  · let increment : ℕ → ℝ := fun n => Real.log ((n + 1 : ℕ) : ℝ) - Real.log n
    let intervals : Edge N → Finset ℕ := fun e => Ico (left e) (right e)
    have hpair : ((univ : Finset (Edge N)) : Set (Edge N)).PairwiseDisjoint intervals := by
      intro e _ f _ h
      exact (intervals_disjoint h).mono (fun _ hn => mem_Icc.mpr
        ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩) (fun _ hn => mem_Icc.mpr
        ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩)
    have hsub : (univ.biUnion intervals) ⊆ Ico 1 N := by
      intro n hn
      obtain ⟨e, _, he⟩ := mem_biUnion.mp hn
      obtain ⟨hl, hr⟩ := mem_Ico.mp he
      exact mem_Ico.mpr ⟨(endpoints e).1.one_lt.le.trans hl, hr.trans (endpoints e).2.2.2⟩
    calc ∑ e : Edge N, (primeLog (right e) - primeLog (left e)) =
          ∑ e : Edge N, ∑ n ∈ intervals e, increment n := by
            refine sum_congr rfl fun e _ => ?_
            rw [primeLog_of_prime (endpoints e).1, primeLog_of_prime (endpoints e).2.1]
            exact (sum_Ico_sub (f := fun n : ℕ => Real.log n) (left_lt_right e).le).symm
      _ = ∑ n ∈ univ.biUnion intervals, increment n := (sum_biUnion hpair).symm
      _ ≤ ∑ n ∈ Ico 1 N, increment n := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro n hn _
            have hn1 := (mem_Ico.mp hn).1
            exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast n.le_succ))
      _ = _ := by
            rw [sum_Ico_sub (f := fun n : ℕ => Real.log n) hN]
            simp
  · have hz : ∑ e : Edge N, (primeLog (right e) - primeLog (left e)) = 0 := by
      refine sum_eq_zero fun e _ => ?_
      have := (endpoints e).2.2.2
      omega
    rw [hz]
    exact Real.log_natCast_nonneg N

private lemma gaps_test_abs (N y : ℕ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |∑ e : Edge N, gapTest e y c| ≤ Real.log N := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ?_).trans (sum_log_gaps N))
  have h := primeLog_mono (endpoints e).1 (endpoints e).2.1 (left_lt_right e).le
  rw [gapTest, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  exact (mul_le_mul_of_nonneg_left (abs_truncate hc y (right e)) (sub_nonneg.mpr h)).trans_eq (mul_one _)

lemma lossTest_abs {N y : ℕ} (hy : y ≤ N) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |lossTest N y c| ≤ 6 * Real.log N := by
  unfold lossTest
  have hb := boundary_test_abs hy hc
  have hp := partner_test_abs hy hc
  have hg := gaps_test_abs N y hc
  have hbp := abs_add_le (∑ n ∈ Icc 1 y, boundaryLoss N n * c n)
    (∑ n ∈ Icc 1 y, partnerLoss N n * c n)
  exact (abs_add_le _ _).trans (by linarith)

private lemma edgeTest_one {N : ℕ} (e : Edge N) (y : ℕ) :
    edgeTest e y (fun _ => 1) = if left e ≤ y ∧ y < right e then primeLog (left e) else 0 := by
  have h := left_lt_right e
  by_cases hr : right e ≤ y
  · have hl := h.le.trans hr
    simp [edgeTest, truncate, hl, hr, show ¬ y < right e by omega]
  · by_cases hl : left e ≤ y <;> simp [edgeTest, truncate, hl, hr, Nat.lt_of_not_ge hr]

private lemma transfer_prefix_abs (N y : ℕ) (σ : Fin N → Fin 6) :
    |∑ e : Edge N, sign (σ (choiceIndex e.1)) * edgeTest e y (fun _ => 1)| ≤ Real.log N := by
  let active : Finset (Edge N) := univ.filter fun e => left e ≤ y ∧ y < right e
  have hcard : active.card ≤ 1 := by
    rw [card_le_one]
    intro e he f hf
    by_contra hne
    have he' := (mem_filter.mp he).2
    have hf' := (mem_filter.mp hf).2
    rcases edge_sep hne with h | h <;> omega
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e : Edge N, |sign (σ (choiceIndex e.1)) * edgeTest e y (fun _ => 1)| ≤
        ∑ e : Edge N, if left e ≤ y ∧ y < right e then Real.log N else 0 := by
          refine sum_le_sum fun e _ => ?_
          rw [edgeTest_one, abs_mul, abs_sign, one_mul]
          split_ifs
          · rw [abs_of_nonneg (primeLog_nonneg _)]
            exact primeLog_le_log ((left_lt_right e).trans (endpoints e).2.2.2).le
          · simp
    _ = ∑ _e ∈ active, Real.log N := (sum_filter _ _).symm
    _ ≤ Real.log N := by
          rw [sum_const, nsmul_eq_mul]
          have hc : (active.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          exact (mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg N)).trans_eq (one_mul _)

theorem weight_prefix {N y : ℕ} (hy : y ≤ N) (σ : Fin N → Fin 6) :
    |∑ n ∈ Icc 1 y, (weight N σ n - primeLog n)| ≤ 7 * Real.log N := by
  have h := sum_deviation N y (fun _ => 1) σ
  simp only [mul_one] at h
  rw [h]
  have ht := transfer_prefix_abs N y σ
  have hl := lossTest_abs hy (c := fun _ => 1) (by intro; norm_num)
  exact (abs_sub _ _).trans (by linarith)

end
end Goldbach.Barrier2
