import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Basic

theorem div_square_add_le {N a : ℕ} (ha : 2 ≤ a) :
    N / a + N / (a ^ 2) ≤ N / (a - 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < a - 1)).2
  rw [Nat.pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul]
  let q := N / a
  change q * (a - 1) + (q / a) * (a - 1) ≤ N
  calc
    q * (a - 1) + (q / a) * (a - 1) ≤ q * (a - 1) + q := by
      exact Nat.add_le_add_left
        (Nat.le_trans (Nat.mul_le_mul_left (q / a) (Nat.sub_le a 1))
          (Nat.div_mul_le_self q a)) _
    _ = q * a := by rw [← Nat.mul_succ, show (a - 1).succ = a by omega]
    _ ≤ N := Nat.div_mul_le_self N a

/-- Keeping the last quotient on the left lets successive floor bounds telescope. -/
private theorem sum_square_quotients_add_le (N z b : ℕ) (hz : 2 ≤ z) (hb : z ≤ b) :
    (∑ a ∈ Finset.Icc z b, N / a ^ 2) + N / b ≤ N / (z - 1) := by
  induction b, hb using Nat.le_induction with
  | base => simpa [Nat.add_comm] using (div_square_add_le (N := N) hz)
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega : z ≤ b + 1)]
    have hstep := div_square_add_le (N := N) (a := b + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    omega

theorem Conjectures.Cuts.Taska3a7404c551a03644aedf00b :
    (∀ (x1 x2 : ℕ), (2 : ℕ) ≤ x2 → ((Finset.Icc x2 x1).biUnion fun (x4 : ℕ) => {x5 ∈ Finset.Icc (1 : ℕ) x1 | x4 ^ (2 : ℕ) ∣ x5}).card ≤ x1 / (x2 - (1 : ℕ))) := by
  intro N z hz
  let multiples := fun a : ℕ => (Finset.Icc 1 N).filter fun m => a ^ 2 ∣ m
  calc
    ((Finset.Icc z N).biUnion multiples).card ≤ ∑ a ∈ Finset.Icc z N, (multiples a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ Finset.Icc z N, N / a ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [multiples, ← Finset.Icc_add_one_left_eq_Ioc 0 N, Nat.zero_add] using
        Nat.Ioc_filter_dvd_card_eq_div N (a ^ 2)
    _ ≤ N / (z - 1) := by
      by_cases h : z ≤ N
      · exact (Nat.le_add_right _ _).trans (sum_square_quotients_add_le N z N hz h)
      · simp [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge h)]
