import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction

theorem Conjectures.Cuts.Task88793b58790633dff5e51106 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x2 * ArithmeticFunction.vonMangoldt (x1 - x2); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → x1 x3 ≤ ↑{x5 ∈ Finset.Icc (2 : ℕ) x3 | Nat.Prime x5 ∧ Nat.Prime (x3 - x5)}.card * Real.log ↑x3 ^ (2 : ℕ) + x2 * √↑x3 * Real.log ↑x3) := by
  intro W
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2*|C|+1,by positivity,?_⟩
  intro m hm
  let L := Real.log (m:ℝ)
  have hl : 0 ≤ L := Real.log_natCast_nonneg m
  let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
  let loss := fun k : ℕ => vonMangoldt k - w k
  have hnon (k : ℕ) : 0 ≤ loss k := by
    by_cases h : k.Prime
    · simp [loss,w,h,vonMangoldt_apply_prime h]
    · simp [loss,w,h]
  have hupper (k : ℕ) (hk : k ≤ m) : vonMangoldt k ≤ L := by
    rcases Nat.eq_zero_or_pos k with rfl|hpos
    · simpa using hl
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk))
  let good := fun j : ℕ => j.Prime ∧ (m-j).Prime
  have term (j : ℕ) (hj : j ∈ range (m+1)) :
      vonMangoldt j * vonMangoldt (m-j) ≤
        (if good j then L^2 else 0) + (loss j + loss (m-j))*L := by
    have h1 := hupper j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have h2 := hupper (m-j) (Nat.sub_le _ _)
    by_cases h : good j
    · rw [ite_eq_left h,sq]
      have bound := mul_le_mul h1 h2 (vonMangoldt_nonneg (n:=m-j)) hl
      exact bound.trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg (hnon _) (hnon _)) hl))
    · rw [ite_eq_right h,zero_add]
      by_cases hp : j.Prime
      · have hq : ¬ (m-j).Prime := fun hh => h ⟨hp,hh⟩
        have he : loss (m-j) = vonMangoldt (m-j) := by simp [loss,w,hq]
        calc
          _ ≤ L * vonMangoldt (m-j) := mul_le_mul_of_nonneg_right h1 vonMangoldt_nonneg
          _ = loss (m-j)*L := by rw [he,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hnon _)) hl
      · have he : loss j = vonMangoldt j := by simp [loss,w,hp]
        calc
          _ ≤ vonMangoldt j * L := mul_le_mul_of_nonneg_left h2 vonMangoldt_nonneg
          _ = loss j * L := by rw [he]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hnon _)) hl
  have mass : (∑ j ∈ range (m+1), loss j) = Chebyshev.psi (m:ℝ) - Chebyshev.theta (m:ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,
      ← Nat.range_succ_eq_Icc_zero,sum_filter]
    simp only [loss,w,sum_sub_distrib]
  have rev : (∑ j ∈ range (m+1),loss (m-j)) = ∑ j ∈ range (m+1),loss j := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect loss (m+1)
  have eqSet : (range (m+1)).filter good = (Icc 2 m).filter good := by
    ext j
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨hr,hg⟩
      exact ⟨⟨hg.1.two_le,by omega⟩,hg⟩
    · rintro ⟨⟨_,hr⟩,hg⟩
      exact ⟨by omega,hg⟩
  have primeMass : (∑ j ∈ range (m+1), if good j then L^2 else 0) =
      (((Icc 2 m).filter good).card:ℝ)*L^2 := by
    rw [← sum_filter,eqSet,sum_const,nsmul_eq_mul]
  have h := sum_le_sum term
  rw [sum_add_distrib,primeMass,← sum_mul,sum_add_distrib,rev,mass] at h
  have hh := (hC (m:ℝ)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have hcost : ((Chebyshev.psi (m:ℝ)-Chebyshev.theta (m:ℝ)) +
      (Chebyshev.psi (m:ℝ)-Chebyshev.theta (m:ℝ)))*L ≤ (2*|C|+1)*Real.sqrt m*L := by
    apply mul_le_mul_of_nonneg_right _ hl
    nlinarith only [hh,Real.sqrt_nonneg (m:ℝ)]
  exact h.trans (add_le_add le_rfl hcost)
