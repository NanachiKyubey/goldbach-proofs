import GBLinnikUpper

open Finset
namespace GBLinnikFrozenUpper
open GBLinnikBad GBLinnikSlabs GBLinnikNormalize GBLinnikUpper

noncomputable def U (N d : ℕ) : ℝ :=
  let L := slab N
  let Le : ℝ := (L-2 : ℕ)
  ∑ r ∈ Icc 1 d,
    |(d.choose r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d| *
      (badCount (12-r) 24 : ℝ) * (N : ℝ) * Real.log N ^ 2 / Le^(12-r)

theorem U_upper {N d : ℕ} (hN : baseN < N) (hd : 7 ≤ d) (hD : d ≤ 10) :
    U N d ≤ (N : ℝ)/10000 := by
  unfold U
  dsimp only
  have hI : Icc (1 : ℕ) d = Ico 1 (d+1) := by
    ext r; simp only [mem_Icc,mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  calc
    _ ≤ ∑ i ∈ range d, (N : ℝ) *
        (coeff d (i+1) * (badCount (12-(i+1)) 24 : ℝ) / (69 : ℝ)^((12-(i+1))-2)) := by
      apply sum_le_sum
      intro i hi
      rw [Nat.add_comm 1 i]
      let r := i+1
      let j := 12-r
      have hr := mem_range.mp hi
      have hj : 2 ≤ j := by dsimp [j,r]; omega
      have ha (r : ℕ) :
          |(d.choose r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d| = coeff d r := by
        rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
        unfold coeff
        norm_num
      rw [ha]
      change coeff d r * (badCount j 24 : ℝ) * (N : ℝ) * Real.log N ^ 2 / _ ≤
        (N : ℝ) * (coeff d r * (badCount j 24 : ℝ) / (69 : ℝ)^(j-2))
      calc
        _ = ((N : ℝ) * coeff d r * badCount j 24) *
             (Real.log N ^ 2 / (((slab N-2 : ℕ) : ℝ)^j)) := by ring
        _ ≤ ((N : ℝ) * coeff d r * badCount j 24) * (1/(69 : ℝ)^(j-2)) :=
          mul_le_mul_of_nonneg_left (ratio_power hN rfl hj) (by unfold coeff; positivity)
        _ = _ := by ring
    _ = (N : ℝ) * remainderMajorant d := by rw [remainderMajorant, mul_sum]
    _ ≤ (N : ℝ)/10000 := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left (majorant_upper d hd hD)
        (Nat.cast_nonneg (α:=ℝ) N)

end GBLinnikFrozenUpper
#print axioms GBLinnikFrozenUpper.U_upper
