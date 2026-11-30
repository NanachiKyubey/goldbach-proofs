import GBLinnikWeights
import GBLinnikFrozenAssembly

open Finset
namespace GBLinnikSigned
open GBLinnikSlabs GBLinnikNormalize GBLinnikWeights GBLinnikPrimePower GBLinnikUpper

noncomputable def signedCoeff (d r : ℕ) : ℝ :=
  (d.choose r : ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d

theorem abs_signedCoeff (d r : ℕ) : |signedCoeff d r| = coeff d r := by
  unfold signedCoeff coeff
  rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num

theorem coeff_sum (d : ℕ) : (∑ r ∈ range (d+1), |signedCoeff d r|) = (3/2 : ℝ)^d := by
  simp_rw [abs_signedCoeff,coeff]
  rw [← sum_div]
  simp_rw [mul_comm (↑(d.choose _) : ℝ)]
  have hb := add_pow (1/5:ℝ) 1 d
  simp only [one_pow,mul_one] at hb
  rw [← hb, ← div_pow]
  norm_num

theorem coeff_sum_le {d : ℕ} (hd : d ≤ 10) : (∑ r ∈ range (d+1), |signedCoeff d r|) ≤ 58 := by
  rw [coeff_sum]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) hd).trans (by norm_num)

noncomputable def conv (N M : ℕ) (a : ℕ → ℝ) : ℝ :=
  let w : ℕ → ℝ := fun n => Real.sin (Real.pi*(n:ℝ)/N)^2
  ∑ n ∈ Ico 1 M, a n*a (M-n)*w n*w (M-n)

def shift {L j : ℕ} (v : Fin j → Fin L) : ℕ := ∑ i, 2^((v i).val+1)

noncomputable def moment (N L j : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ v : Fin j → Fin L, (∏ i, weight L (v i)) *
    (if shift v < N then conv N (N-shift v) a else 0)

noncomputable def weighted (N d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (d+1), signedCoeff d r * moment N (slab N) (12-r) a

theorem eq_frozen_W (N d : ℕ) :
    weighted N d primeLog = GBLinnikFrozenAssembly.W N d := rfl

theorem moment_diff {N L j : ℕ} (hN : baseN < N) (hs : slab N ≤ 139) (hl : 4 ≤ L) :
    0 ≤ moment N L j ArithmeticFunction.vonMangoldt - moment N L j primeLog ∧
      moment N L j ArithmeticFunction.vonMangoldt - moment N L j primeLog ≤
        4*Real.log N*Real.sqrt N := by
  let A := 4*Real.log N*Real.sqrt N
  have hA : 0 ≤ A := by
    unfold A
    have hh : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    positivity
  let wt : (Fin j → Fin L) → ℝ := fun v => ∏ i, weight L (v i)
  let err : (Fin j → Fin L) → ℝ := fun v =>
    if shift v < N then conv N (N-shift v) ArithmeticFunction.vonMangoldt -
      conv N (N-shift v) primeLog else 0
  have he : moment N L j ArithmeticFunction.vonMangoldt - moment N L j primeLog =
      ∑ v, wt v * err v := by
    rw [moment,moment,← sum_sub_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases h : shift v < N
    · simp [wt,err,h,mul_sub]
    · simp [err,h]
  have hb (v : Fin j → Fin L) : 0 ≤ err v ∧ err v ≤ A := by
    by_cases h : shift v < N
    · have hh := sinWeightedConvDiff hN hs (Nat.sub_le N (shift v))
      simpa [err,h,A,conv] using hh
    · simp [err,h,hA]
  have hw (v : Fin j → Fin L) : 0 ≤ wt v :=
    prod_nonneg (fun i _ => weight_nonneg L (v i))
  rw [he]
  refine ⟨sum_nonneg (fun v _ => mul_nonneg (hw v) (hb v).1), ?_⟩
  calc
    _ ≤ ∑ v, wt v*A := sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hb v).2 (hw v))
    _ = A := by rw [← sum_mul,tuple_weight_sum_one L j hl]; ring

theorem weighted_diff {N d : ℕ} (hN : baseN < N) (hs : slab N ≤ 139) (hd : d ≤ 10) :
    |weighted N d ArithmeticFunction.vonMangoldt - GBLinnikFrozenAssembly.W N d| ≤
      232 * Real.log N*Real.sqrt N := by
  rw [← eq_frozen_W,weighted,weighted,← sum_sub_distrib]
  let E := fun r => moment N (slab N) (12-r) ArithmeticFunction.vonMangoldt -
      moment N (slab N) (12-r) primeLog
  have hEq : (∑ r ∈ range (d+1), (signedCoeff d r * moment N (slab N) (12-r) ArithmeticFunction.vonMangoldt -
      signedCoeff d r * moment N (slab N) (12-r) primeLog)) =
      ∑ r ∈ range (d+1), signedCoeff d r * E r := by
    apply sum_congr rfl
    intro r hr
    simp [E,mul_sub]
  have hL : 4 ≤ slab N := (by decide : 4≤71).trans (minSlab hN)
  have hE (r : ℕ) : 0 ≤ E r ∧ E r ≤ 4*Real.log N*Real.sqrt N := moment_diff hN hs hL
  rw [hEq]
  calc
    _ ≤ ∑ r ∈ range (d+1), |signedCoeff d r * E r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ range (d+1), |signedCoeff d r| * (4*Real.log N*Real.sqrt N) := by
      apply sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (hE r).1]
      exact mul_le_mul_of_nonneg_left (hE r).2 (abs_nonneg _)
    _ = (∑ r ∈ range (d+1), |signedCoeff d r|)*(4*Real.log N*Real.sqrt N) := by rw [sum_mul]
    _ ≤ _ := by
      have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hn : 0 ≤ 4*Real.log N*Real.sqrt N := mul_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg h1)) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right (coeff_sum_le hd) hn).trans_eq (by ring)

end GBLinnikSigned
#print axioms GBLinnikSigned.weighted_diff
