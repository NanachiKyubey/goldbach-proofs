import Goldbach.PowerSavingDefs
import Goldbach.MajorArcGRHAux
import GRHCharacterSum

namespace Goldbach

open Finset
open scoped Classical

namespace PowerSavingGap

lemma cast_Y (X : ℕ) : (Y X : ℝ) = 2 * x X := by
  simp [Y, x]

lemma sqrt_Y_le (X : ℕ) : Real.sqrt (Y X : ℝ) ≤ 2 * Real.sqrt (x X) := by
  rw [cast_Y, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)

lemma one_le_L (X : ℕ) : 1 ≤ L X := by
  have hlog := Real.log_natCast_nonneg (Y X)
  rw [cast_Y] at hlog
  unfold L
  linarith

private lemma classSum_sub_prefix (seq : ℕ → ℂ) {lo hi t res : ℕ} (hlo : lo ≤ hi) :
    classSum seq lo hi t res = classSum seq 0 hi t res - classSum seq 0 lo t res := by
  let P := fun n : ℕ => n ≡ res [MOD t]
  have hdis : Disjoint ((Ioc lo hi).filter P) ((Ioc 0 lo).filter P) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have h₂ := (mem_Ioc.mp (mem_filter.mp hn').1).2
    omega
  have hsplit : (Ioc lo hi).filter P ∪ (Ioc 0 lo).filter P = (Ioc 0 hi).filter P := by
    ext n
    by_cases h : P n
    · simp only [mem_union, mem_filter, mem_Ioc, h, and_true]
      omega
    · simp [h]
  apply eq_sub_of_add_eq
  change (∑ n ∈ (Ioc lo hi).filter P, seq n) + (∑ n ∈ (Ioc 0 lo).filter P, seq n) =
    ∑ n ∈ (Ioc 0 hi).filter P, seq n
  rw [← sum_union hdis, hsplit]

private lemma prime_prefix_real (j t res : ℕ) :
    classSum vM 0 j t res =
      ((∑ n ∈ (Icc 1 j).filter (fun n => n ≡ res [MOD t]),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  have hI : Ioc 0 j = Icc 1 j := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [classSum, hI, Complex.ofReal_sum]
  rfl

private lemma prime_prefix_noncoprime {X t res j : ℕ}
    (hX : 3 ≤ X) (ht : 1 ≤ t) (htX : t ≤ X) (hj : j ≤ Y X) (hcop : ¬ res.Coprime t) :
    ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ 2 * L X ^ 2 := by
  rw [dens, if_neg hcop, mul_zero, sub_zero, prime_prefix_real, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
  have hsub : (Icc 1 j).filter (fun n => n ≡ res [MOD t]) ⊆
      (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime t) := by
    intro n hn
    obtain ⟨hI, heq⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2.trans hj⟩, ?_⟩
    intro hnc
    have hu := (ZMod.isUnit_iff_coprime n t).mpr hnc
    rw [(ZMod.natCast_eq_natCast_iff n res t).mpr heq] at hu
    exact hcop ((ZMod.isUnit_iff_coprime res t).mp hu)
  have hlogt : Real.log (t : ℝ) ≤ L X := by
    have htY : t ≤ Y X := by unfold Y; omega
    have hlog := Real.log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr htY)
    rw [cast_Y] at hlog
    unfold L
    linarith
  have hlogY : (Nat.log 2 (Y X) : ℝ) ≤ 2 * L X := by
    have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hY : 0 < Y X := by unfold Y; omega
    have hlog := natLog_two_mul_log_two_le (Y X) hY
    rw [cast_Y] at hlog
    have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 (Y X)))
    unfold L
    linarith
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (Nat.log 2 (Y X) : ℝ) * Real.log t := vonMangoldt_noncoprime_le t (Y X) ht
    _ ≤ (2 * L X) * L X := mul_le_mul hlogY hlogt
      (Real.log_natCast_nonneg t) (by linarith [one_le_L X])
    _ = _ := by ring

private lemma prime_prefix_short {j t res : ℕ} (hj : j < 2) (ht : 1 ≤ t)
    (hcop : res.Coprime t) : ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ 1 := by
  have hsum : classSum vM 0 j t res = 0 := by
    rw [prime_prefix_real]
    refine Complex.ofReal_eq_zero.mpr (sum_eq_zero fun n hn => ?_)
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have h : n = 1 := by omega
    simp [h]
  rw [hsum, zero_sub, norm_neg, dens, if_pos hcop, mul_one_div, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  have hφ := Nat.totient_pos.mpr ht
  exact (div_le_one (Nat.cast_pos.mpr hφ)).mpr (Nat.cast_le.mpr (by omega))

end PowerSavingGap

open PowerSavingGap

/-- Uniform von Mangoldt mass in every interval residue class under Dirichlet GRH. -/
theorem ps_prime_class_of : ps_prime_class := by
  intro H
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound H
  refine ⟨2 * (8 * K + 2), by positivity, ?_⟩
  intro X t res lo hi hX ht htX hlo hhi
  have : NeZero t := ⟨by omega⟩
  let E := Real.sqrt (x X) * L X ^ 2
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hsqrt : 1 ≤ Real.sqrt (x X) := Real.one_le_sqrt.mpr hx
  have hE₁ : 1 ≤ E := one_le_mul_of_one_le_of_one_le hsqrt (one_le_pow₀ (one_le_L X))
  have hC : 2 ≤ 8 * K + 2 := by linarith
  have hpref (j : ℕ) (hj : j ≤ Y X) :
      ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ (8 * K + 2) * E := by
    by_cases hcop : res.Coprime t
    · by_cases hj₂ : 2 ≤ j
      · have hb := hprog t res hcop (j : ℝ) (by exact_mod_cast hj₂)
        rw [Nat.floor_natCast] at hb
        have hmain : (j : ℂ) * dens t res = (((j : ℝ) / t.totient : ℝ) : ℂ) := by
          simp only [dens, if_pos hcop, mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
        rw [prime_prefix_real, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hbase : 2 * (t : ℝ) * j ≤ (2 * x X) ^ 2 := by
          have ht' : (t : ℝ) ≤ x X := Nat.cast_le.mpr htX
          have hj' : (j : ℝ) ≤ 2 * x X := (Nat.cast_le.mpr hj).trans_eq (cast_Y X)
          calc
            _ ≤ 2 * x X * (2 * x X) := by gcongr
            _ = _ := by ring
        have hlog : Real.log (2 * (t : ℝ) * j) ≤ 2 * L X := by
          calc
            _ ≤ Real.log ((2 * x X) ^ 2) := Real.log_le_log (by positivity) hbase
            _ = 2 * Real.log (2 * x X) := by simp [Real.log_pow]
            _ ≤ _ := by unfold L; linarith
        have hlog₀ : 0 ≤ Real.log (2 * (t : ℝ) * j) := by
          apply Real.log_nonneg
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr ht))
            (Nat.one_le_cast.mpr (by omega))
        have hs : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (x X) :=
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj)).trans (sqrt_Y_le X)
        calc
          _ ≤ _ := hb
          _ ≤ K * (2 * Real.sqrt (x X)) * (2 * L X) ^ 2 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le)
              (pow_le_pow_left₀ hlog₀ hlog _) (sq_nonneg _) (by positivity)
          _ = 8 * K * E := by dsimp [E]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact (prime_prefix_short (by omega) ht hcop).trans
          (one_le_mul_of_one_le_of_one_le (by linarith) hE₁)
    · have hL₂ : L X ^ 2 ≤ E := by
        calc
          _ = 1 * L X ^ 2 := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt (sq_nonneg _)
      exact (prime_prefix_noncoprime hX ht htX hj hcop).trans
        (mul_le_mul hC hL₂ (sq_nonneg _) (by linarith))
  have hsplit :
      classSum vM lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res =
        (classSum vM 0 hi t res - (hi : ℂ) * dens t res) -
          (classSum vM 0 lo t res - (lo : ℂ) * dens t res) := by
    rw [classSum_sub_prefix vM hlo, Nat.cast_sub hlo]
    ring
  rw [hsplit]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hpref hi hhi) (hpref lo (hlo.trans hhi))
    _ = _ := by dsimp [E]; ring

end Goldbach
