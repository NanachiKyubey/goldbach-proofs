import Goldbach.Barrier2Variance
import Goldbach.BarrierHoeffding
import Goldbach.BarrierTail
import Goldbach.BarrierCount
import Goldbach.BarrierMain

/-! # Counting a single choice that works for every character and exponential test -/

namespace Goldbach.Barrier2

open Finset BarrierWeightAux
open scoped Classical

noncomputable section

private lemma dev_trivial {N y : ℕ} (hy : y ≤ N) (σ : Fin N → Fin 6)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    ‖barrierDev (weight N σ) c y‖ ≤ (y : ℝ) * Real.log N := by
  unfold barrierDev
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Icc 1 y, ‖((weight N σ n - primeLog n : ℝ) : ℂ) * c n‖
      ≤ ∑ _n ∈ Icc 1 y, Real.log N := by
        refine sum_le_sum fun n hn => ?_
        have hm := weight_majorant N σ n
        have ha : |weight N σ n - primeLog n| ≤ primeLog n := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |weight N σ n - primeLog n| * ‖c n‖ ≤ primeLog n * 1 :=
            mul_le_mul ha (hc n) (norm_nonneg _) (primeLog_nonneg n)
          _ ≤ Real.log N := by rw [mul_one]; exact primeLog_le_log ((mem_Icc.mp hn).2.trans hy)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma small_height (N y : ℕ) (h : y < 35) : (y : ℝ) * Real.log N ≤ barrierBound N y := by
  have hs1 : 1 ≤ Real.sqrt ((y : ℝ) + 1) := by
    rw [Real.one_le_sqrt]
    linarith [Nat.cast_nonneg (α := ℝ) y]
  unfold barrierBound
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg N)
  by_cases hy : y ≤ 26
  · have h' : (y : ℝ) ≤ 26 := by exact_mod_cast hy
    linarith
  · have hs2 : (2 : ℝ) ≤ Real.sqrt ((y : ℝ) + 1) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num; exact_mod_cast (show 4 ≤ y + 1 by omega))
    have h' : (y : ℝ) ≤ 35 := by exact_mod_cast h.le
    linarith

private def bad (N : ℕ) (c : ℕ → ℂ) (y : ℕ) : Finset (Fin N → Fin 6) :=
  univ.filter fun σ => barrierBound N y < ‖barrierDev (weight N σ) c y‖

private lemma mem_bad {N y : ℕ} {c : ℕ → ℂ} {σ : Fin N → Fin 6} :
    σ ∈ bad N c y ↔ barrierBound N y < ‖barrierDev (weight N σ) c y‖ := by
  simp [bad]

private lemma card_bad (N : ℕ) (hN : 2 ≤ N) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (y : ℕ) (hy : y ≤ N) : ((bad N c y).card : ℝ) ≤ 4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6 := by
  by_cases hsmall : y < 35
  · have hz : bad N c y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact (not_lt.mpr ((dev_trivial hy σ hc).trans (small_height N y hsmall))) (mem_bad.mp hσ)
    rw [hz, card_empty, Nat.cast_zero]
    positivity
  have hs6 : (6 : ℝ) ≤ Real.sqrt ((y : ℝ) + 1) := by
    calc (6 : ℝ) = Real.sqrt (6 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by norm_num; exact_mod_cast (show 36 ≤ y + 1 by omega))
  have hcr : ∀ n, |(c n).re| ≤ 1 := fun n => (Complex.abs_re_le_norm (c n)).trans (hc n)
  have hci : ∀ n, |(c n).im| ≤ 1 := fun n => (Complex.abs_im_le_norm (c n)).trans (hc n)
  obtain ⟨Xr, br, dr, hXr, hbr, hVr, hdr, hsr⟩ := decompose N y hy (fun n => (c n).re) hcr
  obtain ⟨Xi, bi, di, hXi, hbi, hVi, hdi, hsi⟩ := decompose N y hy (fun n => (c n).im) hci
  have hr := barrier_tail_aux_abs barrier_hoeffding_of N hN y Xr br hXr hbr hVr
  have hi := barrier_tail_aux_abs barrier_hoeffding_of N hN y Xi bi hXi hbi hVi
  have hre (σ : Fin N → Fin 6) : (barrierDev (weight N σ) c y).re = ∑ i, Xr i (σ i) + dr := by
    rw [← hsr σ, barrierDev, Complex.re_sum]
    exact sum_congr rfl fun n _ => Complex.re_ofReal_mul _ _
  have him (σ : Fin N → Fin 6) : (barrierDev (weight N σ) c y).im = ∑ i, Xi i (σ i) + di := by
    rw [← hsi σ, barrierDev, Complex.im_sum]
    exact sum_congr rfl fun n _ => Complex.im_ofReal_mul _ _
  let t := 12 * Real.sqrt ((y : ℝ) + 1) * Real.log N
  let R := univ.filter fun σ : Fin N → Fin 6 => t ≤ |∑ i, Xr i (σ i)|
  let I := univ.filter fun σ : Fin N → Fin 6 => t ≤ |∑ i, Xi i (σ i)|
  have hsub : bad N c y ⊆ R ∪ I := by
    intro σ hσ
    by_contra h
    simp only [R, I, mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at h
    obtain ⟨h₁, h₂⟩ := h
    have hn := Complex.norm_le_abs_re_add_abs_im (barrierDev (weight N σ) c y)
    rw [hre σ, him σ] at hn
    have ha := abs_add_le (∑ i, Xr i (σ i)) dr
    have hb := abs_add_le (∑ i, Xi i (σ i)) di
    have hL := mul_nonneg (sub_nonneg.mpr hs6) (Real.log_natCast_nonneg N)
    have hbad := mem_bad.mp hσ
    unfold t at h₁ h₂
    unfold barrierBound at hbad
    linarith
  calc ((bad N c y).card : ℝ) ≤ (R.card : ℝ) + (I.card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le R I)
    _ ≤ 2 * ((6 : ℝ) ^ N / (N : ℝ) ^ 6) + 2 * ((6 : ℝ) ^ N / (N : ℝ) ^ 6) := add_le_add hr hi
    _ = _ := by ring

private def characterTests (N : ℕ) : Finset (ℕ → ℂ) :=
  (Icc 1 (N ^ 2)).biUnion fun q => (BarrierMain.chars q).image (charTest q)

private def tests (N : ℕ) : Finset (ℕ → ℂ) :=
  characterTests N ∪ (range (N ^ 3 + 1)).image (expTest N)

private lemma test_norm {N : ℕ} {c : ℕ → ℂ} (hc : c ∈ tests N) (n : ℕ) : ‖c n‖ ≤ 1 := by
  rcases mem_union.mp hc with h | h
  · obtain ⟨q, _, hq⟩ := mem_biUnion.mp h
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hq
    exact BarrierMain.norm_charTest_le_one q χ n
  · obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact BarrierMain.norm_expTest_le_one N k n

private lemma card_characterTests (N : ℕ) : (characterTests N).card ≤ N ^ 4 := by
  unfold characterTests
  calc _ ≤ ∑ q ∈ Icc 1 (N ^ 2), ((BarrierMain.chars q).image (charTest q)).card := card_biUnion_le
    _ ≤ ∑ q ∈ Icc 1 (N ^ 2), Nat.card (DirichletCharacter ℂ q) := by
        refine sum_le_sum fun q hq => ?_
        rw [← BarrierMain.card_chars (mem_Icc.mp hq).1]
        exact card_image_le
    _ ≤ (N ^ 2) ^ 2 := barrier_char_count_of (N ^ 2)
    _ = N ^ 4 := by ring

private lemma card_tests (N : ℕ) : (tests N).card ≤ N ^ 4 + N ^ 3 + 1 := by
  have he : ((range (N ^ 3 + 1)).image (expTest N)).card ≤ N ^ 3 + 1 :=
    card_image_le.trans_eq (card_range _)
  unfold tests
  exact (card_union_le _ _).trans ((add_le_add (card_characterTests N) he).trans_eq (by ring))

theorem exists_good (N : ℕ) (hN : 17 ≤ N) : ∃ σ : Fin N → Fin 6,
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev (weight N σ) (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev (weight N σ) (expTest N k) y‖ ≤ barrierBound N y) := by
  let J := (tests N) ×ˢ (range (N + 1))
  let B := J.biUnion fun t => bad N t.1 t.2
  let ε := 4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hB : (B.card : ℝ) ≤ (J.card : ℝ) * ε := by
    have h := BarrierMain.card_biUnion_le_sum J (fun t => bad N t.1 t.2) (fun _ => ε)
      (fun t ht => card_bad N (by omega) t.1 (test_norm (mem_product.mp ht).1) t.2
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp ht).2)))
    exact h.trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hJ : (J.card : ℝ) ≤ ((N : ℝ) + 1) * ((N : ℝ) ^ 4 + (N : ℝ) ^ 3 + 1) := by
    have h : J.card ≤ (N + 1) * (N ^ 4 + N ^ 3 + 1) := by
      rw [show J.card = (tests N).card * (N + 1) by simp [J], Nat.mul_comm (tests N).card]
      exact Nat.mul_le_mul_left _ (card_tests N)
    exact_mod_cast h
  have hN6 : 0 < (N : ℝ) ^ 6 := pow_pos (by exact_mod_cast (show 0 < N by omega)) 6
  have hB' : (B.card : ℝ) < (6 : ℝ) ^ N := by
    calc (B.card : ℝ) ≤ ((N : ℝ) + 1) * ((N : ℝ) ^ 4 + (N : ℝ) ^ 3 + 1) * ε :=
          hB.trans (mul_le_mul_of_nonneg_right hJ hε)
      _ = (4 * (((N : ℝ) + 1) * ((N : ℝ) ^ 4 + (N : ℝ) ^ 3 + 1)) / (N : ℝ) ^ 6) *
          (6 : ℝ) ^ N := by dsimp [ε]; ring
      _ < 1 * (6 : ℝ) ^ N := mul_lt_mul_of_pos_right
          ((div_lt_one hN6).mpr (BarrierMain.poly_lt N hN)) (by positivity)
      _ = _ := one_mul _
  have hlt : B.card < (univ : Finset (Fin N → Fin 6)).card := by
    have hΩ : Fintype.card (Fin N → Fin 6) = 6 ^ N := by simp
    rw [card_univ, hΩ]
    exact_mod_cast hB'
  obtain ⟨σ, _, hσ⟩ := exists_mem_notMem_of_card_lt_card hlt
  have good {c : ℕ → ℂ} (hc : c ∈ tests N) {y : ℕ} (hy : y ≤ N) :
      ‖barrierDev (weight N σ) c y‖ ≤ barrierBound N y := by
    by_contra! h
    exact hσ (mem_biUnion.mpr ⟨(c, y), mem_product.mpr ⟨hc, mem_range.mpr (Nat.lt_succ_of_le hy)⟩,
      mem_bad.mpr h⟩)
  refine ⟨σ, ?_, ?_⟩
  · intro q hq hqN χ y hy
    apply good ?_ hy
    exact mem_union_left _ (mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq, hqN⟩,
      mem_image.mpr ⟨χ, BarrierMain.mem_chars hq χ, rfl⟩⟩)
  · intro k hk y hy
    apply good ?_ hy
    exact mem_union_right _ (mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)

end
end Goldbach.Barrier2
