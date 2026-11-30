import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

namespace Conjectures.Cuts.Task33c66e23a699d69a8e4fdcffAux

private def ppImage (M : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.sqrt M + 1)) ×ˢ (Finset.range (Nat.log 2 M + 1))).image
    (fun pk => pk.1 ^ pk.2)

private theorem mem_ppImage (M m : ℕ) (hm : m ≤ M)
    (hne : ArithmeticFunction.vonMangoldt m ≠ 0) (hnp : ¬ Nat.Prime m) :
    m ∈ ppImage M := by
  obtain ⟨p, k, hp, hkpos, hpk⟩ :=
    (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    have heq : p = m := by simpa [hk1] using hpk
    exact hnp (heq ▸ hp)
  have hp2 : p ^ 2 ≤ M := (Nat.pow_le_pow_right hp.pos hk2).trans (hpk.le.trans hm)
  have hp_le : p ≤ Nat.sqrt M := Nat.le_sqrt'.mpr hp2
  have h2k : 2 ^ k ≤ M := (Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans hm)
  have hk_le : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2k
  unfold ppImage
  exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)⟩, hpk⟩

private theorem card_ppImage_le (M : ℕ) :
    (ppImage M).card ≤ (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
  unfold ppImage
  simpa only [Finset.card_product, Finset.card_range] using
    (Finset.card_image_le (f := fun pk : ℕ × ℕ => pk.1 ^ pk.2)
      (s := Finset.range (Nat.sqrt M + 1) ×ˢ Finset.range (Nat.log 2 M + 1)))

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  simp only [Real.log_exp, Real.log_pow, Nat.cast_two] at hlog
  linarith

private theorem eighth_root_powers (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 4 = Real.sqrt x ∧
      Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 8 = x := by
  have h4 : Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 4 = Real.sqrt x := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt x)), Real.sq_sqrt (Real.sqrt_nonneg x)]
  exact ⟨h4, by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4, Real.sq_sqrt hx]⟩

private theorem triple_sqrt_log (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  let u := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu : 0 < u := Real.sqrt_pos.mpr
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have h8 : u ^ 8 = x := (eighth_root_powers x (by linarith)).2
  calc
    Real.log x = Real.log (u ^ 8) := congrArg Real.log h8.symm
    _ = 8 * Real.log u := by rw [Real.log_pow] <;> push_cast <;> ring
    _ ≤ 8 * u := by linarith [Real.log_le_sub_one_of_pos hu]

end Conjectures.Cuts.Task33c66e23a699d69a8e4fdcffAux

open Conjectures.Cuts.Task33c66e23a699d69a8e4fdcffAux in
theorem Conjectures.Cuts.Task33c66e23a699d69a8e4fdcff : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∑ x6 ∈ Finset.range (x4 + (1 : ℕ)) with ¬(Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))), ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x6 + (2 : ℕ)) ≤ x1 * ↑x4) := by
  intro ε hε
  let K : ℕ := Nat.ceil (61440 / ε) + 1
  refine ⟨max 16 (K ^ 8), ?_⟩
  intro X hX
  have h16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hKX : K ^ 8 ≤ X := (le_max_right _ _).trans hX
  let M := 2 * X + 2
  let f := fun n : ℕ => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)
  let Snz := (Finset.range (X + 1)).filter (fun n => n ∈ ppImage M ∨ n + 2 ∈ ppImage M)
  have hsum :
      (∑ n ∈ Finset.range (X + 1), if ¬(Nat.Prime n ∧ Nat.Prime (n + 2)) then f n else 0)
        ≤ ∑ n ∈ Snz, f n := by
    dsimp only [Snz]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hnp : ¬(Nat.Prime n ∧ Nat.Prime (n + 2))
    · by_cases hz : f n = 0
      · simp [hnp, hz]
      · have hnle : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp (show
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) ≠ 0 from hz)
        have hpp : n ∈ ppImage M ∨ n + 2 ∈ ppImage M := by
          by_cases hp : Nat.Prime n
          · exact Or.inr (mem_ppImage M (n + 2) (by dsimp [M]; omega) hright
              (fun hp2 => hnp ⟨hp, hp2⟩))
          · exact Or.inl (mem_ppImage M n (by dsimp [M]; omega) hleft hp)
        simp [hnp, hpp]
    · rw [if_neg hnp]
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  have hcover : Snz ⊆ ppImage M ∪ (ppImage M).image (fun m => m - 2) := by
    intro n hn
    dsimp only [Snz] at hn
    rcases (Finset.mem_filter.mp hn).2 with h | h
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨n + 2, h, by omega⟩))
  let shifted := (ppImage M).image (fun m => m - 2)
  have hcard : Snz.card ≤ 2 * ((Nat.sqrt M + 1) * (Nat.log 2 M + 1)) := calc
    Snz.card ≤ (ppImage M ∪ shifted).card := Finset.card_le_card hcover
    (ppImage M ∪ shifted).card ≤ (ppImage M).card + shifted.card :=
      Finset.card_union_le (ppImage M) shifted
    (ppImage M).card + shifted.card ≤ (ppImage M).card + (ppImage M).card :=
      Nat.add_le_add le_rfl (Finset.card_image_le :
        ((ppImage M).image (fun m => m - 2)).card ≤ (ppImage M).card)
    (ppImage M).card + (ppImage M).card ≤ 2 * ((Nat.sqrt M + 1) * (Nat.log 2 M + 1)) := by
      simpa only [two_mul] using Nat.add_le_add (card_ppImage_le M) (card_ppImage_le M)
  have hx16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h16
  have hx : 0 ≤ (X : ℝ) := by positivity
  have hM4 : M ≤ 4 * X := by dsimp [M]; omega
  have hMX2 : M ≤ X ^ 2 := by
    rw [pow_two]
    exact hM4.trans (Nat.mul_le_mul_right X (show 4 ≤ X by omega))
  have hsquare : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hx
  have hs : (Nat.sqrt M : ℝ) + 1 ≤ 3 * Real.sqrt (X : ℝ) := by
    have hsq : (Nat.sqrt M : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by
      exact_mod_cast (Nat.sqrt_le' M).trans hM4
    have hbound : (Nat.sqrt M : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      calc
        (Nat.sqrt M : ℝ) ^ 2 ≤ 4 * (X : ℝ) := hsq
        _ = (2 * Real.sqrt (X : ℝ)) ^ 2 := by rw [mul_pow, hsquare] <;> ring
    have hs1 : 1 ≤ Real.sqrt (X : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
      rw [one_pow, hsquare]
      linarith
    linarith
  have hl1 : 1 ≤ Real.log (X : ℝ) := by
    have h4X : (2 : ℝ) ^ 2 ≤ (X : ℝ) := by
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h := Real.log_le_log (by positivity) h4X
    simp only [Real.log_pow, Nat.cast_two] at h
    linarith [log_two_gt_half]
  have hl : (Nat.log 2 M : ℝ) + 1 ≤ 5 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (X : ℝ) ^ 2 := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by dsimp [M]; omega)).trans hMX2
    have h := Real.log_le_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_two] at h
    have hhalf := mul_le_mul_of_nonneg_left log_two_gt_half.le
      (show 0 ≤ (Nat.log 2 M : ℝ) by positivity)
    linarith
  have hf : ∀ n ∈ Snz, f n ≤ 4 * Real.log (X : ℝ) ^ 2 := by
    intro n hn
    dsimp only [Snz] at hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hnle : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnI)
    have hlog (m : ℕ) (hmM : m ≤ M) :
        ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log (X : ℝ) := by
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : ArithmeticFunction.vonMangoldt 0 ≤ Real.log ((0 : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        simp only [Nat.cast_zero, Real.log_zero] at h0
        linarith
      · have hm : 0 < m := Nat.pos_of_ne_zero hm0
        have hmX : (m : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hmM.trans hMX2
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have h := Real.log_le_log hmpos hmX
        simp only [Real.log_pow, Nat.cast_two] at h
        calc
          ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := by
            apply ArithmeticFunction.vonMangoldt_le_log
          _ ≤ 2 * Real.log (X : ℝ) := h
    have h := mul_le_mul (hlog n (by dsimp [M]; omega))
      (hlog (n + 2) (by dsimp [M]; omega))
      ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    calc
      f n ≤ (2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) := h
      _ = 4 * Real.log (X : ℝ) ^ 2 := by ring
  have hcardR : (Snz.card : ℝ) ≤
      2 * (((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1)) := by
    exact_mod_cast hcard
  let u := Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ)))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨hu4, hu8⟩ := eighth_root_powers (X : ℝ) hx
  have hKu : (K : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) hu
    change (K : ℝ) ^ 8 ≤ u ^ 8
    rw [show u ^ 8 = (X : ℝ) from hu8]
    exact_mod_cast hKX
  have hceil : 61440 / ε ≤ (K : ℝ) := by
    have h := Nat.le_ceil (61440 / ε)
    dsimp [K]
    push_cast
    linarith
  have hεu : 61440 ≤ ε * u := by
    have h := (div_le_iff₀ hε).mp (hceil.trans hKu)
    simpa [mul_comm] using h
  have hlog3 : Real.log (X : ℝ) ^ 3 ≤ (8 * u) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (triple_sqrt_log (X : ℝ) (by linarith)) 3
  simp only [Finset.sum_filter]
  calc
    (∑ n ∈ Finset.range (X + 1), if ¬(Nat.Prime n ∧ Nat.Prime (n + 2)) then f n else 0)
        ≤ ∑ n ∈ Snz, f n := hsum
    _ ≤ ∑ _n ∈ Snz, 4 * Real.log (X : ℝ) ^ 2 :=
      Finset.sum_le_sum hf
    _ = (Snz.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((3 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)))) *
        (4 * Real.log (X : ℝ) ^ 2) := by
      have hproduct :
          ((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1) ≤
            (3 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)) :=
        mul_le_mul hs hl (by positivity) (by positivity)
      have hscaled := mul_le_mul_of_nonneg_left hproduct (show (0 : ℝ) ≤ 2 by norm_num)
      have hweight : 0 ≤ 4 * Real.log (X : ℝ) ^ 2 := by positivity
      calc
        (Snz.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) ≤
            (2 * (((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1))) *
              (4 * Real.log (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcardR hweight
        _ ≤ (2 * ((3 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)))) *
            (4 * Real.log (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hscaled hweight
    _ = 120 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 3 := by ring
    _ ≤ 120 * Real.sqrt (X : ℝ) * (8 * u) ^ 3 :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 61440 * u ^ 7 := by rw [← show u ^ 4 = Real.sqrt (X : ℝ) from hu4]; ring
    _ ≤ (ε * u) * u ^ 7 := mul_le_mul_of_nonneg_right hεu (pow_nonneg hu _)
    _ = ε * (X : ℝ) := by rw [← show u ^ 8 = (X : ℝ) from hu8]; ring
