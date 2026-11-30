import Mathlib

namespace Conjectures.Cuts.Task80f2f72fecbf9edacaafd286_aux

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

private theorem pair_bound (a1 a2 inv1 inv2 : ℕ → ℕ)
    (hinv1 : ∀ k, 1 ≤ k → inv1 (a1 k) = k)
    (hinv2 : ∀ k, 1 ≤ k → inv2 (a2 k) = k)
    (hpos1 : ∀ k, 1 ≤ k → 0 < a1 k)
    (hpos2 : ∀ k, 1 ≤ k → 0 < a2 k)
    (hle1 : ∀ k, a1 k ≤ 6 * k + 5)
    (hle2 : ∀ k, a2 k ≤ 6 * k + 5)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ k ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime (a1 k) ∧ Nat.Prime (a2 k)),
        ArithmeticFunction.vonMangoldt (a1 k) * ArithmeticFunction.vonMangoldt (a2 k)) ≤
        ε * (X : ℝ) := by
  let K : ℕ := Nat.ceil (102400 / ε) + 1
  refine ⟨max 16 (K ^ 8), ?_⟩
  intro X hX
  have h16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hKX : K ^ 8 ≤ X := (le_max_right _ _).trans hX
  let M := 12 * X + 5
  have hM16 : M ≤ 16 * X := by dsimp [M]; omega
  have hMX2 : M ≤ X ^ 2 := by
    rw [pow_two]
    exact hM16.trans (Nat.mul_le_mul_right X h16)
  let f := fun k : ℕ => ArithmeticFunction.vonMangoldt (a1 k) * ArithmeticFunction.vonMangoldt (a2 k)
  let Snz := (Finset.Ioc X (2 * X)).filter (fun k => a1 k ∈ ppImage M ∨ a2 k ∈ ppImage M)
  have hsum :
      (∑ k ∈ Finset.Ioc X (2 * X), if ¬(Nat.Prime (a1 k) ∧ Nat.Prime (a2 k)) then f k else 0)
        ≤ ∑ k ∈ Snz, f k := by
    dsimp only [Snz]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hnp : ¬(Nat.Prime (a1 k) ∧ Nat.Prime (a2 k))
    · by_cases hz : f k = 0
      · simp [hnp, hz]
      · have hkle := (Finset.mem_Ioc.mp hk).2
        have ha1M : a1 k ≤ M := le_trans (hle1 k) (by dsimp [M]; omega)
        have ha2M : a2 k ≤ M := le_trans (hle2 k) (by dsimp [M]; omega)
        obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp (show
          ArithmeticFunction.vonMangoldt (a1 k) * ArithmeticFunction.vonMangoldt (a2 k) ≠ 0 from hz)
        have hpp : a1 k ∈ ppImage M ∨ a2 k ∈ ppImage M := by
          by_cases hp : Nat.Prime (a1 k)
          · exact Or.inr (mem_ppImage M (a2 k) ha2M hright (fun hp2 => hnp ⟨hp, hp2⟩))
          · exact Or.inl (mem_ppImage M (a1 k) ha1M hleft hp)
        simp [hnp, hpp]
    · rw [if_neg hnp]
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  have hcover : Snz ⊆ (ppImage M).image inv1 ∪ (ppImage M).image inv2 := by
    intro k hk
    dsimp only [Snz] at hk
    obtain ⟨hkI, hpp⟩ := Finset.mem_filter.mp hk
    have hkX := (Finset.mem_Ioc.mp hkI).1
    rcases hpp with hmem1 | hmem2
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨a1 k, hmem1, hinv1 k (by omega)⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨a2 k, hmem2, hinv2 k (by omega)⟩))
  have hcard : Snz.card ≤ 2 * ((Nat.sqrt M + 1) * (Nat.log 2 M + 1)) := calc
    Snz.card ≤ ((ppImage M).image inv1 ∪ (ppImage M).image inv2).card :=
      Finset.card_le_card hcover
    _ ≤ ((ppImage M).image inv1).card + ((ppImage M).image inv2).card :=
      Finset.card_union_le _ _
    _ ≤ (ppImage M).card + (ppImage M).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * ((Nat.sqrt M + 1) * (Nat.log 2 M + 1)) := by
      simpa only [two_mul] using Nat.add_le_add (card_ppImage_le M) (card_ppImage_le M)
  have hx16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h16
  have hx : 0 ≤ (X : ℝ) := by positivity
  have hsquare : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hx
  have hs : (Nat.sqrt M : ℝ) + 1 ≤ 5 * Real.sqrt (X : ℝ) := by
    have hsq : (Nat.sqrt M : ℝ) ^ 2 ≤ 16 * (X : ℝ) := by
      exact_mod_cast (Nat.sqrt_le' M).trans hM16
    have hbound : (Nat.sqrt M : ℝ) ≤ 4 * Real.sqrt (X : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      calc
        (Nat.sqrt M : ℝ) ^ 2 ≤ 16 * (X : ℝ) := hsq
        _ = (4 * Real.sqrt (X : ℝ)) ^ 2 := by rw [mul_pow, hsquare] <;> ring
    have hs1 : 1 ≤ Real.sqrt (X : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
      rw [one_pow, hsquare]
      linarith
    linarith
  have hl1 : 1 ≤ Real.log (X : ℝ) := by
    have h4X : (2 : ℝ) ^ 2 ≤ (X : ℝ) := by
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlogFour := Real.log_le_log (by positivity) h4X
    simp only [Real.log_pow, Nat.cast_two] at hlogFour
    linarith [log_two_gt_half]
  have hl : (Nat.log 2 M : ℝ) + 1 ≤ 5 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (X : ℝ) ^ 2 := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by dsimp [M]; omega)).trans hMX2
    have hlogPow := Real.log_le_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_two] at hlogPow
    have hhalf := mul_le_mul_of_nonneg_left log_two_gt_half.le
      (show 0 ≤ (Nat.log 2 M : ℝ) by positivity)
    linarith
  have hf : ∀ k ∈ Snz, f k ≤ 4 * Real.log (X : ℝ) ^ 2 := by
    intro k hn
    dsimp only [Snz] at hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hnle := (Finset.mem_Ioc.mp hnI).2
    have hnpos := (Finset.mem_Ioc.mp hnI).1
    have hlog (m : ℕ) (hm : 0 < m) (hmM : m ≤ M) :
        ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log (X : ℝ) := by
      have hmX : (m : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hmM.trans hMX2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hlogle := Real.log_le_log hmpos hmX
      simp only [Real.log_pow, Nat.cast_two] at hlogle
      calc
        ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := by
          apply ArithmeticFunction.vonMangoldt_le_log
        _ ≤ 2 * Real.log (X : ℝ) := hlogle
    have hproduct := mul_le_mul
      (hlog (a1 k) (hpos1 k (by omega)) (le_trans (hle1 k) (by dsimp [M]; omega)))
      (hlog (a2 k) (hpos2 k (by omega)) (le_trans (hle2 k) (by dsimp [M]; omega)))
      ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    calc
      f k ≤ (2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) := hproduct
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
  have hceil : 102400 / ε ≤ (K : ℝ) := by
    have hleCeil := Nat.le_ceil (102400 / ε)
    dsimp [K]
    push_cast
    linarith
  have hεu : 102400 ≤ ε * u := by
    have hleMul := (div_le_iff₀ hε).mp (hceil.trans hKu)
    simpa [mul_comm] using hleMul
  have hlog3 : Real.log (X : ℝ) ^ 3 ≤ (8 * u) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (triple_sqrt_log (X : ℝ) (by linarith)) 3
  simp only [Finset.sum_filter]
  calc
    (∑ k ∈ Finset.Ioc X (2 * X), if ¬(Nat.Prime (a1 k) ∧ Nat.Prime (a2 k)) then f k else 0)
        ≤ ∑ k ∈ Snz, f k := hsum
    _ ≤ ∑ _n ∈ Snz, 4 * Real.log (X : ℝ) ^ 2 :=
      Finset.sum_le_sum hf
    _ = (Snz.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((5 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)))) *
        (4 * Real.log (X : ℝ) ^ 2) := by
      have hproduct :
          ((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1) ≤
            (5 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)) :=
        mul_le_mul hs hl (by positivity) (by positivity)
      have hscaled := mul_le_mul_of_nonneg_left hproduct (show (0 : ℝ) ≤ 2 by norm_num)
      have hweight : 0 ≤ 4 * Real.log (X : ℝ) ^ 2 := by positivity
      calc
        (Snz.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) ≤
            (2 * (((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1))) *
              (4 * Real.log (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcardR hweight
        _ ≤ (2 * ((5 * Real.sqrt (X : ℝ)) * (5 * Real.log (X : ℝ)))) *
            (4 * Real.log (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hscaled hweight
    _ = 200 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 3 := by ring
    _ ≤ 200 * Real.sqrt (X : ℝ) * (8 * u) ^ 3 :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 102400 * u ^ 7 := by rw [← show u ^ 4 = Real.sqrt (X : ℝ) from hu4]; ring
    _ ≤ (ε * u) * u ^ 7 := mul_le_mul_of_nonneg_right hεu (pow_nonneg hu _)
    _ = ε * (X : ℝ) := by rw [← show u ^ 8 = (X : ℝ) from hu8]; ring

end Conjectures.Cuts.Task80f2f72fecbf9edacaafd286_aux

open Conjectures.Cuts.Task80f2f72fecbf9edacaafd286_aux in
theorem Conjectures.Cuts.Task80f2f72fecbf9edacaafd286 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∑ x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) with ¬(Nat.Prime ((6 : ℕ) * x6 - (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 + (1 : ℕ))), ArithmeticFunction.vonMangoldt ((6 : ℕ) * x6 - (1 : ℕ)) * ArithmeticFunction.vonMangoldt ((6 : ℕ) * x6 + (1 : ℕ)) + ∑ x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) with ¬(Nat.Prime ((6 : ℕ) * x6 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 + (5 : ℕ))), ArithmeticFunction.vonMangoldt ((6 : ℕ) * x6 + (1 : ℕ)) * ArithmeticFunction.vonMangoldt ((6 : ℕ) * x6 + (5 : ℕ)) ≤ x1 * ↑x4) := by
  intro ε hε
  obtain ⟨X1, h1⟩ := pair_bound
    (fun k => 6 * k - 1) (fun k => 6 * k + 1)
    (fun m => (m + 1) / 6) (fun m => (m - 1) / 6)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k => by omega) (fun k => by omega)
    (ε / 2) (half_pos hε)
  obtain ⟨X2, h2⟩ := pair_bound
    (fun k => 6 * k + 1) (fun k => 6 * k + 5)
    (fun m => (m - 1) / 6) (fun m => (m - 5) / 6)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k => by omega) (fun k => by omega)
    (ε / 2) (half_pos hε)
  refine ⟨max X1 X2, fun X hX => ?_⟩
  have hb1 := h1 X (le_trans (le_max_left X1 X2) hX)
  have hb2 := h2 X (le_trans (le_max_right X1 X2) hX)
  linarith
