import Mathlib

namespace Refute6b65

private lemma card_le (n : ℕ) :
    {x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
      n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card ≤ n + 1 :=
  le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)

private lemma log_sq_bound (N : ℕ) (hN : (160000 : ℝ) ≤ (N : ℝ)) :
    16 * (1 + Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  set u : ℝ := (N : ℝ) ^ (1 / 4 : ℝ) with hu_def
  have hu1 : (1 : ℝ) ≤ u := by rw [hu_def]; exact Real.one_le_rpow hN1 (by norm_num)
  have hupos : (0 : ℝ) < u := by linarith
  have hu4 : u ^ (4 : ℕ) = (N : ℝ) := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hlog : Real.log (N : ℝ) = 4 * Real.log u := by
    have h1 : Real.log u = (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      rw [hu_def]; exact Real.log_rpow hNpos _
    linarith
  have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  have h3 : 1 + Real.log (N : ℝ) ≤ 5 * u := by linarith
  have hnonneg : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg hN1; linarith
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by
    have h4 : (160000 : ℝ) ≤ u ^ (4 : ℕ) := by rw [hu4]; exact hN
    have h5 : u ^ (4 : ℕ) = u ^ 2 * u ^ 2 := by ring
    nlinarith [sq_nonneg u]
  have hsq : (1 + Real.log (N : ℝ)) ^ 2 ≤ (5 * u) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * u - (1 + Real.log (N : ℝ)))
      (by linarith : (0 : ℝ) ≤ 5 * u + (1 + Real.log (N : ℝ)))]
  have h6 : 16 * (1 + Real.log (N : ℝ)) ^ 2 ≤ 400 * u ^ 2 := by nlinarith
  have h7 : 400 * u ^ 2 ≤ u ^ (4 : ℕ) := by
    have : u ^ (4 : ℕ) = u ^ 2 * u ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
    linarith
  linarith

/-- For a large `N`, the cut's own sum over the window `Icc 0 N` is at least `P ^ 3 / 64`,
where `P = N / (1 + log N) ^ 2` is the cut's prediction: every even `n ≤ P / 4` has at most
`n + 1 ≤ P / 2` Goldbach-type representations, hence contributes at least `(P / 2) ^ 2`. -/
private lemma main_lower (N : ℕ) (hN : (160000 : ℝ) ≤ (N : ℝ)) :
    ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 / 64 ≤
      ∑ x11 ∈ (Finset.Icc (0 : ℕ) N).filter Even,
        ((↑{x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧
            x11 ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * x11}.card : ℝ) -
          (N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL1 : (1 : ℝ) ≤ L := by
    have := Real.log_nonneg hN1; linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hN16 : 16 * L ^ 2 ≤ (N : ℝ) := log_sq_bound N hN
  set P : ℝ := (N : ℝ) / L ^ 2
  have hPpos : (0 : ℝ) < P := div_pos hNpos (by positivity)
  have hP16 : (16 : ℝ) ≤ P := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hPleN : P ≤ (N : ℝ) := div_le_self hNpos.le hL2
  set m : ℕ := ⌊P / 8⌋₊
  have hm_le : (m : ℝ) ≤ P / 8 := Nat.floor_le (by positivity)
  have hm_gt : P / 8 - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (P / 8); linarith
  have hm_ge : P / 16 ≤ (m : ℝ) := by linarith
  have hm1 : P / 16 ≤ (m : ℝ) + 1 := le_trans hm_ge (by linarith)
  set T : Finset ℕ := (Finset.range (m + 1)).image (fun i => 2 * i)
  have hTcard : T.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hTsub : T ⊆ (Finset.Icc (0 : ℕ) N).filter Even := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, ?_⟩, even_iff_two_dvd.mpr ⟨i, rfl⟩⟩
    have h1 : ((2 * i : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ 2 * m)
    have h2 : (2 : ℝ) * (m : ℝ) ≤ P / 4 := by linarith
    have h2' : P / 4 ≤ P := by linarith
    have h3 : ((2 * i : ℕ) : ℝ) ≤ (N : ℝ) := le_trans h1 (le_trans h2 (le_trans h2' hPleN))
    exact_mod_cast h3
  have hterm : ∀ n ∈ T,
      (P / 2) ^ 2 ≤
        ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
            n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have hc0 : {x12 ∈ Finset.range (2 * i + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (2 * i - x12) ∧
        2 * i ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * (2 * i)}.card ≤ 2 * i + 1 := card_le (2 * i)
    set c : ℝ := (↑{x12 ∈ Finset.range (2 * i + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (2 * i - x12) ∧
        2 * i ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * (2 * i)}.card : ℝ) with hc_def
    have hc : c ≤ (2 * i : ℝ) + 1 := by rw [hc_def]; exact_mod_cast hc0
    have h1 : (2 * i : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ 2 * m)
    have hle : c ≤ P / 2 := by linarith
    have hd1 : c - P + P / 2 ≤ 0 := by linarith
    have hd2 : c - P - P / 2 ≤ 0 := by linarith
    have hprod : 0 ≤ (c - P + P / 2) * (c - P - P / 2) := mul_nonneg_of_nonpos_of_nonpos hd1 hd2
    have hrw : (c - P) ^ 2 - (P / 2) ^ 2 = (c - P + P / 2) * (c - P - P / 2) := by ring
    linarith
  have hsum1 : ∑ n ∈ T, (P / 2) ^ 2 ≤
      ∑ n ∈ T, ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
          n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 :=
    Finset.sum_le_sum (fun n hn => hterm n hn)
  have hsum2 : ∑ n ∈ T, ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
          n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 ≤
      ∑ n ∈ ((Finset.Icc (0 : ℕ) N).filter Even),
        ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
          n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun n _ _ => sq_nonneg _)
  have hsum3 : ∑ n ∈ T, (P / 2) ^ 2 = ((m : ℝ) + 1) * (P / 2) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hTcard]
    push_cast
    ring
  have hfinal : P / 16 * (P / 2) ^ 2 ≤
      ∑ n ∈ ((Finset.Icc (0 : ℕ) N).filter Even),
        ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
          n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 := by
    have hA : ((m : ℝ) + 1) * (P / 2) ^ 2 ≤
        ∑ n ∈ ((Finset.Icc (0 : ℕ) N).filter Even),
          ((↑{x12 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (n - x12) ∧
            n ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * n}.card : ℝ) - P) ^ 2 := by
      rw [← hsum3]; exact le_trans hsum1 hsum2
    exact le_trans (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)) hA
  have hconv : P ^ 3 / 64 = P / 16 * (P / 2) ^ 2 := by ring
  rw [hconv]
  exact hfinal

/-- **The cut premise `L-goldbach-cut-6b650d004146c91dc3e79d8a` is false.**

Take `x1 = 3` and `x2 = 1 / 120`.  Whatever constant `x4 > 0` and threshold `x5` are proposed,
put `N = max (max ⌈exp (64 x4 + 2)⌉₊ 160000) x5` and `x6 = x7 = N` (the hypotheses
`x5 ≤ x6`, `x7 ≤ x6` and `x6 ^ (7/120 + 1/120) ≤ x7` hold).  The window `Icc (x6 - x7) x6` is
then all of `Icc 0 N`, the prediction `N / (1 + log N) ^ 2` is evaluated at `N` even for the
small even `n`, and each of the `≈ N / (16 (1 + log N) ^ 2)` even `n ≤ N / (4 (1 + log N) ^ 2)`
has at most `n + 1 ≤ P / 2` representations, so the sum is at least `P ^ 3 / 64`, while the
claimed right-hand side is `x4 * P ^ 3 / (1 + log N) < P ^ 3 / 64` because
`1 + log N ≥ 64 x4 + 3`. -/
theorem not_task :
    ¬ (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x7 : ℝ) → ∑ x11 ∈ Finset.Icc (x6 - x7) x6 with Even x11, ((↑{x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x11 ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * x11}.card : ℝ) - (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x4 * (↑x7 : ℝ) * (↑x6 : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x1 + (4 : ℕ))) := by
  intro h
  obtain ⟨x4, hx4, x5, h⟩ := h 3 ((1 : ℝ) / 120) (by norm_num)
  set N : ℕ := max (max ⌈Real.exp (64 * x4 + 2)⌉₊ 160000) x5
  have hN1 : (160000 : ℕ) ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN2 : ⌈Real.exp (64 * x4 + 2)⌉₊ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN3 : x5 ≤ N := le_max_right _ _
  have hNreal : (160000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog : 64 * x4 + 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (64 * x4 + 2) ≤ (N : ℝ) := by
      calc Real.exp (64 * x4 + 2) ≤ (⌈Real.exp (64 * x4 + 2)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast hN2
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hpow : (N : ℝ) ^ ((7 / 120 : ℝ) + (1 / 120 : ℝ)) ≤ (N : ℝ) := by
    have hexp : (7 / 120 : ℝ) + (1 / 120 : ℝ) = (1 / 15 : ℝ) := by norm_num
    rw [hexp]
    calc (N : ℝ) ^ (1 / 15 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hbound := h N N hN3 (le_refl N) hpow
  have hbound' : ∑ x11 ∈ (Finset.Icc (0 : ℕ) N).filter Even,
      ((↑{x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧
          x11 ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * x11}.card : ℝ) -
        (N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
      x4 * (N : ℝ) * (N : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (7 : ℕ) := by
    simpa using hbound
  have hlow := main_lower N hNreal
  have hLpos : (0 : ℝ) < 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg hN1r; linarith
  have hPpos : (0 : ℝ) < (N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ) :=
    div_pos hNpos (by positivity)
  have hkey : x4 * ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 * 64 <
      ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 * (1 + Real.log (N : ℝ)) := by
    have h1 : x4 * 64 < 1 + Real.log (N : ℝ) := by linarith
    have h2 : x4 * ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 * 64 =
        (x4 * 64) * ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 := by ring
    have h3 : ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 * (1 + Real.log (N : ℝ)) =
        (1 + Real.log (N : ℝ)) * ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 := by ring
    rw [h2, h3]
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  have hrhs : x4 * (N : ℝ) * (N : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (7 : ℕ) =
      x4 * ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 /
        (1 + Real.log (N : ℝ)) := by
    field_simp [hLpos.ne']
  have hlt : x4 * (N : ℝ) * (N : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (7 : ℕ) <
      ((N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (2 : ℕ)) ^ 3 / 64 := by
    rw [hrhs, div_lt_div_iff₀ hLpos (by norm_num)]
    exact hkey
  linarith

end Refute6b65

open Refute6b65 in
theorem Conjectures.Cuts.Refute1badbeb1f244bfa23fa62690 : ¬ (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x7 : ℝ) → ∑ x11 ∈ Finset.Icc (x6 - x7) x6 with Even x11, ((↑{x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x11 ≤ (3 : ℕ) * x12 ∧ (3 : ℕ) * x12 ≤ (2 : ℕ) * x11}.card : ℝ) - (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x4 * (↑x7 : ℝ) * (↑x6 : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x1 + (4 : ℕ))) := by
  first
  | exact Refute6b65.main_lower
  | exact Refute6b65.not_task
  | exact Refute6b65.log_sq_bound
  | exact Refute6b65.card_le
