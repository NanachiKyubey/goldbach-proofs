import Goldbach.SemiprimeArithmetic
import Goldbach.SemiprimePrimePrefix

/-! Class means through the semiprime model cutoff. -/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section

private lemma class_error_of_twists {X d b : ℕ} [NeZero d] {γ : ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hunit : ∀ j, spWeight X γ j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ srI X, spWeightC X γ j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (spWeightC X γ) (X / 4) (X / 2) d b - (spMass X γ : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ srI X, spWeightC X γ j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) = (d.totient : ℂ) * classSum (spWeightC X γ) (X / 4) (X / 2) d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (srI X).filter (fun j => j ≡ b [MOD d]), spWeightC X γ j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (spWeightC X γ j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) * spWeightC X γ j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (spMass X γ : ℂ) := by
      unfold S spMass
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : spWeight X γ j = 0
      · simp [spWeightC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((spMass X γ : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (spWeightC X γ) (X / 4) (X / 2) d b -
        (spMass X γ : ℂ) * dens d b) =
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ := by
      rw [mul_sub, ← hclass, ← hTone, ← sum_erase_add univ T (mem_univ 1), add_sub_cancel_right]
    have hcard : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hnorm : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ‖ ≤ (d.totient : ℝ) * E := by
      calc
        _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), E := by
          apply (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
          change ‖χ ((b : ZMod d)⁻¹) * S χ‖ ≤ E
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (htwist χ (mem_erase.mp hχ).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          rw [← hcard]
          exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    rw [← herr, norm_mul, Complex.norm_natCast] at hnorm
    exact le_of_mul_le_mul_left hnorm hφ
  · rw [dens, if_neg hb, mul_zero, sub_zero, classSum]
    have hz : (∑ j ∈ (Ioc (X / 4) (X / 2)).filter (fun j => j ≡ b [MOD d]),
        spWeightC X γ j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : spWeight X γ j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [spWeightC, hj₀]
    rwa [hz, norm_zero]

private lemma prefix_difference {lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℂ) :
    (∑ q ∈ (Ioc lo hi).filter Nat.Prime, f q) =
      (∑ q ∈ (Icc 1 hi).filter Nat.Prime, f q) - (∑ q ∈ (Icc 1 lo).filter Nat.Prime, f q) := by
  have hset : (Icc 1 hi).filter Nat.Prime \ (Icc 1 lo).filter Nat.Prime = (Ioc lo hi).filter Nat.Prime := by
    ext q
    simp only [mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    by_cases hq : q.Prime
    · have := hq.pos
      simp only [hq, and_true]
      omega
    · simp [hq]
  rw [← sum_sdiff_eq_sub (filter_subset_filter _ (Icc_subset_Icc_right hle)), hset]

private lemma interval_twist {X s d : ℕ} {γ C : ℝ} (hC : 0 ≤ C) (hs : s ∈ spShort X γ)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y ≤ 4 * X, ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)‖ ≤
      C * Real.sqrt y * L X ^ 2) :
    ‖∑ q ∈ spSlice X s, (Real.log q : ℂ) * χ (q : ZMod d)‖ ≤
      2 * C * Real.sqrt (x X / (semiprimeZ γ X : ℝ)) * L X ^ 2 := by
  obtain ⟨hsp, hsZ, hslo⟩ := mem_short.mp hs
  have hZ : (0 : ℝ) < semiprimeZ γ X := Nat.cast_pos.mpr (by omega)
  have hpoint (y : ℕ) (hy : y ≤ X / 2 / s) :
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)‖ ≤
        C * Real.sqrt (x X / (semiprimeZ γ X : ℝ)) * L X ^ 2 := by
    have hyX := hy.trans ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    have hmul := ((Nat.le_div_iff_mul_le hsp.pos).mp hy).trans (Nat.div_le_self X 2)
    have hyZ : (y : ℝ) ≤ x X / (semiprimeZ γ X : ℝ) := (le_div_iff₀ hZ).mpr (by
      unfold x
      exact_mod_cast (Nat.mul_le_mul_left y hsZ).trans hmul)
    exact (hprefix y (by omega)).trans (by gcongr)
  have hends : X / 4 / s ≤ X / 2 / s := Nat.div_le_div_right (by omega)
  rw [spSlice, prefix_difference hends]
  exact (norm_sub_le _ _).trans
    ((add_le_add (hpoint _ le_rfl) (hpoint _ hends)).trans_eq (by ring))

private lemma total_twist {X d : ℕ} {γ C : ℝ} (hX : 3 ≤ X) (hγ : 0 ≤ γ) (hC : 0 < C)
    (hZsq : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y ≤ 4 * X, ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)‖ ≤
      C * Real.sqrt y * L X ^ 2) :
    ‖∑ k ∈ srI X, spWeightC X γ k * χ (k : ZMod d)‖ ≤
      4 * C * x X ^ ((1 + γ) / 2) * L X ^ 3 := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let Z := semiprimeZ γ X
  have hZ : 0 < (Z : ℝ) := Nat.cast_pos.mpr (z_pos (by omega) hγ)
  have hZ1 : 1 ≤ (Z : ℝ) := Nat.one_le_cast.mpr (z_pos (by omega) hγ)
  have hL : 0 ≤ L X := zero_le_one.trans (SieveRangePieces.one_le_L hX)
  have hshort : (spShort X γ).card ≤ Z := by
    exact (card_le_card (filter_subset _ _)).trans_eq (by simp [Nat.card_Ico, Z]; omega)
  have hpoint (s : ℕ) (hs : s ∈ spShort X γ) :
      ‖(Real.log s : ℂ) * ∑ q ∈ spSlice X s, (Real.log q : ℂ) * χ ((s * q : ℕ) : ZMod d)‖ ≤
        2 * C * Real.sqrt (x X / (Z : ℝ)) * L X ^ 3 := by
    have hmul : (∑ q ∈ spSlice X s, (Real.log q : ℂ) * χ ((s * q : ℕ) : ZMod d)) =
        χ (s : ZMod d) * ∑ q ∈ spSlice X s, (Real.log q : ℂ) * χ (q : ZMod d) := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by rw [Nat.cast_mul, map_mul]; ring
    have hsX : (s : ℝ) ≤ x X := by
      have hs' : (s : ℝ) ≤ 2 * (Z : ℝ) := by exact_mod_cast (mem_short.mp hs).2.2.le
      change 16 * (Z : ℝ) ^ 2 ≤ x X at hZsq
      nlinarith only [hs', hZsq, hZ1, mul_nonneg hZ.le (sub_nonneg.mpr hZ1)]
    have hlog := (Real.log_le_log (Nat.cast_pos.mpr (mem_short.mp hs).1.pos) hsX).trans
      (SieveRangePieces.log_x_le_L hX)
    rw [hmul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    calc
      _ ≤ L X * (1 * (2 * C * Real.sqrt (x X / (Z : ℝ)) * L X ^ 2)) :=
        mul_le_mul hlog (mul_le_mul (χ.norm_le_one _) (interval_twist hC.le hs χ hprefix)
          (norm_nonneg _) zero_le_one) (by positivity) hL
      _ = _ := by ring
  have hroot : (Z : ℝ) * Real.sqrt (x X / (Z : ℝ)) = Real.sqrt (x X * (Z : ℝ)) := by
    rw [Real.sqrt_div hx.le, Real.sqrt_mul hx.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hZ)]
    exact (Real.sq_sqrt hZ.le).symm
  have hscale : Real.sqrt (x X * (Z : ℝ)) ≤ 2 * x X ^ ((1 + γ) / 2) := calc
    _ ≤ Real.sqrt (2 * (x X * x X ^ γ)) := by
      apply Real.sqrt_le_sqrt
      have h := mul_le_mul_of_nonneg_left (z_bounds (X := X) (by omega) hγ).2 hx.le
      simpa only [Z, mul_left_comm (x X) 2] using h
    _ = Real.sqrt 2 * x X ^ ((1 + γ) / 2) := by
      have hpower : x X * x X ^ γ = x X ^ (1 + γ) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hx 1 γ).symm
      rw [hpower, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_eq_rpow (x X ^ (1 + γ)), ← Real.rpow_mul hx.le]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)
  rw [sum_weight_mul]
  calc
    _ ≤ ∑ s ∈ spShort X γ, 2 * C * Real.sqrt (x X / (Z : ℝ)) * L X ^ 3 :=
      (norm_sum_le _ _).trans (sum_le_sum hpoint)
    _ ≤ (Z : ℝ) * (2 * C * Real.sqrt (x X / (Z : ℝ)) * L X ^ 3) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hshort) (by positivity)
    _ = 2 * C * L X ^ 3 * Real.sqrt (x X * (Z : ℝ)) := by rw [← hroot]; ring
    _ ≤ 2 * C * L X ^ 3 * (2 * x X ^ ((1 + γ) / 2)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem class_means (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁,
      ∀ d b : ℕ, 1 ≤ d → d ≤ spCutoff X p →
        ‖classSum (spWeightC X p.γ) (X / 4) (X / 2) d b - (spMass X p.γ : ℂ) * dens d b‖ ≤
          C * x X ^ ((1 + p.γ) / 2) * L X ^ 3 := by
  obtain ⟨C, hC, hprefix⟩ := weighted_prime_prefix H
  obtain ⟨X₁, hX₁, hZ⟩ := eventually_z_square p
  refine ⟨4 * C, by positivity, X₁, hX₁, ?_⟩
  intro X hX d b hd hdR
  have hX3 := hX₁.trans hX
  have hX1 : 1 ≤ X := by omega
  have hdX : d ≤ X := hdR.trans (Nat.cast_le.mp ((cutoff_le_quarter hX1 p).trans (by
    calc
      _ ≤ x X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX1) (by norm_num)
      _ = _ := Real.rpow_one _)))
  have hdZ := hdR.trans_lt (cutoff_lt_z (by omega) p)
  have : NeZero d := ⟨by omega⟩
  have hL := zero_le_one.trans (SieveRangePieces.one_le_L hX3)
  refine class_error_of_twists (E := 4 * C * x X ^ ((1 + p.γ) / 2) * L X ^ 3)
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg X) _)) (pow_nonneg hL 3))
    (fun _ hk => weight_support_coprime hd hdZ (hZ X hX) hk) (fun χ hχ => ?_)
  exact total_twist hX3 p.γ_pos.le hC (hZ X hX) χ fun y hy => by
    simpa only [hχ, if_false, sub_zero] using hprefix X hX3 d hdX χ y hy

end

end Goldbach.Semiprime

