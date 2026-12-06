import GRHCharacterSum

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction
open scoped BigOperators Classical

/-- Actual von Mangoldt mass in a residue class in the integer interval `(L,U]`. -/
noncomputable def mellinAPMangoldtInterval (q a L U : ℕ) : ℝ :=
  ∑ n ∈ (Ioc L U).filter (fun n => n ≡ a [MOD q]), vonMangoldt n

/-- The von Mangoldt sum twisted by a Dirichlet character over `(L,U]`. -/
noncomputable def mellinCharacterMangoldtInterval {q : ℕ} (χ : DirichletCharacter ℂ q)
    (L U : ℕ) : ℂ :=
  ∑ n ∈ Ioc L U, ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)

theorem mellin_primitive_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem mellin_primitive_apply_of_coprime {q n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : n.Coprime q) : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
  have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hn)
  push_cast at h
  exact h

/-- A nonzero difference between the original and primitive weighted coefficients
can occur only at a power of a prime dividing the original modulus. -/
theorem mellin_primitive_coefficient_support {q n : ℕ} (χ : DirichletCharacter ℂ q)
    (hdiff : ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) ≠
      ((vonMangoldt n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ∣ q ∧ n = p ^ k := by
  have hnq : ¬n.Coprime q := fun h => hdiff (by rw [mellin_primitive_apply_of_coprime χ h])
  have hv : vonMangoldt n ≠ 0 := fun h => hdiff (by simp [h])
  have hpp : IsPrimePow n := by
    by_contra h
    exact hv (vonMangoldt_eq_zero_iff.mpr h)
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  refine ⟨p, k, hp, hk, ?_, rfl⟩
  by_contra h
  exact hnq ((hp.coprime_iff_not_dvd.mpr h).pow_left k)

/-- Inducing a character costs at most the Mangoldt mass of nonunits up to the
upper endpoint, with no dependence on the lower endpoint. -/
theorem mellin_character_interval_primitive_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (L U : ℕ) :
    ‖mellinCharacterMangoldtInterval χ L U - mellinCharacterMangoldtInterval χ.primitiveCharacter L U‖ ≤
      (Nat.log 2 U : ℝ) * Real.log q := by
  let F (n : ℕ) := ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) -
    ((vonMangoldt n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
  let W := (Ioc L U).filter fun n => ¬n.Coprime q
  have diff : mellinCharacterMangoldtInterval χ L U -
      mellinCharacterMangoldtInterval χ.primitiveCharacter L U = ∑ n ∈ W, F n := by
    simp only [mellinCharacterMangoldtInterval, ← sum_sub_distrib, W, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Coprime q
    · simp [F, hn, mellin_primitive_apply_of_coprime χ hn]
    · simp [F, hn]
  have sub : W ⊆ (Icc 1 U).filter fun n => ¬n.Coprime q := by
    intro n hn
    obtain ⟨hi, hc⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hu⟩, hc⟩
  rw [diff]
  calc
    _ ≤ ∑ n ∈ W, ‖F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ W, vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      have hχ : χ (n : ZMod q) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact (mem_filter.mp hn).2
      dsimp only [F]
      rw [hχ, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
    _ ≤ ∑ n ∈ (Icc 1 U).filter (fun n => ¬n.Coprime q), vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := GlobalTheory.MangoldtSeries.sum_not_coprime_le q U (NeZero.ne q)

/-- Character orthogonality on an arbitrary finite integer interval. -/
theorem mellin_ap_mangoldt_interval_orth {q a L U : ℕ} [NeZero q] (ha : a.Coprime q) :
    (((q.totient : ℝ) * mellinAPMangoldtInterval q a L U : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * mellinCharacterMangoldtInterval χ L U := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  simp_rw [mellinCharacterMangoldtInterval, mul_sum]
  rw [sum_comm]
  unfold mellinAPMangoldtInterval
  rw [sum_filter, mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  have hfactor : ∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * (((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ((vonMangoldt n : ℝ) : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) := by
    rw [mul_sum]
    exact sum_congr rfl fun χ _ => by ring
  rw [hfactor, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod q)]
  by_cases hn : n ≡ a [MOD q]
  · have h : (a : ZMod q) = n := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn.symm
    rw [if_pos hn, if_pos h]
    push_cast
    ring
  · have h : (a : ZMod q) ≠ n := fun h => hn ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm
    rw [if_neg hn, if_neg h]
    simp

theorem mellin_ap_centered_interval_orth {q a L U : ℕ} [NeZero q] (ha : a.Coprime q) (m : ℝ) :
    ((((q.totient : ℝ) * mellinAPMangoldtInterval q a L U - m : ℝ)) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) *
        (mellinCharacterMangoldtInterval χ L U - if χ = 1 then (m : ℂ) else 0) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hi : IsUnit (a : ZMod q)⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu)
  have principal : ∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * (if χ = 1 then (m : ℂ) else 0) = (m : ℂ) := by
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _), MulChar.one_apply hi, one_mul]
  simp_rw [mul_sub, sum_sub_distrib]
  rw [Complex.ofReal_sub, mellin_ap_mangoldt_interval_orth ha, principal]

theorem mellin_character_interval_error_le_log {q L U X : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hU : U ≤ 2 * X) (hX : 0 < X) :
    ‖mellinCharacterMangoldtInterval χ L U - mellinCharacterMangoldtInterval χ.primitiveCharacter L U‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ)) := by
  have hpow : 2 ^ (Nat.log 2 U) ≤ 2 * X := calc
    _ ≤ 2 ^ (Nat.log 2 (2 * X)) := Nat.pow_le_pow_right (by decide) (Nat.log_mono_right hU)
    _ ≤ _ := Nat.pow_log_le_self 2 (by omega)
  have hpow' : (2 : ℝ) ^ (Nat.log 2 U) ≤ 2 * (X : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log (2 * (X : ℝ)) := by
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num) _) hpow'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (Nat.log 2 U : ℝ) * Real.log q := mellin_character_interval_primitive_error χ L U
    _ ≤ (Real.log (2 * (X : ℝ)) / Real.log 2) * Real.log q :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hl2).mpr hlog) (Real.log_natCast_nonneg q)
    _ = _ := by ring

/-- An error bound for the primitive character associated to each original
character transfers to actual Mangoldt mass in every reduced class. The common
main term `m` can be the integer length or the original real window length. -/
theorem mellin_ap_mangoldt_interval_bound_of_characters {q a L U X : ℕ} [NeZero q] {m E : ℝ}
    (ha : a.Coprime q) (_hLU : L ≤ U) (hU : U ≤ 2 * X) (hX : 0 < X)
    (hprim : ∀ χ : DirichletCharacter ℂ q,
      ‖mellinCharacterMangoldtInterval χ.primitiveCharacter L U -
        (if χ.primitiveCharacter = 1 then (m : ℂ) else 0)‖ ≤ E) :
    |mellinAPMangoldtInterval q a L U - m / (q.totient : ℝ)| ≤
      E + (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ)) := by
  let B := (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ))
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hchar (χ : DirichletCharacter ℂ q) :
      ‖mellinCharacterMangoldtInterval χ L U - (if χ = 1 then (m : ℂ) else 0)‖ ≤ E + B := by
    let S := mellinCharacterMangoldtInterval χ L U
    let R := mellinCharacterMangoldtInterval χ.primitiveCharacter L U
    let M := if χ = 1 then (m : ℂ) else 0
    have hprimitive : ‖R - M‖ ≤ E := by
      simpa only [R, M, mellin_primitive_eq_one_iff χ] using hprim χ
    have hd : ‖S - R‖ ≤ B := mellin_character_interval_error_le_log χ hU hX
    change ‖S - M‖ ≤ E + B
    calc
      _ = ‖(S - R) + (R - M)‖ := by congr 1; abel
      _ ≤ ‖S - R‖ + ‖R - M‖ := norm_add_le _ _
      _ ≤ B + E := add_le_add hd hprimitive
      _ = _ := add_comm B E
  have normBound : |(q.totient : ℝ) * mellinAPMangoldtInterval q a L U - m| ≤ (q.totient : ℝ) * (E + B) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, mellin_ap_centered_interval_orth ha]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => E + B) ?_).trans_eq ?_)
    · intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hchar χ)
    · rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have scaled : (q.totient : ℝ) * (mellinAPMangoldtInterval q a L U - m / (q.totient : ℝ)) =
      (q.totient : ℝ) * mellinAPMangoldtInterval q a L U - m := by field_simp
  rw [← scaled, abs_mul, abs_of_pos hφ] at normBound
  exact (mul_le_mul_iff_right₀ hφ).mp normBound

theorem mellin_ap_mangoldt_interval_lower_of_characters {q a L U X : ℕ} [NeZero q] {m E : ℝ}
    (ha : a.Coprime q) (hLU : L ≤ U) (hU : U ≤ 2 * X) (hX : 0 < X)
    (hprim : ∀ χ : DirichletCharacter ℂ q,
      ‖mellinCharacterMangoldtInterval χ.primitiveCharacter L U -
        (if χ.primitiveCharacter = 1 then (m : ℂ) else 0)‖ ≤ E) :
    m / (q.totient : ℝ) - E - (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ)) ≤
      mellinAPMangoldtInterval q a L U := by
  have h := (neg_le_abs _).trans (mellin_ap_mangoldt_interval_bound_of_characters ha hLU hU hX hprim)
  linarith only [h]

theorem mellin_ap_mangoldt_interval_bound {q a L U X : ℕ} [NeZero q] {m E : ℝ}
    (ha : a.Coprime q) (hLU : L ≤ U) (hU : U ≤ 2 * X) (hX : 0 < X)
    (hprim : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), d ∣ q → χ.IsPrimitive →
      ‖mellinCharacterMangoldtInterval χ L U - (if χ = 1 then (m : ℂ) else 0)‖ ≤ E) :
    |mellinAPMangoldtInterval q a L U - m / (q.totient : ℝ)| ≤
      E + (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ)) := by
  apply mellin_ap_mangoldt_interval_bound_of_characters ha hLU hU hX
  intro χ
  let hzero : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := @hprim χ.conductor hzero χ.primitiveCharacter χ.conductor_dvd_level
    χ.primitiveCharacter_isPrimitive
  by_cases hχ : χ.primitiveCharacter = 1
  · simpa only [if_pos hχ] using h
  · simpa only [if_neg hχ] using h

theorem mellin_ap_mangoldt_interval_lower {q a L U X : ℕ} [NeZero q] {m E : ℝ}
    (ha : a.Coprime q) (hLU : L ≤ U) (hU : U ≤ 2 * X) (hX : 0 < X)
    (hprim : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), d ∣ q → χ.IsPrimitive →
      ‖mellinCharacterMangoldtInterval χ L U - (if χ = 1 then (m : ℂ) else 0)‖ ≤ E) :
    m / (q.totient : ℝ) - E - (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * (X : ℝ)) ≤
      mellinAPMangoldtInterval q a L U := by
  have h := (neg_le_abs _).trans (mellin_ap_mangoldt_interval_bound ha hLU hU hX hprim)
  linarith only [h]

end GoldbachBridge.GRHTransfer
