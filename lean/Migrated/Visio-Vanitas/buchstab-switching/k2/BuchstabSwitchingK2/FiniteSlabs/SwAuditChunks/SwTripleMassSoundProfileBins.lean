import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundArith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

/-- Abel summation on the consecutive high bins of a profile.  The returned
    error uses the same integer total variation and rounding as the evaluator. -/
theorem profileHighBins_abel_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a b : ℕ} (hfsi : 0 < fsi) (ha : 19 * fsi < a) (hab : a ≤ b)
    (hsmall : 16 * b ≤ (2 * fsi) * 2 ^ 64)
    (w amt : ℕ → ℕ)
    (hamt : ∀ j ∈ Finset.Icc a b, binLogMass j * ((w j : ℝ) / (S18N : ℝ))
      ≤ (amt j : ℝ) / (S18N : ℝ)) :
    ∑ j ∈ Finset.Icc a b, binPrimeMass fsi j * ((w j : ℝ) / (S18N : ℝ)) ≤
      (((∑ j ∈ Finset.Icc a b, amt j) +
        mulHiN ((∑ j ∈ Finset.Ico a b, absDiffN (w j) (w (j + 1))) + w b)
          (abelDeltaHi18 ⟨(a - 1 : ℤ), fsi⟩ ⟨(b : ℤ), fsi⟩) : ℕ) : ℝ) / (S18N : ℝ) := by
  have hS := S18N_real_pos
  have ha2 : 2 ≤ a := by omega
  let v (j : ℕ) : ℝ := (w j : ℝ) / (S18N : ℝ)
  have hv (j : ℕ) : 0 ≤ v j := div_nonneg (Nat.cast_nonneg _) hS.le
  have habR := abel_sum_tv_le hGRH hfsi ha hab v
  let tv := (∑ j ∈ Finset.Ico a b, absDiffN (w j) (w (j + 1))) + w b
  have htv : |v b| + ∑ j ∈ Finset.Ico a b, |v j - v (j + 1)| = (tv : ℝ) / (S18N : ℝ) := by
    simp only [abs_of_nonneg (hv b), v, absDiffN_eq, tv, Nat.cast_add, Nat.cast_sum,
      add_div, Finset.sum_div]
    exact add_comm _ _
  rw [htv] at habR
  have huP : (⟨(a - 1 : ℤ), fsi⟩ : RatQ).isPos = true :=
    RatQ.isPos_iff.mpr ⟨by dsimp only; omega, hfsi⟩
  have hvP : (⟨(b : ℤ), fsi⟩ : RatQ).isPos = true :=
    RatQ.isPos_iff.mpr ⟨by dsimp only; omega, hfsi⟩
  have hd := abelDeltaHi18_sound huP hvP (by simpa only [Int.toNat_natCast] using hsmall)
  have huV : (⟨(a - 1 : ℤ), fsi⟩ : RatQ).val = ((a - 1 : ℕ) : ℝ) / (fsi : ℝ) := by
    unfold RatQ.val
    dsimp only
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [huV] at hd
  have herr := habR.trans ((mul_le_mul_of_nonneg_left hd (div_nonneg (Nat.cast_nonneg tv) hS.le)).trans
    (exact_le_mulHiN tv _))
  have hprime : (∑ j ∈ Finset.Icc a b, binPrimeMass fsi j * v j) ≤
      ∑ j ∈ Finset.Icc a b, binVonMangoldtMass fsi j * v j :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (binPrimeMass_le_binVonMangoldtMass (ha2.trans (Finset.mem_Icc.mp hj).1)) (hv j)
  have hlog := Finset.sum_le_sum hamt
  have hsplit : (∑ j ∈ Finset.Icc a b, binVonMangoldtMass fsi j * v j) =
      (∑ j ∈ Finset.Icc a b, binLogMass j * v j) +
      ∑ j ∈ Finset.Icc a b, v j * (binVonMangoldtMass fsi j - binLogMass j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit] at hprime
  exact hprime.trans ((add_le_add hlog herr).trans_eq (by
    simp only [tv, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]))

/-- Extra reciprocal factor on a special bin, including the evaluator's fallback branch. -/
theorem profileSpecialFactor_le (w x : ℕ) {q : ℝ} (hq : 3 ≤ q)
    (hinv : 1 / q ≤ (x : ℝ) / (S18N : ℝ)) :
    ((w : ℝ) / (S18N : ℝ)) / (q - 2) ≤
      ((if 2 * x < S18N then divHiN (mulHiN w x) (S18N - 2 * x) else w : ℕ) : ℝ) /
        (S18N : ℝ) := by
  have hS := S18N_real_pos
  have hw : 0 ≤ (w : ℝ) / (S18N : ℝ) := div_nonneg (Nat.cast_nonneg _) hS.le
  have hx : 0 ≤ (x : ℝ) / (S18N : ℝ) := div_nonneg (Nat.cast_nonneg _) hS.le
  have hq0 : 0 < q := by linarith
  have hdq : 0 < q - 2 := by linarith
  split_ifs with h
  · have hc : (2 : ℝ) * x < (S18N : ℝ) := by exact_mod_cast h
    have hd : 0 < 1 - 2 * ((x : ℝ) / (S18N : ℝ)) := by
      rw [← mul_div_assoc]; exact sub_pos.mpr ((div_lt_one hS).2 hc)
    have hfrac : 1 / (q - 2) ≤ ((x : ℝ) / (S18N : ℝ)) /
        (1 - 2 * ((x : ℝ) / (S18N : ℝ))) := by
      rw [div_le_div_iff₀ hdq hd]
      linarith only [(div_le_iff₀ hq0).1 hinv]
    calc
      _ = ((w : ℝ) / (S18N : ℝ)) * (1 / (q - 2)) := by ring
      _ ≤ ((w : ℝ) / (S18N : ℝ)) *
          (((x : ℝ) / (S18N : ℝ)) / (1 - 2 * ((x : ℝ) / (S18N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hfrac hw
      _ = (((w : ℝ) / (S18N : ℝ)) * ((x : ℝ) / (S18N : ℝ))) /
          (1 - 2 * ((x : ℝ) / (S18N : ℝ))) := by ring
      _ ≤ _ := divHiN_sound (mul_nonneg hw hx) (Nat.sub_pos_of_lt h) (exact_le_mulHiN w x) (by
        rw [Nat.cast_sub h.le, sub_div, div_self hS.ne']
        push_cast
        rw [mul_div_assoc])
  · exact div_le_self hw (by linarith)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
