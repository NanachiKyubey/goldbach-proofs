import Goldbach.Linnik5Defs
import Goldbach.LinnikAssemblyAuxExpansion

/-!
# Module 5H, part 4: the signed-count expansion for five powers

At every target `n ≤ N` the Mangoldt pair count splits as `gg + 2 fg + ff`
(`LinnikAssembly.mangoldtCount_split`, reused from K = 4). The signed centered convolution is
`ℓ⁵` times the circle integral of `F² z² cubic(z) e(-Nα)`, by
`ℓ⁵ z² cubic(z) = G⁵ - c ℓ² G³` and the K = 4 inversion `LinnikAssembly.integral_sq_G_pow`
at `j = 5, 3`. The coefficients of `F²` are real, so the real projection is harmless.
-/

namespace Goldbach

open Finset MeasureTheory Linnik Linnik5

namespace Lk5H

/-- The exact complex identity for the signed centered convolution with five powers. -/
lemma centered5_identity (X : ℕ) (hl : 0 < ell (Y X)) :
    ((ell (Y X) : ℕ) : ℂ) ^ 5 * centeredIntegral5 X =
      (∑ t : Fin 5 → Fin (ell (Y X)), addCount (f X) (f X) (Y X) (Y X - powSum t)) -
      (coeff3 : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ 2 *
        (∑ t : Fin 3 → Fin (ell (Y X)), addCount (f X) (f X) (Y X) (Y X - powSum t)) := by
  have hl' : ((ell (Y X) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hpt : ∀ α : ℝ, ((ell (Y X) : ℕ) : ℂ) ^ 5 *
      (F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * cubic (zMean (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α)) =
      expSum (f X) (Y X) α ^ 2 * G (ell (Y X)) α ^ 5 * e (-((Y X : ℕ) : ℝ) * α) -
      (coeff3 : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ 2 *
        (expSum (f X) (Y X) α ^ 2 * G (ell (Y X)) α ^ 3 * e (-((Y X : ℕ) : ℝ) * α)) := by
    intro α
    unfold zMean cubic F
    field_simp
  rw [centeredIntegral5, ← integral_const_mul]
  simp only [hpt]
  rw [integral_sub, integral_const_mul, LinnikAssembly.integral_sq_G_pow,
    LinnikAssembly.integral_sq_G_pow]
  · exact LinnikAssembly.integrable_haar (LinnikAssembly.continuous_piece X _ 5)
  · exact LinnikAssembly.integrable_haar
      (continuous_const.mul (LinnikAssembly.continuous_piece X _ 3))

end Lk5H

/-- The signed count `T = R₅ - c ℓ² R₃`, its expansion and the exact complex identity. -/
theorem lk5_expansion_of : lk5_expansion := by
  intro X hl
  dsimp only
  have hcomplex : ((signed5 (ell (Y X)) (pieceCount (f X) (f X) (Y X)) : ℝ) : ℂ) =
      ((ell (Y X) : ℕ) : ℂ) ^ 5 * centeredIntegral5 X := by
    rw [Lk5H.centered5_identity X hl]
    unfold signed5
    push_cast
    rw [LinnikAssembly.pieceCount_ff_cast, LinnikAssembly.pieceCount_ff_cast]
  have hff : signed5 (ell (Y X)) (pieceCount (f X) (f X) (Y X)) =
      ((ell (Y X) : ℕ) : ℝ) ^ 5 * centered5 X := by
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    rw [hre, show ((ell (Y X) : ℕ) : ℂ) ^ 5 = ((((ell (Y X) : ℕ) : ℝ) ^ 5 : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
    rfl
  refine ⟨?_, ?_, hcomplex⟩
  · unfold signed5
    have h3 : 0 ≤ mangoldtCount (Y X) 3 :=
      sum_nonneg fun t _ => LinnikAssembly.goldbachR_nonneg _
    have hc : (0 : ℝ) ≤ coeff3 := by norm_num [coeff3]
    nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg ((ell (Y X) : ℕ) : ℝ))) h3]
  · rw [← hff]
    unfold signed5
    rw [LinnikAssembly.mangoldtCount_split X (Y X) 5, LinnikAssembly.mangoldtCount_split X (Y X) 3]
    ring

end Goldbach
