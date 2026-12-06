import Goldbach.LinnikAssemblyAuxCircle

/-!
# Module H, part 4: the signed-count expansion (1)–(2)

At every target `n ≤ N` the Mangoldt pair count splits as `gg + 2 fg + ff` (reflection
identifies the two mixed counts). The signed centered convolution is `ℓ⁴` times the circle
integral of `F² z² Q(z) e(-Nα)`, by `ℓ⁴ z² Q(z) = G⁴ - r ℓ G³ - b ℓ² G²` and circle
orthogonality. The coefficients of `F²` are real, so the real projection is harmless.
-/

namespace Goldbach

open Finset MeasureTheory Linnik

namespace LinnikAssembly

lemma addCount_as_Icc {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = ∑ j ∈ Icc 1 (n - 1), a j * b (n - j) := by
  unfold addCount
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

lemma addCount_comm {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = addCount b a N n := by
  rw [addCount_as_Icc hn, addCount_as_Icc hn]
  refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro j hj
    rw [mem_Icc] at hj
    have h : n - (n - j) = j := by omega
    rw [h, mul_comm]

lemma goldbachR_nonneg (n : ℕ) : 0 ≤ goldbachR n :=
  sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

/-- The pair count at a target `n ≤ N` in terms of the model `g` and the centered `f`. -/
lemma goldbachR_split (X : ℕ) {N n : ℕ} (hn : n ≤ N) :
    goldbachR n = (addCount (g X) (g X) N n).re + 2 * (addCount (f X) (g X) N n).re +
      (addCount (f X) (f X) N n).re := by
  have h1 : goldbachR n = (addCount vM vM N n).re := by
    unfold goldbachR
    rw [addCount_as_Icc hn, Exc.re_sum_vM_mul]
  have hsplit : addCount vM vM N n = addCount (g X) (g X) N n + addCount (f X) (g X) N n +
      addCount (g X) (f X) N n + addCount (f X) (f X) N n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  rw [addCount_comm hn (g X) (f X)] at hsplit
  rw [h1, hsplit]
  simp only [Complex.add_re]
  ring

lemma mangoldtCount_split (X N k : ℕ) :
    mangoldtCount N k = pieceCount (g X) (g X) N k + 2 * pieceCount (f X) (g X) N k +
      pieceCount (f X) (f X) N k := by
  unfold mangoldtCount pieceCount tuples
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => goldbachR_split X (Nat.sub_le N (powSum t))

lemma f_im (X m : ℕ) : (f X m).im = 0 := by
  simp [f, g, vM, model]

lemma addCount_real {a b : ℕ → ℂ} (ha : ∀ m, (a m).im = 0) (hb : ∀ m, (b m).im = 0)
    (N n : ℕ) : (((addCount a b N n).re : ℝ) : ℂ) = addCount a b N n := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    unfold addCount
    rw [Complex.im_sum]
    symm
    apply sum_eq_zero
    intro m _
    rw [Complex.mul_im, ha, hb]
    ring

lemma pieceCount_ff_cast (X N k : ℕ) :
    ((pieceCount (f X) (f X) N k : ℝ) : ℂ) =
      ∑ t : Fin k → Fin (ell N), addCount (f X) (f X) N (N - powSum t) := by
  unfold pieceCount tuples
  push_cast
  exact sum_congr rfl fun t _ => addCount_real (f_im X) (f_im X) _ _

lemma continuous_piece (X l j : ℕ) :
    Continuous fun α : ℝ => expSum (f X) (Y X) α ^ 2 * G l α ^ j *
      e (-((Y X : ℕ) : ℝ) * α) :=
  (((continuous_expSum _ _).pow 2).mul ((continuous_G l).pow j)).mul (continuous_e_mul _)

/-- The exact complex identity (2) for the centered convolution. -/
lemma centered_identity (X : ℕ) (hl : 0 < ell (Y X)) :
    ((ell (Y X) : ℕ) : ℂ) ^ 4 * centeredIntegral X =
      (∑ t : Fin 4 → Fin (ell (Y X)), addCount (f X) (f X) (Y X) (Y X - powSum t)) -
      (linear : ℂ) * ((ell (Y X) : ℕ) : ℂ) *
        (∑ t : Fin 3 → Fin (ell (Y X)), addCount (f X) (f X) (Y X) (Y X - powSum t)) -
      (bias : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ 2 *
        (∑ t : Fin 2 → Fin (ell (Y X)), addCount (f X) (f X) (Y X) (Y X - powSum t)) := by
  have hl' : ((ell (Y X) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hpt : ∀ α : ℝ, ((ell (Y X) : ℕ) : ℂ) ^ 4 *
      (F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * quad (zMean (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α)) =
      expSum (f X) (Y X) α ^ 2 * G (ell (Y X)) α ^ 4 * e (-((Y X : ℕ) : ℝ) * α) -
      (linear : ℂ) * ((ell (Y X) : ℕ) : ℂ) *
        (expSum (f X) (Y X) α ^ 2 * G (ell (Y X)) α ^ 3 * e (-((Y X : ℕ) : ℝ) * α)) -
      (bias : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ 2 *
        (expSum (f X) (Y X) α ^ 2 * G (ell (Y X)) α ^ 2 * e (-((Y X : ℕ) : ℝ) * α)) := by
    intro α
    unfold zMean quad F
    field_simp
  rw [centeredIntegral, ← integral_const_mul]
  simp only [hpt]
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_sq_G_pow, integral_sq_G_pow, integral_sq_G_pow]
  · exact integrable_haar (continuous_piece X _ 4)
  · exact integrable_haar (continuous_const.mul (continuous_piece X _ 3))
  · exact integrable_haar
      ((continuous_piece X _ 4).sub (continuous_const.mul (continuous_piece X _ 3)))
  · exact integrable_haar (continuous_const.mul (continuous_piece X _ 2))

end LinnikAssembly

open LinnikAssembly

/-- The signed count (1), its expansion and the exact complex identity (2). -/
theorem lk_expansion_of : lk_expansion := by
  intro X hl
  dsimp only
  have hcomplex : ((signed (ell (Y X)) (pieceCount (f X) (f X) (Y X)) : ℝ) : ℂ) =
      ((ell (Y X) : ℕ) : ℂ) ^ 4 * centeredIntegral X := by
    rw [centered_identity X hl]
    unfold signed
    push_cast
    rw [pieceCount_ff_cast, pieceCount_ff_cast, pieceCount_ff_cast]
  have hff : signed (ell (Y X)) (pieceCount (f X) (f X) (Y X)) =
      ((ell (Y X) : ℕ) : ℝ) ^ 4 * centered X := by
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    rw [hre, show ((ell (Y X) : ℕ) : ℂ) ^ 4 = ((((ell (Y X) : ℕ) : ℝ) ^ 4 : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
    rfl
  refine ⟨?_, ?_, hcomplex⟩
  · unfold signed
    have h3 : 0 ≤ mangoldtCount (Y X) 3 := sum_nonneg fun t _ => goldbachR_nonneg _
    have h2 : 0 ≤ mangoldtCount (Y X) 2 := sum_nonneg fun t _ => goldbachR_nonneg _
    have hlin : (0 : ℝ) ≤ linear := by norm_num [linear]
    have hbias : (0 : ℝ) ≤ bias := by norm_num [bias]
    have hl0 : (0 : ℝ) ≤ ((ell (Y X) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hlin hl0) h3,
      mul_nonneg (mul_nonneg hbias (sq_nonneg ((ell (Y X) : ℕ) : ℝ))) h2]
  · rw [← hff]
    unfold signed
    rw [mangoldtCount_split X (Y X) 4, mangoldtCount_split X (Y X) 3,
      mangoldtCount_split X (Y X) 2]
    ring

end Goldbach
