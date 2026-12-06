import Goldbach.LinnikMassAuxFejer

namespace Goldbach

open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section

private lemma square_row_integral {E : Set ℝ} (hE : MeasurableSet E) (M Z : ℕ)
    (ρ : Coeff) {W : ℝ} (v : ℝ → ℝ) (hv : Continuous v) (hv₀ : ∀ α, 0 ≤ v α)
    (hρ : ∀ α, 0 ≤ (poly ρ α).re)
    (hrow : ∀ α ∈ E, 1 ≤ (poly ρ α).re ∧ row M Z ρ α ≤ W) :
    (∫ p : ℝ × ℝ, (v p.1 + v p.2) / 2 * rowKernel M Z p.1 p.2
      ∂(haar.restrict E).prod (haar.restrict E)) ≤ W * ∫ α in E, v α ∂haar := by
  let μ := haar.restrict E
  let f (p : ℝ × ℝ) := v p.1 * rowKernel M Z p.1 p.2
  let g (p : ℝ × ℝ) := v p.2 * rowKernel M Z p.1 p.2
  have hf : Integrable f (μ.prod μ) := integrable_haar_prod_restrict (by unfold f; fun_prop) E
  have hg : Integrable g (μ.prod μ) := integrable_haar_prod_restrict (by unfold g; fun_prop) E
  have hswap : (∫ p, g p ∂μ.prod μ) = ∫ p, f p ∂μ.prod μ := by
    rw [← integral_prod_swap (μ := μ) (ν := μ) f]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      dsimp only [g, f, Prod.swap]
      rw [rowKernel_symm M Z p.1 p.2])
  have hweight : ∀ α ∈ E, (∫ γ, rowKernel M Z α γ ∂μ) ≤ W := by
    intro α hα
    have hkernel : Continuous (rowKernel M Z α) := by fun_prop
    have hwr : Continuous (fun γ => rowKernel M Z α γ * (poly ρ γ).re) := by fun_prop
    calc
      _ ≤ ∫ γ, rowKernel M Z α γ * (poly ρ γ).re ∂μ :=
        integral_mono_ae (integrable_haar_restrict hkernel E)
          (integrable_haar_restrict hwr E) ((ae_restrict_mem hE).mono fun γ hγ => by
            exact le_mul_of_one_le_right (rowKernel_nonneg M Z α γ) (hrow γ hγ).1)
      _ ≤ row M Z ρ α :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun γ => mul_nonneg (rowKernel_nonneg M Z α γ) (hρ γ))
          (integrable_haar hwr)
      _ ≤ _ := (hrow α hα).2
  calc
    _ = ∫ p, (f p + g p) / 2 ∂μ.prod μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by dsimp [f, g]; ring
    _ = ∫ p, f p ∂μ.prod μ := by rw [integral_div, integral_add hf hg, hswap]; ring
    _ = ∫ α, v α * (∫ γ, rowKernel M Z α γ ∂μ) ∂μ := by
      rw [integral_prod _ hf]
      simp only [f, integral_const_mul]
    _ ≤ ∫ α, v α * W ∂μ := by
      refine integral_mono_ae ?_ (integrable_haar_restrict (hv.mul continuous_const) E)
        ((ae_restrict_mem hE).mono fun α hα => mul_le_mul_of_nonneg_left (hweight α hα) (hv₀ α))
      simpa only [f, Function.uncurry, integral_const_mul] using hf.integral_prod_left
    _ = _ := by rw [integral_mul_const, mul_comm]

private lemma fejer_integral_expansion (E : Set ℝ) (Z L : ℕ)
    (c : ℕ → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) :
    let μ := haar.restrict E
    let q := fun (j : ℤ) α => ∑ n ∈ Ico Z (2*Z), c n α * e ((j : ℝ) * (n : ℝ) * α)
    (↑(∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∫ α, q j α ∂μ‖ ^ 2) : ℂ) =
      ∫ p : ℝ × ℝ, ∑ n ∈ Ico Z (2*Z), ∑ n' ∈ Ico Z (2*Z),
        c n p.1 * (starRingEnd ℂ) (c n' p.2) *
          (fejerKernel L ((n : ℝ)*p.1 - (n' : ℝ)*p.2) : ℂ) ∂μ.prod μ := by
  dsimp only
  let μ := haar.restrict E
  let q (j : ℤ) (α : ℝ) := ∑ n ∈ Ico Z (2*Z), c n α * e ((j : ℝ) * (n : ℝ) * α)
  let U (j : ℤ) (p : ℝ × ℝ) := (fejerW L j : ℂ) * (q j p.1 * (starRingEnd ℂ) (q j p.2))
  let J := Icc (-(L : ℤ)) (L : ℤ)
  let R := Ico Z (2*Z)
  have hq (j : ℤ) : Continuous (q j) := by unfold q; fun_prop
  have hU (j : ℤ) : Integrable (U j) (μ.prod μ) :=
    integrable_haar_prod_restrict (by unfold U; fun_prop) E
  change (↑(∑ j ∈ J, fejerW L j * ‖∫ α, q j α ∂μ‖ ^ 2) : ℂ) = _
  calc
    _ = ∑ j ∈ J, ∫ p, U j p ∂μ.prod μ := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', U, integral_const_mul]
      rw [integral_prod_mul (μ := μ) (ν := μ) (q j) (fun α => conj (q j α)), integral_conj]
    _ = ∫ p, ∑ j ∈ J, U j p ∂μ.prod μ := (integral_finsetSum _ fun j _ => hU j).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      calc
        _ = ∑ j ∈ J, ∑ n ∈ R, ∑ n' ∈ R, (fejerW L j : ℂ) *
            (c n p.1 * (starRingEnd ℂ) (c n' p.2)) *
              e ((j : ℝ) * ((n : ℝ)*p.1 - (n' : ℝ)*p.2)) := by
          refine sum_congr rfl fun j _ => ?_
          simp only [U, q, R, map_sum, map_mul, sum_mul, mul_sum, Fourier.conj_e]
          rw [sum_comm]
          refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
          rw [mul_sub, sub_eq_add_neg, Fourier.e_add,
            ← mul_assoc (j : ℝ) (n : ℝ), ← mul_assoc (j : ℝ) (n' : ℝ)]
          ring
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun n _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun n' _ => ?_
          rw [fejer_complex, mul_sum]
          exact sum_congr rfl fun j _ => by ring

private lemma fejer_weight_block (M k : ℕ) (hM : 2 ≤ M) (hk : k ∈ Ico M (2*M)) :
    1 ≤ 4 * fejerW (2*M) ((k : ℤ) - M) := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
  have ha : (M : ℝ) ≤ k := by exact_mod_cast hlo
  have hb : (k : ℝ) ≤ 2 * M := by exact_mod_cast hhi.le
  have hM₀ : (0 : ℝ) < (2*M : ℕ) := by exact_mod_cast (show 0 < 2*M by omega)
  have hhalf : |(((k : ℤ) - M : ℤ) : ℝ)| / ((2*M : ℕ) : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hM₀, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (sub_nonneg.mpr ha)]
    push_cast
    linarith
  have hb := le_max_right (0 : ℝ) (1 - |(((k : ℤ) - M : ℤ) : ℝ)| / ((2*M : ℕ) : ℝ))
  unfold fejerW
  linarith

/-- Dual Fejér smoothing with the row bound on the restricted circle measure. -/
theorem lk_schur_of : lk_schur := by
  intro M Z ρ E a b A B W hM _ hE _ hW hAB hρ hrow
  let μ := haar.restrict E
  let R := Ico Z (2*Z)
  let J := Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)
  let T := bilinSum a b M Z
  let total := ∫ α, ‖T α‖ ^ 2 ∂μ
  let c (n : ℕ) (α : ℝ) := (starRingEnd ℂ) (T α) * b n * e ((M : ℝ) * n * α)
  let u (j : ℤ) := ∫ α, ∑ n ∈ R, c n α * e ((j : ℝ) * n * α) ∂μ
  let shift (k : ℕ) : ℤ := (k : ℤ) - M
  have hT : Continuous T := continuous_bilinSum _ _ _ _
  have hc (n : ℕ) : Continuous (c n) := by unfold c; fun_prop
  have htotal : 0 ≤ total := integral_nonneg fun _ => sq_nonneg _
  have hdual : (total : ℂ) = ∑ k ∈ Ico M (2*M), a k * u (shift k) := by
    rw [show (total : ℂ) = ∫ α, (starRingEnd ℂ) (T α) * T α ∂μ by
      simp only [total, ← integral_complex_ofReal, Complex.conj_mul', Complex.ofReal_pow]]
    simp only [u, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun k _ => integrable_haar_restrict (by fun_prop) E)]
    apply integral_congr_ae
    refine Eventually.of_forall fun α => ?_
    simp only [T, bilinSum, mul_sum, R, c, shift, Int.cast_sub, Int.cast_natCast]
    refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
    have he : (M : ℝ) * n * α + ((k : ℝ) - M) * n * α = (k : ℝ) * n * α := by ring
    rw [← he, Fourier.e_add]
    ring
  have hcoeff : (∑ k ∈ Ico M (2*M), ‖a k‖ ^ 2) ≤ (M : ℝ) * A ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ Ico M (2*M), A ^ 2 :=
        sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hAB k).1 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_Ico_double]
  have hsmooth : (∑ k ∈ Ico M (2*M), ‖u (shift k)‖ ^ 2) ≤
      4 * ∑ j ∈ J, fejerW (2*M) j * ‖u j‖ ^ 2 := by
    have hsub : (Ico M (2*M)).image shift ⊆ J := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hk
      change shift k ∈ Icc (-((2*M : ℕ) : ℤ)) ((2*M : ℕ) : ℤ)
      rw [mem_Icc]
      dsimp [shift]
      omega
    have hinj : Function.Injective shift := by intro k l h; dsimp [shift] at h; omega
    calc
      _ ≤ ∑ k ∈ Ico M (2*M), 4 * (fejerW (2*M) (shift k) * ‖u (shift k)‖ ^ 2) := by
        refine sum_le_sum fun k hk => ?_
        rw [← mul_assoc]
        exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (fejer_weight_block M k hM hk)
          (sq_nonneg _))
      _ = 4 * ∑ j ∈ (Ico M (2*M)).image shift, fejerW (2*M) j * ‖u j‖ ^ 2 := by
        rw [mul_sum, sum_image hinj.injOn]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (fejer_weight_nonneg _ _) (sq_nonneg _)) (by norm_num)
  have henergy : (∑ j ∈ J, fejerW (2*M) j * ‖u j‖ ^ 2) ≤ B ^ 2 * (W * total) := by
    let G (p : ℝ × ℝ) : ℂ := ∑ n ∈ R, ∑ n' ∈ R,
      c n p.1 * (starRingEnd ℂ) (c n' p.2) *
        (fejerKernel (2*M) ((n : ℝ)*p.1 - (n' : ℝ)*p.2) : ℂ)
    let wt (p : ℝ × ℝ) := (‖T p.1‖ ^ 2 + ‖T p.2‖ ^ 2) / 2 * rowKernel M Z p.1 p.2
    have hG : Continuous G := by unfold G; fun_prop
    have hwt : Continuous wt := by unfold wt; fun_prop
    have hnonneg : (0 : ℝ) ≤ ∑ j ∈ J, fejerW (2*M) j * ‖u j‖ ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (fejer_weight_nonneg _ _) (sq_nonneg _)
    have hnorm (n : ℕ) (α : ℝ) : ‖c n α‖ ≤ ‖T α‖ * B := by
      simpa only [c, norm_mul, Complex.norm_conj, Exc.norm_e, mul_one] using
        mul_le_mul_of_nonneg_left (hAB n).2 (norm_nonneg (T α))
    have hB := (norm_nonneg (b 0)).trans (hAB 0).2
    calc
      _ = ‖∫ p, G p ∂μ.prod μ‖ := by
        rw [← show (↑(∑ j ∈ J, fejerW (2*M) j * ‖u j‖ ^ 2) : ℂ) =
          ∫ p, G p ∂μ.prod μ from fejer_integral_expansion E Z (2*M) c hc,
          Complex.norm_of_nonneg hnonneg]
      _ ≤ ∫ p, ‖G p‖ ∂μ.prod μ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, B ^ 2 * wt p ∂μ.prod μ := by
        apply integral_mono (integrable_haar_prod_restrict hG.norm _)
          (integrable_haar_prod_restrict (continuous_const.mul hwt) _)
        intro p
        have hp : ‖T p.1‖ * ‖T p.2‖ ≤ (‖T p.1‖ ^ 2 + ‖T p.2‖ ^ 2) / 2 := by
          nlinarith only [sq_nonneg (‖T p.1‖ - ‖T p.2‖)]
        calc
          _ ≤ ∑ n ∈ R, ∑ n' ∈ R, ‖c n p.1‖ * ‖c n' p.2‖ *
                fejerKernel (2*M) ((n : ℝ)*p.1 - (n' : ℝ)*p.2) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_)
            apply sum_le_sum
            intro n' _
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (fejerKernel_nonneg _ _)]
          _ ≤ ∑ n ∈ R, ∑ n' ∈ R, (B ^ 2 * ((‖T p.1‖ ^ 2 + ‖T p.2‖ ^ 2) / 2)) *
                fejerKernel (2*M) ((n : ℝ)*p.1 - (n' : ℝ)*p.2) := by
            refine sum_le_sum fun n _ => sum_le_sum fun n' _ =>
              mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg _ _)
            calc
              _ ≤ (‖T p.1‖ * B) * (‖T p.2‖ * B) :=
                mul_le_mul (hnorm n p.1) (hnorm n' p.2) (norm_nonneg _) (by positivity)
              _ = B ^ 2 * (‖T p.1‖ * ‖T p.2‖) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
          _ = _ := by
            change _ = B ^ 2 * wt p
            simp only [wt, rowKernel, R, mul_assoc, mul_sum]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (square_row_integral hE M Z ρ (fun α => ‖T α‖ ^ 2) (hT.norm.pow 2)
            (fun _ => sq_nonneg _) hρ hrow) (sq_nonneg _)
  have hsq : total ^ 2 ≤ (4 * (M : ℝ) * A ^ 2 * B ^ 2 * W) * total := by
    calc
      _ = ‖∑ k ∈ Ico M (2*M), a k * u (shift k)‖ ^ 2 := by
        rw [← hdual, Complex.norm_of_nonneg htotal]
      _ ≤ (∑ k ∈ Ico M (2*M), ‖a k‖ * ‖u (shift k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [norm_mul] using norm_sum_le (Ico M (2*M)) (fun k => a k * u (shift k))) 2
      _ ≤ (∑ k ∈ Ico M (2*M), ‖a k‖ ^ 2) * ∑ k ∈ Ico M (2*M), ‖u (shift k)‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ((M : ℝ) * A ^ 2) * (4 * (B ^ 2 * (W * total))) :=
        mul_le_mul hcoeff (hsmooth.trans (mul_le_mul_of_nonneg_left henergy (by norm_num)))
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  change total ≤ _
  rcases htotal.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hpos

end
end Goldbach
