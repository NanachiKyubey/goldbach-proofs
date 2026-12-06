import Goldbach.LinnikWindowsAuxCyclic

/-!
# Module 4W (auxiliary): the lift of a two-block Fourier polynomial to the circle

Port of `lk_window_lift_of` (`LinnikWindowsAuxLift`) in the form needed for K = 4: for any
two-variable Fourier polynomial `P` with frequencies in `band i × band j` the composite
`α ↦ P (liftPoint s (α + θ))` is a polynomial `poly ρ` on the circle, with the same constant
coefficient, support in `[-4·2^l, 4·2^l]` and the same Wiener norm. The translate `θ` multiplies the
coefficient of the frequency `k` by the unimodular factor `e (k θ)`.
-/

namespace Goldbach.Linnik4.Win

open Finset Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical

noncomputable section

private lemma poly_single (k : ℤ) (z : ℂ) (α : ℝ) :
    poly (Finsupp.single k z) α = z * e ((k : ℝ) * α) := by
  change (Finsupp.single k z).sum (fun k c => c * e ((k : ℝ) * α)) = _
  rw [Finsupp.sum_single_index (zero_mul _)]

private lemma wiener_single (k : ℤ) (z : ℂ) : wiener (Finsupp.single k z) = ‖z‖ :=
  Finsupp.sum_single_index (h := fun _ z => ‖z‖) norm_zero

private lemma band_natAbs {m : ℕ} {k : ℤ} (hk : k ∈ band m) : k.natAbs < 2^m := by
  rw [band, mem_Ioo] at hk
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs, Int.natCast_pow]
  exact abs_lt.mpr hk

/-- The frequency `2k + 2^(s+1) n` of the lifted character `(k, n)`. -/
private def lf (s : ℕ) (p : ℤ × ℤ) : ℤ :=
  2 * p.1 + (2 : ℤ)^(s+1) * p.2

private lemma lf_zero {i s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hp : p.1 ∈ band i)
    (hz : lf s p = 0) : p = (0, 0) := by
  have h : p.1 = -((2 : ℤ)^s * p.2) := by
    unfold lf at hz
    rw [pow_succ] at hz
    linarith only [hz]
  have hd : (2 : ℤ)^s ∣ p.1 := ⟨-p.2, by rw [h, mul_neg]⟩
  have ha := (band_natAbs hp).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have hk : p.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    simpa [Int.natAbs_pow] using ha)
  have hn : (2 : ℤ)^(s+1) * p.2 = 0 := by simpa [lf, hk] using hz
  exact Prod.ext hk ((mul_eq_zero.mp hn).resolve_left (by positivity))

private lemma lf_size {l i j s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hs : s < l)
    (hj : s + j ≤ l) (hp : p ∈ band i ×ˢ band j) : (lf s p).natAbs ≤ 4*2^l := by
  obtain ⟨hk, hn⟩ := mem_product.mp hp
  have hk' := (band_natAbs hk).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hi.trans hs.le))
  have hn' := (band_natAbs hn).le
  have hpow : 2^(s+1) * 2^j ≤ 2 * 2^l := calc
    2^(s+1) * 2^j = 2 * 2^(s+j) := by rw [← pow_add, show s+1+j = s+j+1 by omega, pow_succ, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
  calc
    _ ≤ 2 * p.1.natAbs + 2^(s+1) * p.2.natAbs := by
      simpa [lf, Int.natAbs_mul, Int.natAbs_pow] using
        Int.natAbs_add_le (2 * p.1) ((2 : ℤ)^(s+1) * p.2)
    _ ≤ 2 * 2^l + 2^(s+1) * 2^j := Nat.add_le_add (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_left _ hn')
    _ ≤ 4 * 2^l := by omega

/-- The lift of a two-block polynomial, translated by `θ`. -/
theorem lift_poly {i j l s : ℕ} (hi : i ≤ s) (hs : s < l) (hj : s + j ≤ l) (θ : ℝ)
    (a : ℤ → ℤ → ℂ) (P : ℝ × ℝ → ℝ)
    (hP : ∀ y : ℝ × ℝ, (P y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      a k n * e ((k : ℝ) * y.1 + (n : ℝ) * y.2)) :
    ∃ ρ : Coeff, (∀ α, poly ρ α = (P (liftPoint s (α + θ)) : ℂ)) ∧ ρ 0 = a 0 0 ∧
      supported ρ (4*2^l) ∧ wiener ρ ≤ ∑ k ∈ band i, ∑ n ∈ band j, ‖a k n‖ := by
  let S := band i ×ˢ band j
  let c (p : ℤ × ℤ) : Coeff :=
    Finsupp.single (lf s p) (a p.1 p.2 * e ((lf s p : ℝ) * θ))
  refine ⟨∑ p ∈ S, c p, ?_, ?_, ?_, ?_⟩
  · intro α
    let v (p : ℤ × ℤ) : ℂ := a p.1 p.2 *
      e ((p.1 : ℝ)*(liftPoint s (α + θ)).1 + (p.2 : ℝ)*(liftPoint s (α + θ)).2)
    have h : (P (liftPoint s (α + θ)) : ℂ) = ∑ p ∈ S, v p := by
      dsimp only [S]
      rw [sum_product]
      exact hP (liftPoint s (α + θ))
    rw [poly_sum, h]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [c, v]
    rw [poly_single, mul_assoc, ← Fourier.e_add]
    congr 2
    simp only [lf, liftPoint, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem (0, 0)
        (mem_product.mpr ⟨band_zero i, band_zero j⟩ : ((0, 0) : ℤ × ℤ) ∈ S)]
    · simp [c, lf, e_zero]
    · intro p hp hne
      exact Finsupp.single_eq_of_ne' (fun hz => hne (lf_zero hi (mem_product.mp hp).1 hz))
  · refine supported_sum S c _ fun p hp k hk => ?_
    have heq : k = lf s p := mem_singleton.mp (Finsupp.support_single_subset hk)
    rw [heq]
    exact lf_size hi hs hj hp
  · apply (wiener_sum_le S c).trans_eq
    simp only [c, wiener_single, S, sum_product, norm_mul, Exc.norm_e, mul_one]

end

end Goldbach.Linnik4.Win
