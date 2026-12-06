import Goldbach.LinnikWindowsAuxProduct

/-! Merging frequencies under the lift from two blocks to the circle. -/

namespace Goldbach.Linnik.Windows

open Finset
open scoped Classical

noncomputable section

private def polyHom (α : ℝ) : Coeff →+ ℂ :=
  Finsupp.liftAddHom fun k =>
    { toFun := fun c => c * e ((k : ℝ) * α)
      map_zero' := zero_mul _
      map_add' := fun _ _ => add_mul _ _ _ }

theorem poly_sum {ι : Type*} (S : Finset ι) (c : ι → Coeff) (α : ℝ) :
    poly (∑ t ∈ S, c t) α = ∑ t ∈ S, poly (c t) α :=
  map_sum (polyHom α) c S

private lemma poly_single (k : ℤ) (z : ℂ) (α : ℝ) :
    poly (Finsupp.single k z) α = z * e ((k : ℝ) * α) := by
  change polyHom α (Finsupp.single k z) = _
  rw [polyHom, Finsupp.liftAddHom_apply_single]
  rfl

private lemma wiener_single (k : ℤ) (z : ℂ) : wiener (Finsupp.single k z) = ‖z‖ :=
  Finsupp.sum_single_index (h := fun _ z => ‖z‖) norm_zero

private lemma wiener_extend (ρ : Coeff) {D : Finset ℤ} (hD : ρ.support ⊆ D) :
    wiener ρ = ∑ k ∈ D, ‖ρ k‖ :=
  sum_subset hD fun k _ hk => by rw [Finsupp.notMem_support_iff.mp hk, norm_zero]

theorem wiener_sum_le {ι : Type*} (S : Finset ι) (c : ι → Coeff) :
    wiener (∑ t ∈ S, c t) ≤ ∑ t ∈ S, wiener (c t) := by
  let D := S.biUnion fun t => (c t).support
  calc
    _ = ∑ k ∈ D, ‖∑ t ∈ S, c t k‖ := by
      rw [wiener_extend (∑ t ∈ S, c t) Finsupp.support_finsetSum]
      simp only [Finsupp.finsetSum_apply, D]
    _ ≤ ∑ k ∈ D, ∑ t ∈ S, ‖c t k‖ := sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun t ht =>
        (wiener_extend (c t) (subset_biUnion_of_mem (fun t => (c t).support) ht)).symm

theorem supported_sum {ι : Type*} (S : Finset ι) (c : ι → Coeff) (D : ℕ)
    (hc : ∀ t ∈ S, supported (c t) D) : supported (∑ t ∈ S, c t) D := by
  intro k hk
  obtain ⟨t, ht, hkt⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hk)
  exact hc t ht k hkt

theorem split_lengths {l m s : ℕ} (hm : m ≤ l) (hs : s < l) :
    lowLen l m s + highLen l m s = m ∧ lowLen l m s ≤ s ∧ s + highLen l m s ≤ l := by
  by_cases h : m ≤ l - s
  · simp only [lowLen, highLen, min_eq_left h]
    omega
  · simp only [lowLen, highLen, min_eq_right (by omega : l - s ≤ m)]
    omega

private lemma band_natAbs {m : ℕ} {k : ℤ} (hk : k ∈ band m) : k.natAbs < 2^m := by
  rw [band, mem_Ioo] at hk
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs, Int.natCast_pow]
  exact abs_lt.mpr hk

private def liftFrequency (s : ℕ) (p : ℤ × ℤ) : ℤ :=
  2 * p.1 + (2 : ℤ)^(s+1) * p.2

private lemma liftFrequency_zero {i s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hp : p.1 ∈ band i)
    (hz : liftFrequency s p = 0) : p = (0, 0) := by
  have h : p.1 = -((2 : ℤ)^s * p.2) := by
    unfold liftFrequency at hz
    rw [pow_succ] at hz
    linarith only [hz]
  have hd : (2 : ℤ)^s ∣ p.1 := ⟨-p.2, by rw [h, mul_neg]⟩
  have ha := (band_natAbs hp).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have hk : p.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    simpa [Int.natAbs_pow] using ha)
  have hn : (2 : ℤ)^(s+1) * p.2 = 0 := by simpa [liftFrequency, hk] using hz
  exact Prod.ext hk ((mul_eq_zero.mp hn).resolve_left (by positivity))

private lemma liftFrequency_size {l i j s : ℕ} {p : ℤ × ℤ} (hi : i ≤ s) (hs : s < l)
    (hj : s + j ≤ l) (hp : p ∈ band i ×ˢ band j) : (liftFrequency s p).natAbs ≤ 4*2^l := by
  obtain ⟨hk, hn⟩ := mem_product.mp hp
  have hk' := (band_natAbs hk).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hi.trans hs.le))
  have hn' := (band_natAbs hn).le
  have hpow : 2^(s+1) * 2^j ≤ 2 * 2^l := calc
    2^(s+1) * 2^j = 2 * 2^(s+j) := by rw [← pow_add, show s+1+j = s+j+1 by omega, pow_succ, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
  calc
    _ ≤ 2 * p.1.natAbs + 2^(s+1) * p.2.natAbs := by
      simpa [liftFrequency, Int.natAbs_mul, Int.natAbs_pow] using
        Int.natAbs_add_le (2 * p.1) ((2 : ℤ)^(s+1) * p.2)
    _ ≤ 2 * 2^l + 2^(s+1) * 2^j := Nat.add_le_add (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_left _ hn')
    _ ≤ 4 * 2^l := by omega

end

end Goldbach.Linnik.Windows

namespace Goldbach

open Finset Linnik Linnik.Windows
open scoped Classical

theorem lk_window_lift_of : lk_window_lift := by
  intro l m s _ hm hs
  let i := lowLen l m s
  let j := highLen l m s
  let S := band i ×ˢ band j
  let c (p : ℤ × ℤ) : Coeff := Finsupp.single (liftFrequency s p) (psiCoeff i j p.1 p.2)
  obtain ⟨_, hi, hj⟩ := split_lengths hm hs
  refine ⟨∑ p ∈ S, c p, ?_, ?_, ?_, ?_⟩
  · intro α
    let v (p : ℤ × ℤ) : ℂ := psiCoeff i j p.1 p.2 *
      e ((p.1 : ℝ)*(liftPoint s α).1 + (p.2 : ℝ)*(liftPoint s α).2)
    have h : (window l m s α : ℂ) = ∑ p ∈ S, v p := by
      dsimp only [S]
      rw [sum_product]
      exact psi_fourier i j (liftPoint s α)
    rw [poly_sum, h]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [c, v]
    rw [poly_single]
    congr 2
    simp only [liftFrequency, liftPoint, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem (0, 0)
        (mem_product.mpr ⟨band_zero i, band_zero j⟩ : ((0, 0) : ℤ × ℤ) ∈ S)]
    · simp [c, liftFrequency, i, j]
    · intro p hp hne
      exact Finsupp.single_eq_of_ne' (fun hz => hne (liftFrequency_zero hi (mem_product.mp hp).1 hz))
  · refine supported_sum S c _ fun p hp k hk => ?_
    have heq : k = liftFrequency s p := mem_singleton.mp (Finsupp.support_single_subset hk)
    rw [heq]
    exact liftFrequency_size hi hs hj hp
  · apply (wiener_sum_le S c).trans_eq
    simp only [c, wiener_single, S, sum_product, i, j]

end Goldbach
