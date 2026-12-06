import Goldbach.DoubleSieve5LocalFourierAuxPrincipal
import Goldbach.ModelMajorAux2

/-! Multiplicativity of the uncut Mellin transform of the centered principal product. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

theorem mellin_mul_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    DS5Plan.mellin (u * v) t = DS5Plan.mellin u t * DS5Plan.mellin v t := by
  unfold DS5Plan.mellin
  rw [Real.log_mul hu.ne' hv.ne', mul_add, add_div, ModelMajor.e_add]

theorem smoothError_congr_pos (X d v : ℕ) {D : ℝ} (hD : 0 < D) (cut : Set ℝ)
    (hcut : MeasurableSet cut) (useLog : Bool) {f g : ℝ → ℂ} (hfg : ∀ y > 0, f y = g y) :
    DS5Plan.smoothError X D cut useLog d v f = DS5Plan.smoothError X D cut useLog d v g := by
  unfold DS5Plan.smoothError
  have ha : (∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      DS5Plan.smooth useLog n * f n else 0) =
      ∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
        DS5Plan.smooth useLog n * g n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [hfg n (by exact_mod_cast hn')]
  have hI : (∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, DS5Plan.smooth useLog u * f u) =
      ∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, DS5Plan.smooth useLog u * g u := by
    apply setIntegral_congr_fun (measurableSet_Ico.inter hcut)
    intro u hu
    change DS5Plan.smooth useLog u * f u = DS5Plan.smooth useLog u * g u
    rw [hfg u (hD.trans_le hu.1.1)]
  rw [ha, hI]

theorem smoothError_mul_left (X d v : ℕ) (D : ℝ) (cut : Set ℝ)
    (useLog : Bool) (c : ℂ) (f : ℝ → ℂ) :
    DS5Plan.smoothError X D cut useLog d v (fun y => c * f y) =
      c * DS5Plan.smoothError X D cut useLog d v f := by
  unfold DS5Plan.smoothError
  rw [mul_sub, mul_sum]
  have hsum : (∑ n ∈ DS5Plan.dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      DS5Plan.smooth useLog n * (c * f n) else 0) =
      ∑ n ∈ DS5Plan.dyad X D, c * (if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
        DS5Plan.smooth useLog n * f n else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [mul_left_comm (DS5Plan.smooth useLog _) c, integral_const_mul]
  ring

/-- Removing the joint cutoff makes the centered Mellin transform a product of the residual
sum and the two smooth discrepancies. The coefficient normalizing `y / X` has norm one. -/
theorem centeredPrincipal_mellin_uncut (X q : ℕ) (b : DS5Plan.TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (t : ℝ) (hX : 0 < x X) (hleft : 0 < b.left) (hright : 0 < b.right)
    (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut) :
    centeredPrincipal X q { b with productCut := Set.univ } d (fun y => DS5Plan.mellin (y / x X) t) =
      DS5Plan.mellin (x X)⁻¹ t *
        (∑ n ∈ DS5Plan.dyad X b.short,
          if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then
            b.c n * DS5Plan.mellin (n : ℝ) t else 0) *
        DS5Plan.smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u => DS5Plan.mellin u t) *
        DS5Plan.smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v => DS5Plan.mellin v t) := by
  let E₁ := DS5Plan.smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1)
  let E₂ := DS5Plan.smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2)
  let g : ℝ → ℂ := fun y => DS5Plan.mellin y t
  let c := g (x X)⁻¹
  have hpoint {n u v : ℝ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
      g (n * u * v / x X) = (c * g n * g u) * g v := by
    rw [show n * u * v / x X = (x X)⁻¹ * n * u * v by rw [div_eq_mul_inv]; ring]
    simp only [g, c, mellin_mul_pos (mul_pos (mul_pos (inv_pos.mpr hX) hn) hu) hv,
      mellin_mul_pos (mul_pos (inv_pos.mpr hX) hn) hu, mellin_mul_pos (inv_pos.mpr hX) hn]
  have houter (n : ℕ) (hn : n ∈ DS5Plan.dyad X b.short) :
      E₁ (fun u => E₂ (fun v => g ((n : ℝ) * u * v / x X))) = c * g n * E₁ g * E₂ g := by
    have hn' : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    calc
      _ = E₁ (fun u => (c * g n * E₂ g) * g u) := by
        apply smoothError_congr_pos X _ _ hleft _ hv
        intro u hu
        calc
          _ = E₂ (fun v => (c * g n * g u) * g v) :=
            smoothError_congr_pos X _ _ hright _ hw _ (fun v hv => hpoint hn' hu hv)
          _ = (c * g n * g u) * E₂ g := smoothError_mul_left X _ _ _ _ _ _ _
          _ = _ := by ring
      _ = (c * g n * E₂ g) * E₁ g := smoothError_mul_left X _ _ _ _ _ _ _
      _ = _ := by ring
  simp only [centeredPrincipal, mem_univ, if_true]
  change (∑ n ∈ DS5Plan.dyad X b.short, if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then b.c n *
    E₁ (fun u => E₂ (fun v => g ((n : ℝ) * u * v / x X))) else 0) = _
  simp only [mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs
  · rw [houter n hn]
    change b.c n * (c * g n * E₁ g * E₂ g) = c * (b.c n * g n) * E₁ g * E₂ g
    ring
  · simp

end

end Goldbach.DoubleSieve5LocalFourier
