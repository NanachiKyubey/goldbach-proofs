import Goldbach.DoubleSieve5TypeI2ShellSmoothingMix
import Goldbach.DoubleSieve5TypeI2ShellSmoothingCalculus

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical ContDiff

noncomputable section

structure BoxEndpoints where
  leftLo : ℝ
  leftHi : ℝ
  rightLo : ℝ
  rightHi : ℝ
  productLo : ℝ
  productHi : ℝ

def BoxEndpoints.Matches (E : BoxEndpoints) (b : TwoSmoothBox) : Prop :=
  b.vCut = Set.Ioc E.leftLo E.leftHi ∧ b.wCut = Set.Ioc E.rightLo E.rightHi ∧
    b.productCut = Set.Ioc E.productLo E.productHi

theorem fixedBox_endpoints {X : ℕ} {b : TwoSmoothBox} {K : ℝ} (hb : FixedBox X b K) :
    ∃ E : BoxEndpoints, E.Matches b ∧ x X / 8 ≤ E.productLo ∧ E.productHi ≤ 2 * x X := by
  obtain ⟨_, _, _, _, _, _, ⟨l₁, u₁, h₁⟩, ⟨l₂, u₂, h₂⟩, l₃, u₃, h₃, h₄, hp⟩ := hb
  exact ⟨⟨l₁, u₁, l₂, u₂, l₃, u₃⟩, ⟨h₁, h₂, hp⟩, h₃, h₄⟩

def taperLower (δ l : ℝ) (t : ℕ) : ℝ := Real.smoothTransition (((t : ℝ) - l) / δ)

def taperUpper (N : ℕ) (δ u : ℝ) (t : ℕ) : ℝ := Real.smoothTransition ((u - (N - t : ℕ)) / δ)

def boxTaperFactors (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ) : Fin 6 → ℕ → ℝ :=
  ![taperLower (δ * b.left) (max b.left E.leftLo),
    taperUpper (Y X) (δ * b.left) (min (2 * b.left) E.leftHi),
    taperLower (δ * b.right) (max b.right E.rightLo),
    taperUpper (Y X) (δ * b.right) (min (2 * b.right) E.rightHi),
    taperLower (δ * x X) E.productLo,
    taperUpper (Y X) (δ * x X) E.productHi]

private theorem taperLower_monotone {δ l : ℝ} (hδ : 0 ≤ δ) : Monotone (taperLower δ l) := by
  intro n m h
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr h) _) hδ

private theorem taperUpper_monotone {N : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) :
    Monotone (taperUpper N δ u) := by
  intro n m h
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr (Nat.sub_le_sub_left h _)) _) hδ

theorem boxTaperFactors_monotone {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {δ : ℝ}
    (hδ : 0 ≤ δ) (hleft : 0 ≤ b.left) (hright : 0 ≤ b.right) :
    ∀ j, Monotone (boxTaperFactors X b E δ j) := by
  have hx : 0 ≤ x X := by unfold x; positivity
  intro j
  fin_cases j <;>
    first | exact taperLower_monotone (by positivity) | exact taperUpper_monotone (by positivity)

theorem boxTaperFactors_mem_Icc (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (j : Fin 6) (t : ℕ) : boxTaperFactors X b E δ j t ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def boxTaper (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ v w p : ℝ) : ℝ :=
  inwardCut (δ * b.left) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) v *
  inwardCut (δ * b.right) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) w *
  inwardCut (δ * x X) E.productLo E.productHi p

theorem boxTaper_mem_Icc (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ v w p : ℝ) :
    boxTaper X b E δ v w p ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo (δ l h t : ℝ) := inwardCut_nonneg δ l h t
  have hhi (δ l h t : ℝ) := inwardCut_le_one δ l h t
  unfold boxTaper
  constructor
  · exact mul_nonneg (mul_nonneg (hlo ..) (hlo ..)) (hlo ..)
  · refine (mul_le_mul ?_ (hhi ..) (hlo ..) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul (hhi ..) (hhi ..) (hlo ..) zero_le_one).trans_eq (one_mul 1)

theorem boxTaper_eq_product {X v w p : ℕ} (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (hv : v ≤ Y X) (hw : w ≤ Y X) (hp : p ≤ Y X) :
    boxTaper X b E δ v w p =
      ∏ j : Fin 6, boxTaperFactors X b E δ j (cutArguments X v w p j) := by
  have h₁ : Y X - (Y X - v) = v := Nat.sub_sub_self hv
  have h₂ : Y X - (Y X - w) = w := Nat.sub_sub_self hw
  have h₃ : Y X - (Y X - p) = p := Nat.sub_sub_self hp
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, cutArguments, boxTaperFactors,
    Matrix.cons_val_zero, Matrix.cons_val_succ, taperLower, taperUpper, h₁, h₂, h₃,
    mul_one, boxTaper, inwardCut]
  ring

/-- The logarithm is smooth globally in the scaled coordinate and agrees
with the original log weight on the support of the taper. -/
def scaledLog (withLog : Bool) (D u : ℝ) : ℂ :=
  if withLog then (Real.log D : ℂ) + guardedLog u else 1

theorem scaledLog_eq {D u : ℝ} (hD : 0 < D) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 3)
    (withLog : Bool) : scaledLog withLog D u = smooth withLog (D * u) := by
  have hu₀ : 0 < u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hu.1
  cases withLog <;>
    simp [scaledLog, smooth, guardedLog_eq hu, Real.log_mul hD.ne' hu₀.ne', Complex.ofReal_add]

theorem scaledLog_contDiff (withLog : Bool) (D : ℝ) : ContDiff ℝ ∞ (scaledLog withLog D) := by
  cases withLog
  · exact contDiff_const
  · exact contDiff_const.add guardedLog_contDiff

def smoothedAmplitude (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ β : ℝ)
    (n : ℕ) (u v : ℝ) : ℂ :=
  if n ∈ dyad X b.short ∧ (n : ℝ) ∈ b.nCut then
    let A := b.left * u
    let B := b.right * v
    let p := (n : ℝ) * A * B
    (boxTaper X b E δ A B p : ℂ) *
      scaledLog b.leftLog b.left u * scaledLog b.rightLog b.right v * e (β * p)
  else 0

theorem smoothedAmplitude_contDiff (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ β : ℝ)
    (n : ℕ) : ContDiff ℝ ∞ (fun uv : ℝ × ℝ => smoothedAmplitude X b E δ β n uv.1 uv.2) := by
  unfold smoothedAmplitude
  split_ifs
  · have h (d l u : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (inwardCut d l u t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (inwardCut_contDiff d l u)
    have hA : ContDiff ℝ ∞ (fun uv : ℝ × ℝ => b.left * uv.1) := by fun_prop
    have hB : ContDiff ℝ ∞ (fun uv : ℝ × ℝ => b.right * uv.2) := by fun_prop
    have hp : ContDiff ℝ ∞ (fun uv : ℝ × ℝ => (n : ℝ) * (b.left * uv.1) * (b.right * uv.2)) := by fun_prop
    have he : ContDiff ℝ ∞ e := by
      have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      unfold e
      fun_prop
    simp only [boxTaper, Complex.ofReal_mul]
    exact ((((h ..).comp hA).mul ((h ..).comp hB)).mul ((h ..).comp hp)).mul
      ((scaledLog_contDiff _ _).comp contDiff_fst) |>.mul
      ((scaledLog_contDiff _ _).comp contDiff_snd) |>.mul
      (he.comp (contDiff_const.mul hp))
  · exact contDiff_const

theorem smoothedAmplitude_support {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints}
    {δ β : ℝ} (hδ : 0 < δ) (hl : 0 < b.left) (hr : 0 < b.right)
    (n : ℕ) (u v : ℝ) (h : u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3) :
    smoothedAmplitude X b E δ β n u v = 0 := by
  have hz {D t a z : ℝ} (hD : 0 < D) (ht : t ∉ Set.Icc (1 / 2 : ℝ) 3) :
      inwardCut (δ * D) (max D a) (min (2 * D) z) (D * t) = 0 := by
    apply inwardCut_eq_zero (mul_pos hδ hD)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact Or.inl ((mul_le_of_le_one_right hD.le (by linarith only [ht])).trans (le_max_left _ _))
    · exact Or.inr ((min_le_left _ _).trans (by
        have h := mul_le_mul_of_nonneg_left (show 2 ≤ t by linarith only [ht]) hD.le
        linarith only [h]))
  unfold smoothedAmplitude
  split_ifs
  · rcases h with h | h
    · simp only [boxTaper, hz hl h, zero_mul, Complex.ofReal_zero]
    · simp only [boxTaper, hz hr h, mul_zero, zero_mul, Complex.ofReal_zero]
  · rfl

end

end Goldbach.DoubleSieve5TypeI2Shell
