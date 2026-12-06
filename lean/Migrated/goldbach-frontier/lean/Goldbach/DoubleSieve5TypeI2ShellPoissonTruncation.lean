import Goldbach.DoubleSieve5TypeI2ShellPoissonLattice
import Goldbach.DoubleSieve5TypeI2ShellFourth
import Goldbach.DoubleSieve5PoissonAuxShell

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan DoubleSieve5Poisson
open scoped Classical ContDiff

noncomputable section

def poissonFractionCoeffs (I : Finset ℕ) (S : Finset (ℤ × ℤ)) (J : ℕ)
    (f : ℕ → ℤ × ℤ → ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  if n ∈ I ∧ j ∈ shortNumerators J then dualCoefficient S (f n) j else 0

/-- The two Poisson axes are constant on the original unit group. Group the
other frequencies by their signed product and then project. -/
theorem project_poisson_rectangle {q h : ℕ} [NeZero q] [NeZero h]
    (hh : h ∣ q) (z : (ZMod h)ˣ) (P : ℂ)
    {I : Finset ℕ} {S : Finset (ℤ × ℤ)} {F : ℝ} {J : ℕ}
    (hI : I ⊆ shortDenominators h F)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ shortNumerators J)
    (f : ℕ → ℤ × ℤ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => P * ∑ n ∈ I, ∑ p ∈ S, f n p *
      ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) *
        (↑(p.1 * p.2) : ZMod h) * invResidue n)) a =
      project (fun v => P * shortFractionSum F J (poissonFractionCoeffs I S J f)
        (↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h)) a := by
  let phase (v : (ZMod q)ˣ) (n : ℕ) (j : ℤ) : ℂ :=
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) * (j : ZMod h) * invResidue n)
  let c := poissonFractionCoeffs I S J f
  let T (v : (ZMod q)ˣ) := P * ∑ n ∈ I, ∑ p ∈ S, f n p * phase v n (p.1 * p.2)
  let V (v : (ZMod q)ˣ) := P * shortFractionSum F J c (↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h)
  let A := P * ∑ n ∈ I, ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p
  have hsum (v : (ZMod q)ˣ) :
      (∑ n ∈ shortDenominators h F, ∑ j ∈ shortNumerators J, c n j * phase v n j) =
        ∑ n ∈ I, ∑ j ∈ shortNumerators J, dualCoefficient S (f n) j * phase v n j := calc
    _ = ∑ n ∈ I, ∑ j ∈ shortNumerators J, c n j * phase v n j := by
      symm
      apply Finset.sum_subset hI
      intro n _ hn
      simp [c, poissonFractionCoeffs, hn]
    _ = _ := by
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun j hj => ?_
      simp [c, poissonFractionCoeffs, hn, hj]
  have hsplit (v : (ZMod q)ˣ) (n : ℕ) :
      (∑ p ∈ S, f n p * phase v n (p.1 * p.2)) =
        (∑ j ∈ shortNumerators J, dualCoefficient S (f n) j * phase v n j) +
          ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p := by
    rw [← dual_group_sum S (shortNumerators J) (f n) (phase v n) hJ]
    have haxis : (∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p) =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p * phase v n (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [phase, (Finset.mem_filter.mp hp).2]
    rw [haxis]
    simpa only [not_not] using (Finset.sum_filter_add_sum_filter_not S
      (fun p : ℤ × ℤ => p.1 * p.2 ≠ 0) (fun p => f n p * phase v n (p.1 * p.2))).symm
  have hTV : (fun v => T v - V v) = fun _ => A := by
    funext v
    unfold T V shortFractionSum A
    rw [show (∑ n ∈ shortDenominators h F, ∑ j ∈ shortNumerators J,
      c n j * ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) *
        (j : ZMod h) * invResidue n)) = _ from hsum v]
    simp_rw [hsplit v]
    rw [Finset.sum_add_distrib]
    ring
  have hconst : project (fun _ : (ZMod q)ˣ => A) a = 0 := by
    have hφ : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    simp only [project, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_comm (q.totient : ℂ), mul_div_cancel_right₀ _ hφ, sub_self]
  have h := project_sub T V a
  rw [hTV, hconst] at h
  exact sub_eq_zero.mp h.symm

/-- An additive remainder contributes its own fourth moment under the
full-unit projection. -/
theorem project_fourth_compare {q : ℕ} [NeZero q] (f g : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖project f a‖ ^ 4) ≤
      8 * ((∑ a : (ZMod q)ˣ, ‖project g a‖ ^ 4) +
        16 * ∑ a : (ZMod q)ˣ, ‖f a - g a‖ ^ 4) := by
  have hh (a : (ZMod q)ˣ) :
      ‖project f a‖ ^ 4 ≤ 8 * (‖project g a‖ ^ 4 + ‖project (fun v => f v - g v) a‖ ^ 4) := by
    rw [project_sub]
    have h := norm_sub_fourth_le (project g a) (-(project f a - project g a))
    rwa [norm_neg, show project g a - -(project f a - project g a) = project f a by ring] at h
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, 8 * (‖project g a‖ ^ 4 + ‖project (fun v => f v - g v) a‖ ^ 4) :=
      Finset.sum_le_sum fun a _ => hh a
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      gcongr
      exact project_fourth_le (fun v => f v - g v)

theorem dividedShort_truncation {r : ℝ} (Derv : ℕ → ℝ) (hDerv : ∀ n, 0 ≤ Derv n) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X q h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero q] [NeZero h]
        (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (_hd : d₀ ∣ q) (hdiv : h ∣ q)
        (_hh : h = q / q.gcd (d₀ * (d₁ * t₁) * (d₂ * t₂))),
        let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
        let A := b.left / (d₁ * t₁ : ℕ)
        let B := b.right / (d₂ * t₂ : ℕ)
        let P := A * B / h
        let T := x X ^ (12 * r)
        let S := dualRectangle (T / (A / h)) (T / (B / h))
        let I := dividedShort X q h d₀ b
        1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → P ≤ x X ^ 2 →
        0 ≤ L X → L X ≤ 2 * x X →
        (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
        (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
        (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ Derv j * x X ^ (11 * r * j) * L X ^ 2) →
        ∀ (u : (ZMod h)ˣ), (u : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h) →
        let z := (-1 : (ZMod h)ˣ) * u⁻¹
        ∀ a : (ZMod q)ˣ,
          ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
            (P : ℂ) * ∑ n ∈ I, ∑ p ∈ S,
              (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) *
              ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
                (↑(p.1 * p.2) : ZMod h) * invResidue n)‖ ≤
            C * x X ^ (-50 : ℝ) * ∑ n ∈ I, ‖b.c (d₀ * n)‖ := by
  obtain ⟨N, C, hC, hTr⟩ := ft2_shell_truncation r hr Derv hDerv
  refine ⟨C, hC, ?_⟩
  intro X q h d₀ d₁ d₂ t₁ t₂ _ _ b W hd hdiv hh V A B P T S I hx hA hB hP hL hLX hW hS hder u hu z a
  have hx₀ := zero_lt_one.trans_le hx
  have hh₀ : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hA₀ : 0 < A / h := (inv_pos.mpr hx₀).trans_le hA
  have hB₀ : 0 < B / h := (inv_pos.mpr hx₀).trans_le hB
  have hAp : 0 < A := (div_pos_iff_of_pos_right hh₀).1 hA₀
  have hBp : 0 < B := (div_pos_iff_of_pos_right hh₀).1 hB₀
  let phase (n : ℕ) (p : ℤ × ℤ) :=
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
      (↑(p.1 * p.2) : ZMod h) * invResidue n)
  let f (n : ℕ) (p : ℤ × ℤ) :=
    ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) * phase n p
  have ht (n : ℕ) :
      ‖(P : ℂ) * ((∑' p, f n p) - ∑ p ∈ S, f n p)‖ ≤ C * x X ^ (-50 : ℝ) := by
    have hcut (p : ℝ × ℝ) (hp : p ∉ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :
        W (d₀ * n) p.1 p.2 = 0 := by
      apply hS
      simp only [Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
        (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
    simpa only [f, mul_div_assoc] using hTr (x X) (A / h) (B / h) P (L X) (W (d₀ * n))
      hx hA hB (show 0 ≤ P by dsimp [P]; positivity) hP hL hLX (hW _) hcut
      (fun i _ p => hder _ i p) S (fun p hp => dualRectangle_tail hA₀ hB₀ hp)
      (phase n) (fun p => (norm_stdAddChar _ _).le)
  have hdual :
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a =
        ∑ n ∈ I, b.c (d₀ * n) * ((P : ℂ) * ∑' p, f n p) :=
    smoothChart_dual W a hd hdiv hh hAp hBp hW hS u hu
  have hfinite : (P : ℂ) * (∑ n ∈ I, ∑ p ∈ S,
      (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) * phase n p) =
      ∑ n ∈ I, b.c (d₀ * n) * ((P : ℂ) * ∑ p ∈ S, f n p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp_rw [Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdual, hfinite, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ I, (C * x X ^ (-50 : ℝ)) * ‖b.c (d₀ * n)‖ := by
      refine norm_sum_le_of_le _ fun n _ => ?_
      rw [← mul_sub, ← mul_sub, norm_mul, mul_comm (C * x X ^ (-50 : ℝ))]
      exact mul_le_mul_of_nonneg_left (ht n) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end

end Goldbach.DoubleSieve5TypeI2Shell
