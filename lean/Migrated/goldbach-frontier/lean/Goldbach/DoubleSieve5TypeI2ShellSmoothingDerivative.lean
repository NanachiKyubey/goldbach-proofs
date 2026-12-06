import Goldbach.DoubleSieve5TypeI2ShellSmoothingBoxes
import Goldbach.DoubleSieve5TypeI2Shell
import Goldbach.SieveRangePiecesAuxBasic

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Filter DS5Plan
open scoped Classical ContDiff Topology

noncomputable section

private def amplitudeSupport : Set (ℝ × ℝ) :=
  Set.Icc (1 / 2 : ℝ) 3 ×ˢ Set.Icc (1 / 2 : ℝ) 3

private theorem amplitudeSupport_compact : IsCompact amplitudeSupport := isCompact_Icc.prod isCompact_Icc

private def convolveDerivBounds (F G : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (j + 1), (j.choose i : ℝ) * F i * G (j - i)

private theorem convolveDerivBounds_nonneg {F G : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i)
    (hG : ∀ i, 0 ≤ G i) (j : ℕ) : 0 ≤ convolveDerivBounds F G j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF i)) (hG (j - i))

private def DerivativeEstimate (F : (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) (C : ℕ → ℝ) (R L : ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ j, 0 ≤ C j) ∧ 0 ≤ L ∧
    ∀ j, ‖iteratedFDeriv ℝ j F z‖ ≤ C j * R ^ j * L

private theorem DerivativeEstimate.mul {F G : (ℝ × ℝ) → ℂ} {z : ℝ × ℝ}
    {C D : ℕ → ℝ} {R L M : ℝ} (hR : 0 ≤ R)
    (hF : DerivativeEstimate F z C R L) (hG : DerivativeEstimate G z D R M) :
    DerivativeEstimate (fun z => F z * G z) z (convolveDerivBounds C D) R (L * M) := by
  obtain ⟨hf, hC, hL, hf'⟩ := hF
  obtain ⟨hg, hD, hM, hg'⟩ := hG
  exact ⟨hf.mul hg, convolveDerivBounds_nonneg hC hD, mul_nonneg hL hM,
    fun j => derivative_mul_le hf hg hR hL hC z j hf' hg'⟩

private theorem inward_comp_derivatives {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℕ → ℝ, ∀ (z : ℝ × ℝ) (δ lo hi k R : ℝ), z ∈ amplitudeSupport →
      1 ≤ R → |k / δ| ≤ R →
      DerivativeEstimate (fun z => (inwardCut δ lo hi (k * g z) : ℂ)) z C R 1 := by
  obtain ⟨M, hM, hB⟩ := shifted_scaled_comp_bound amplitudeSupport_compact complexTransition_contDiff hg
    complexTransition_derivative_bound
  refine ⟨convolveDerivBounds M M, fun z δ lo hi k R hz hR hk => ?_⟩
  let F (z : ℝ × ℝ) := complexTransition (-lo / δ + k / δ * g z)
  let G (z : ℝ × ℝ) := complexTransition (hi / δ + (-k / δ) * g z)
  have hF : DerivativeEstimate F z M R 1 := by
    have hf : ContDiff ℝ ∞ F :=
      complexTransition_contDiff.comp (contDiff_const.add (contDiff_const.mul hg))
    exact ⟨hf, hM, zero_le_one, fun j => by simpa only [mul_one] using hB j _ _ R z hz hR hk⟩
  have hG : DerivativeEstimate G z M R 1 := by
    have hg' : ContDiff ℝ ∞ G :=
      complexTransition_contDiff.comp (contDiff_const.add (contDiff_const.mul hg))
    have hk' : |(-k) / δ| ≤ R := by rwa [neg_div, abs_neg]
    exact ⟨hg', hM, zero_le_one, fun j => by simpa only [mul_one] using hB j _ _ R z hz hR hk'⟩
  have he : (fun z => (inwardCut δ lo hi (k * g z) : ℂ)) = fun z => F z * G z := by
    funext z
    unfold inwardCut F G complexTransition
    rw [Complex.ofReal_mul, show (k * g z - lo) / δ = -lo / δ + k / δ * g z by ring,
      show (hi - k * g z) / δ = hi / δ + (-k / δ) * g z by ring]
  rw [he]
  simpa only [one_mul] using hF.mul (zero_le_one.trans hR) hG

private theorem scaledLog_comp_derivatives {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℕ → ℝ, ∀ (z : ℝ × ℝ) (D R L : ℝ) (withLog : Bool), z ∈ amplitudeSupport →
      1 ≤ R → 1 ≤ L → |Real.log D| ≤ L →
      DerivativeEstimate (fun z => scaledLog withLog D (g z)) z C R L := by
  obtain ⟨M, hM, hB⟩ := shifted_scaled_comp_bound amplitudeSupport_compact guardedLog_contDiff hg guardedLog_derivative_bound
  refine ⟨fun j => 1 + M j, fun z D R L log nz hR hL hlog => ?_⟩
  have hC (j : ℕ) : 0 ≤ 1 + M j := by positivity [hM j]
  have hL₀ := zero_le_one.trans hL
  have hR₀ := zero_le_one.trans hR
  have hb (j : ℕ) : ‖iteratedFDeriv ℝ j (fun z => guardedLog (g z)) z‖ ≤ M j * R ^ j := by
    simpa using hB j 0 1 R z nz hR (by simpa using hR)
  refine ⟨(scaledLog_contDiff log D).comp hg, hC, hL₀, ?_⟩
  intro j
  cases log with
  | false =>
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero, scaledLog]; nlinarith only [hL, hM 0, mul_nonneg (hM 0) hL₀]
    | succ j => simp [scaledLog, iteratedFDeriv_succ_const]; positivity [hC (j + 1)]
  | true =>
    change ‖iteratedFDeriv ℝ j (fun x => (Real.log D : ℂ) + guardedLog (g x)) z‖ ≤ _
    cases j with
    | zero =>
      have hb₀ := hb 0
      simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hb₀ ⊢
      have h := (norm_add_le (Real.log D : ℂ) (guardedLog (g z))).trans
        (add_le_add (by simpa [Real.norm_eq_abs] using hlog) hb₀)
      nlinarith only [h, mul_le_mul_of_nonneg_left hL (hM 0)]
    | succ j =>
      have hlocal : ContDiffAt ℝ (↑(j + 1 : ℕ)) (fun x => guardedLog (g x)) z :=
        (guardedLog_contDiff.comp hg).contDiffAt.of_le (by exact_mod_cast (le_top : (j + 1 : ℕ∞) ≤ ⊤))
      rw [fun_iteratedFDeriv_add_apply (i := j + 1) (f := fun _ => (Real.log D : ℂ))
        contDiffAt_const hlocal,
        iteratedFDeriv_succ_const, Pi.zero_apply, zero_add]
      refine (hb (j + 1)).trans ?_
      apply (le_mul_of_one_le_right (by positivity [hM (j + 1)]) hL).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR₀ _)) hL₀

set_option maxHeartbeats 800000 in
/-- The single smoothing profile works at every retained modulus and divisor
stratum. The derivative budget is uniform in the cut endpoints and offset. -/
theorem smoothedAmplitude_derivatives (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r) :
    ∃ Derv : ℕ → ℝ, ∀ (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (β : ℝ),
      3 ≤ X → FixedBox X b K → RetainedSides X b r → x X * |β| ≤ 2 * x X ^ r →
      ∀ n j (z : ℝ × ℝ),
        ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => smoothedAmplitude X b E (x X ^ (-10 * r)) β n z.1 z.2) z‖ ≤
          Derv j * x X ^ (11 * r * j) * L X ^ 2 := by
  let g₁ : (ℝ × ℝ) → ℝ := Prod.fst
  let g₂ : (ℝ × ℝ) → ℝ := Prod.snd
  let g₃ : (ℝ × ℝ) → ℝ := fun z => z.1 * z.2
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_fst
  have hg₂ : ContDiff ℝ ∞ g₂ := contDiff_snd
  have hg₃ : ContDiff ℝ ∞ g₃ := contDiff_fst.mul contDiff_snd
  obtain ⟨C₁, h₁⟩ := inward_comp_derivatives hg₁
  obtain ⟨C₂, h₂⟩ := inward_comp_derivatives hg₂
  obtain ⟨C₃, h₃⟩ := inward_comp_derivatives hg₃
  obtain ⟨C₄, h₄⟩ := scaledLog_comp_derivatives hg₁
  obtain ⟨C₅, h₅⟩ := scaledLog_comp_derivatives hg₂
  have he : ContDiff ℝ ∞ e := by
    have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold e
    fun_prop
  obtain ⟨C₆, hC₆, h₆⟩ := shifted_scaled_comp_bound amplitudeSupport_compact he hg₃ phase_derivative_bound
  let C := convolveDerivBounds
    (convolveDerivBounds (convolveDerivBounds
      (convolveDerivBounds (convolveDerivBounds C₁ C₂) C₃) C₄) C₅) C₆
  let Derv (j : ℕ) := max 0 (C j) * (4 * K) ^ j
  refine ⟨Derv, fun X b E β hX hb hs hβ n j z => ?_⟩
  let δ := x X ^ (-10 * r)
  let R := 4 * K * x X ^ (11 * r)
  let U := (n : ℝ) * b.left * b.right
  have hx := (SieveRangePieces.one_lt_x hX).le
  have hx₀ := zero_lt_one.trans_le hx
  have hl := zero_lt_one.trans_le hb.2.1
  have hw := zero_lt_one.trans_le hb.2.2.1
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx₀ _
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hx (by positivity))
  have hR₀ := zero_le_one.trans hR
  have hD : 0 ≤ Derv j := by dsimp [Derv]; positivity
  by_cases hn : n ∈ dyad X b.short ∧ (n : ℝ) ∈ b.nCut
  · by_cases hz : z ∈ amplitudeSupport
    · have hTR : δ⁻¹ ≤ x X ^ (11 * r) := by
        dsimp [δ]
        rw [← Real.rpow_neg hx₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have hsideScale (D : ℝ) (hD : 0 < D) : |D / (δ * D)| ≤ R := by
        rw [show D / (δ * D) = δ⁻¹ by field_simp, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
        exact hTR.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      have hU : 0 ≤ U := by dsimp [U]; positivity
      have hU' : U ≤ 2 * K * x X := calc
        _ ≤ 2 * b.short * b.left * b.right :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hn.1).2.2.le hl.le) hw.le
        _ = 2 * (b.short * b.left * b.right) := by ring
        _ ≤ _ := by linarith only [hb.2.2.2.2.1]
      have hprodScale : |U / (δ * x X)| ≤ R := by
        rw [abs_of_nonneg (div_nonneg hU (by positivity))]
        calc
          _ ≤ (2 * K * x X) / (δ * x X) := div_le_div_of_nonneg_right hU' (by positivity)
          _ = 2 * K * δ⁻¹ := by field_simp
          _ ≤ _ := by
            exact mul_le_mul (show 2 * K ≤ 4 * K by linarith) hTR (inv_nonneg.mpr hδ.le) (by positivity)
      have hphaseScale : |β * U| ≤ R := by
        rw [abs_mul, abs_of_nonneg hU]
        calc
          _ ≤ |β| * (2 * K * x X) := mul_le_mul_of_nonneg_left hU' (abs_nonneg _)
          _ = (2 * K) * (x X * |β|) := by ring
          _ ≤ (2 * K) * (2 * x X ^ r) := mul_le_mul_of_nonneg_left hβ (by positivity)
          _ = 4 * K * x X ^ r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (show r ≤ 11 * r by linarith)) (by positivity)
      have hL := SieveRangePieces.one_le_L hX
      have logBound (d : ℝ) (hd : 1 ≤ d) (hdX : d ≤ x X ^ (1 / 2 - 5 * r)) : |Real.log d| ≤ L X := by
        rw [abs_of_nonneg (Real.log_nonneg hd)]
        have hX' : d ≤ x X := hdX.trans
          ((Real.rpow_le_rpow_of_exponent_le hx (show 1 / 2 - 5 * r ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
        exact (Real.log_le_log (zero_lt_one.trans_le hd)
          (hX'.trans (show x X ≤ 2 * x X by linarith only [hx]))).trans (by unfold L; linarith)
      have h₁' := h₁ z (δ * b.left) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) b.left R hz hR (hsideScale _ hl)
      have h₂' := h₂ z (δ * b.right) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) b.right R hz hR (hsideScale _ hw)
      have h₃' := h₃ z (δ * x X) E.productLo E.productHi U R hz hR hprodScale
      have h₄' := h₄ z b.left R (L X) b.leftLog hz hR hL (logBound _ hb.2.1 hs.1)
      have h₅' := h₅ z b.right R (L X) b.rightLog hz hR hL (logBound _ hb.2.2.1 hs.2.1)
      have h₆' : DerivativeEstimate (fun z => e ((β * U) * g₃ z)) z C₆ R 1 :=
        ⟨he.comp (contDiff_const.mul hg₃), hC₆, zero_le_one,
          fun j => by simpa using h₆ j 0 (β * U) R z hz hR hphaseScale⟩
      have h := (((((h₁'.mul hR₀ h₂').mul hR₀ h₃').mul hR₀ h₄').mul hR₀ h₅').mul hR₀ h₆').2.2.2 j
      simp only [one_mul, mul_one] at h
      have eqP (s : ℝ × ℝ) : (n : ℝ) * (b.left * s.1) * (b.right * s.2) = U * g₃ s := by
        unfold U g₃
        ring
      have eqE (s : ℝ × ℝ) : β * (U * g₃ s) = (β * U) * g₃ s := by ring
      simp_rw [smoothedAmplitude, if_pos hn, boxTaper, eqP, eqE, Complex.ofReal_mul]
      refine h.trans ?_
      calc
        _ ≤ max 0 (C j) * R ^ j * (L X * L X) := by
          apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 0 (C j)) (pow_nonneg hR₀ j)) (by positivity)
        _ = _ := by
          unfold R Derv
          rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le, pow_two]
          ring
    · have hz' : ∀ᶠ s in 𝓝 z, s ∉ amplitudeSupport :=
        amplitudeSupport_compact.isClosed.isOpen_compl.mem_nhds hz
      have h0 : (fun s : ℝ × ℝ => smoothedAmplitude X b E δ β n s.1 s.2) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hz'] with s h
        apply smoothedAmplitude_support hδ hl hw
        simpa only [amplitudeSupport, Set.mem_prod, not_and_or] using h
      rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simpa [norm_iteratedFDeriv_zero] using show 0 ≤ Derv 0 * x X ^ (11 * r * (0 : ℕ)) * L X ^ 2 by positivity
      | succ j => simp; positivity
  · simp [smoothedAmplitude, hn]
    cases j with
    | zero => simp; positivity
    | succ j => simp; positivity

end

end Goldbach.DoubleSieve5TypeI2Shell
