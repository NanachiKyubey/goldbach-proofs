import GBLinnikAngularMomentSpectrumStep
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikFourier GBLinnikCircle

noncomputable def linearS (K : ℕ) (t : ℝ) : ℂ :=
  lin (univ : Finset (Fin K)) (rawW K) (rawF K) t

theorem norm_linear_step_diff {K : ℕ} (hK : 4≤K) (t : ℝ) :
    ‖linearS (K+1) t-linearS K t‖ ≤ 3 := by
  unfold linearS
  rw [lin_step hK]
  have he : lin univ (rawW K) (rawF K) t + wave ((2 ^ (K - 1):ℕ):ℤ) t +
      wave ((2 ^ K:ℕ):ℤ) t + wave ((2 ^ (K + 1):ℕ):ℤ) t - lin univ (rawW K) (rawF K) t =
      wave ((2 ^ (K - 1):ℕ):ℤ) t + wave ((2 ^ K:ℕ):ℤ) t + wave ((2 ^ (K + 1):ℕ):ℤ) t := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [GBLinnikMinor.norm_wave]
  have hs := norm_add_le (wave (↑(2^(K-1):ℕ)) t) (wave (↑(2^K:ℕ)) t)
  simp only [GBLinnikMinor.norm_wave] at hs
  linarith

theorem norm_linear_gap_le {A B : ℕ} (hA : 4≤A) (hAB : A≤B) (t : ℝ) :
    ‖linearS B t-linearS A t‖ ≤ 3*((B-A:ℕ):ℝ) := by
  induction B,hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
      have he : linearS (B+1) t-linearS A t =
        (linearS (B+1) t-linearS B t)+(linearS B t-linearS A t) := by ring
      rw [he]
      apply (norm_add_le _ _).trans
      have hs := norm_linear_step_diff (by omega : 4≤B) t
      rw [show B+1-A=B-A+1 by omega]
      push_cast
      linarith

theorem norm_anchor {A K : ℕ} (hA : 4≤A) (hK : 4≤K) (t : ℝ) :
    ‖shiftSpectrum K t‖ ≤
      ((Wscale A:ℝ)*‖shiftSpectrum A t‖+3*((max K A - min K A:ℕ):ℝ))/(Wscale K:ℝ) := by
  have hr : ‖linearS K t-linearS A t‖ ≤ 3*((max K A - min K A:ℕ):ℝ) := by
    rcases le_total A K with h|h
    · simpa [max_eq_left h,min_eq_right h] using norm_linear_gap_le hA h t
    · rw [max_eq_right h,min_eq_left h,norm_sub_rev]
      exact norm_linear_gap_le hK h t
  rw [shift_eq_lin hK,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖linearS K t‖ ≤ _
  have hL : linearS A t = shiftSpectrum A t * (Wscale A:ℂ) := by
    unfold linearS
    rw [shift_eq_lin hA]
    have h0 : (Wscale A:ℂ) ≠ 0 := by
      exact_mod_cast (by unfold Wscale; omega : Wscale A≠0)
    exact (div_mul_cancel₀ _ h0).symm
  have hf : linearS K t = (linearS K t-linearS A t)+linearS A t := by ring
  conv_lhs => rw [hf]
  apply (norm_add_le _ _).trans
  have hn : ‖linearS A t‖ = ‖shiftSpectrum A t‖*(Wscale A:ℝ) := by
    rw [hL,norm_mul,Complex.norm_natCast]
  rw [hn]
  convert add_le_add hr (le_rfl : ‖shiftSpectrum A t‖*(Wscale A:ℝ) ≤ _) using 1 <;> ring

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.norm_anchor
