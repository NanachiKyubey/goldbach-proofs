import GRHPrimeWindows
import ProgressionPairMaximum

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- The width and modulus are chosen afresh at every scale. Once the window
contains enough primes in the two prescribed classes, an even target in
their sum class has a large number of ordered prime pairs. -/
theorem moving_progression_goldbach (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (X q a b : ℕ) (W : ℝ), 4 ≤ X → 0 < q →
      a.Coprime q → b.Coprime q → W ≤ X →
      C*(q.totient : ℝ)*Real.sqrt X*Real.log (2*(q:ℝ)*X)^2 ≤ W →
      (∃ Y : ℕ, X < Y ∧ (Y:ℝ) ≤ X+W ∧ Even Y ∧ Y ≡ a+b [MOD q] ∧
        W*q/(128*(q.totient:ℝ)^2*(Real.log X)^2) ≤
          ((progressionLocalPrimePairs q a b (W/X) X Y).card : ℝ)) ∧
      (128 ≤ Real.log X →
        let α := (W/X)/(4*(q.totient : ℝ))
        α^4/(64*(4*1179712 : ℝ)^2)*X ≤
          ((progressionRichTargets q a b (W/X) (α^2/32) X).card : ℝ)) := by
  obtain ⟨C,hC,h₄⟩ := grh_progression_pair_primes_lower_four H
  let C' := max 2 C
  refine ⟨C',le_max_left ..,?_⟩
  intro X q a b W hX hq ha hb htop hw
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have h₄x : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hl : 0 < Real.log (2*(q:ℝ)*X) := Real.log_pos (by nlinarith only [h₄x,mul_le_mul_of_nonneg_right hqr hx.le])
  have hpos : 0 < W := lt_of_lt_of_le (by dsimp [C']; positivity) hw
  let δ := W/(X:ℝ)
  have hδ : 0 < δ := div_pos hpos hx
  have hδ₁ : δ ≤ 1 := (div_le_one hx).mpr htop
  have hW : δ*(X:ℝ) = W := div_mul_cancel₀ _ hx.ne'
  have hbnd : C*(q.totient:ℝ)*Real.sqrt X*Real.log (2*(q:ℝ)*X)^2 ≤ δ*X := by
    rw [hW]
    exact le_trans (by dsimp [C'] at hw ⊢; gcongr; exact le_max_right 2 C) hw
  have hqW := grh_window_modulus_le hX hq (le_max_left 2 C) hδ₁ (hW.symm ▸ hw)
  have c₄ (r : ℕ) (hr : r.Coprime q) := h₄ X q r δ hX hq hr hδ hδ₁ hbnd
  have c₈ (r : ℕ) (hr : r.Coprime q) : δ/(8*(q.totient:ℝ))*X ≤
      ((progressionPairPrimes q r δ X).card : ℝ)*Real.log X := by
    apply le_trans _ (c₄ r hr)
    apply mul_le_mul_of_nonneg_right _ hx.le
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  obtain ⟨Y,hxy,hy,he,hyq,hpeak⟩ := progression_pair_maximum hq hδ hX hqW (c₈ a ha) (c₈ b hb)
  have hend : (1+δ)*(X:ℝ)=X+W := by rw [add_mul,one_mul,hW]
  refine ⟨⟨Y,hxy,hend ▸ hy,he,hyq,?_⟩,?_⟩
  · simpa only [hW] using hpeak
  · intro hlog
    exact progression_goldbach_local_pair_density_at hδ hδ₁
      (show 0 < δ/(4*(q.totient:ℝ)) by positivity) hX hlog (c₄ a ha) (c₄ b hb)

/-- Within a square-root times logarithm-squared window above every large
integer there is an even sum with at least square-root many ordered pairs,
and both primes lie in the corresponding half-scale window. -/
theorem sqrt_window_many_prime_pairs (H : DirichletLZerosOnLine) :
    ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X ≥ T,
      let W := D*Real.sqrt X*(Real.log X)^2
      ∃ Y : ℕ, X < Y ∧ (Y : ℝ) ≤ X+W ∧ Even Y ∧
        Real.sqrt X ≤ ((progressionLocalPrimePairs 1 1 1 (W/X) X Y).card : ℝ) := by
  obtain ⟨C,hC,h⟩ := moving_progression_goldbach H
  let D := max 128 (4*C)
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ)<128) (le_max_left ..)
  obtain ⟨U,hU⟩ := exists_nat_ge (Real.exp (48*D))
  refine ⟨D,hD,max 4 U,?_⟩
  intro X hX
  have h4 := (le_max_left 4 U).trans hX
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let L := Real.log (X:ℝ)
  let W := D*Real.sqrt X*L^2
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbig : 48*D ≤ L := (Real.le_log_iff_exp_le hx).mpr
    (hU.trans (Nat.cast_le.mpr ((le_max_right 4 U).trans hX)))
  have hh := Real.pow_div_factorial_le_exp (L/2) (by positivity) 3
  rw [Real.exp_half,Real.exp_log hx] at hh
  norm_num at hh
  have hDL : D*L^2 ≤ Real.sqrt X := by
    nlinarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg L),hh]
  have htop : W ≤ X := calc
    _ = (D*L^2)*Real.sqrt X := by dsimp [W]; ring
    _ ≤ Real.sqrt X*Real.sqrt X := mul_le_mul_of_nonneg_right hDL (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hlog2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤X by exact_mod_cast (by omega : 2 ≤ X))
  have hlog₂ : Real.log (2*(X:ℝ))^2 ≤ 4*L^2 := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have hnn : 0 ≤ Real.log 2 + Real.log X := add_nonneg (by positivity) hL.le
    calc
      _ ≤ (2*L)^2 := pow_le_pow_left₀ hnn (by dsimp [L]; linarith only [hlog2]) 2
      _ = _ := by ring
  have hw : C*((1:ℕ).totient : ℝ)*Real.sqrt X*Real.log (2*(1:ℝ)*X)^2 ≤ W := by
    simp only [Nat.totient_one, Nat.cast_one,mul_one]
    calc
      _ ≤ C*Real.sqrt X*(4*L^2) := mul_le_mul_of_nonneg_left hlog₂ (by positivity)
      _ = 4*C*Real.sqrt X*L^2 := by ring
      _ ≤ W := by dsimp [W,D]; gcongr; exact le_max_right .. 
  obtain ⟨⟨Y,hxy,hy,he,_,hcount⟩,_⟩ := h X 1 1 1 W h4 (by decide) (by decide) (by decide) htop (by simpa only [Nat.cast_one] using hw)
  refine ⟨Y,hxy,hy,he,?_⟩
  apply le_trans _ hcount
  simp only [Nat.cast_one,Nat.totient_one,one_pow,mul_one]
  apply (le_div_iff₀ (by positivity : 0 < 128*L^2)).mpr
  dsimp only [W]
  nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (128:ℝ) (4*C))
    (mul_nonneg (Real.sqrt_nonneg (X:ℝ)) (sq_nonneg L))]

end GoldbachBridge.RoughReflection
