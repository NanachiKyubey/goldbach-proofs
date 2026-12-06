import MellinPrimeCentersFinite

namespace GoldbachBridge.GRHTransfer

open Finset Filter Formalism.MainNotions

noncomputable section

/-- Sampled polynomial energy at height `X/2`, uniformly in the additive length. -/
def MellinFixedHeightEnergy (K : ℝ) : Prop :=
  ∀ X h : ℕ, 8 ≤ X → 4 ≤ h → h ≤ X →
    ∑ j ∈ range (4*X),
      ‖mellinWindowPolynomial X ((h:ℝ)/(4*(X:ℝ))) ((X:ℝ)/2) ((j:ℝ)/(4*(X:ℝ)))‖^2 ≤
      K*(h:ℝ)*(1+Real.log (4*(X:ℝ)))^2

private theorem prime_power_cost_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 64*(Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)) ≤
      ε*(X:ℝ)/2 := by
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B := (|D|+1)*Real.sqrt 2
  have hB : 0 < B := by dsimp [B]; positivity
  have limit := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [limit.eventually_ge_atTop (128*B/ε)] with X hs
  change 128*B/ε ≤ Real.sqrt (X:ℝ) at hs
  have hs' := (div_le_iff₀ hε).mp hs
  have hpow : Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ) ≤ B*Real.sqrt X := calc
    _ ≤ _ := hD _
    _ ≤ (|D|+1)*Real.sqrt ((2*X:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (Real.sqrt_nonneg _)
    _ = _ := by simp [B, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  calc
    _ ≤ 64*(B*Real.sqrt X) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (128*B)*Real.sqrt X/2 := by ring
    _ ≤ (Real.sqrt X*ε)*Real.sqrt X/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by rw [mul_comm (Real.sqrt (X:ℝ)) ε, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- In every length at least a constant times the squared logarithm,
all but at most `ε X` central integer centers have a positive density of genuine primes. -/
theorem mellin_poor_prime_centers (hζ : MellinZetaStrip) {K : ℝ} (hK : 0 < K)
    (energy : MellinFixedHeightEnergy K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^2 ≤ (h:ℝ) → h ≤ X →
      ((mellinPoorPrimeCenters X h).card : ℝ) ≤ ε*(X:ℝ) := by
  obtain ⟨C, hC, explicit⟩ := mellin_mangoldt_window_explicit hζ
  let A := 1+96*C+1024*K/ε
  have hA₁ : 1 ≤ A := by dsimp [A]; linarith [show (0:ℝ) ≤ 1024*K/ε by positivity]
  have hAC : 96*C ≤ A := by dsimp [A]; linarith [show (0:ℝ) ≤ 1024*K/ε by positivity]
  have hAK : 1024*K/ε ≤ A := by dsimp [A]; linarith
  refine ⟨A, hA₁, ?_⟩
  filter_upwards [eventually_ge_atTop (8:ℕ), prime_power_cost_small hε] with X hX hpow
  intro h hsize hhX
  let L := 1+Real.log (4*(X:ℝ))
  let δ := (h:ℝ)/(4*(X:ℝ))
  let F (j : ℕ) := mellinWindowPolynomial X δ ((X:ℝ)/2) ((j:ℝ)/(4*(X:ℝ)))
  let B := mellinSpectralBadCenters X h F
  have hXr : (8:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 < (X:ℝ) := by linarith
  have hlog : 1 ≤ Real.log (4*(X:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hL : 2 ≤ L := by dsimp [L]; linarith
  have hL2 : 4 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-2)]
  have hh' : 4 ≤ (h:ℝ) := hL2.trans ((le_mul_of_one_le_left (sq_nonneg L) hA₁).trans hsize)
  have hh : 4 ≤ h := by exact_mod_cast hh'
  have hh0 : 0 < (h:ℝ) := by linarith
  have hhX' : (h:ℝ) ≤ X := by exact_mod_cast hhX
  have hsL : Real.log (4*(X:ℝ))^2 ≤ L^2 :=
    pow_le_pow_left₀ (by linarith) (by dsimp [L]; linarith) 2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one (by positivity : 0 < 4*(X:ℝ))).2 (by linarith)
  have hT : (2:ℝ) ≤ (X:ℝ)/2 := by linarith
  have err : C*((X:ℝ)*Real.log (4*(X:ℝ))^2/((X:ℝ)/2)+Real.log (4*(X:ℝ))^2) ≤ (h:ℝ)/32 := by
    have he : (X:ℝ)*Real.log (4*(X:ℝ))^2/((X:ℝ)/2) = 2*Real.log (4*(X:ℝ))^2 := by field_simp
    rw [he]
    nlinarith only [hsize, mul_le_mul_of_nonneg_right hAC (sq_nonneg L),
      mul_le_mul_of_nonneg_left hsL hC.le]
  have hE (j : ℕ) (hj : j ∈ range (4*X)) :
      let x := mellinGridPoint X j
      ‖((mellinMangoldtWindow x δ - δ*x : ℝ) : ℂ) + (Real.sqrt x : ℂ)*F j‖ ≤ (h:ℝ)/32 := by
    have ht : (j:ℝ)/(4*(X:ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity : 0 < 4*(X:ℝ))).2
      exact_mod_cast (mem_range.mp hj).le
    exact (explicit (by linarith : 4 ≤ (X:ℝ)) hT le_rfl hδ hδ₁
      (by positivity : 0 ≤ (j:ℝ)/(4*(X:ℝ))) ht).trans err
  have hsum : ∑ j ∈ range (4*X), ‖F j‖^2 ≤ K*(h:ℝ)*L^2 := energy X h hX hh hhX
  have raw := (mellin_spectral_bad_centers_energy (h := h) hX F).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hBH : (B.card:ℝ)*(h:ℝ) ≤ 512*K*(X:ℝ)*L^2 := by
    apply (mul_le_mul_iff_left₀ hh0).mp
    change (B.card:ℝ)*((h:ℝ)/16)^2 ≤ (2*(X:ℝ))*(K*(h:ℝ)*L^2) at raw
    nlinarith only [raw]
  have hbudget : 1024*K*L^2 ≤ ε*(h:ℝ) := by
    have hA' := (div_le_iff₀ hε).mp hAK
    have hl := mul_le_mul_of_nonneg_right hA' (sq_nonneg L)
    have hh' := mul_le_mul_of_nonneg_left hsize hε.le
    change ε*(A*L^2) ≤ ε*(h:ℝ) at hh'
    nlinarith only [hl,hh']
  have hBcard : (B.card:ℝ) ≤ ε*(X:ℝ)/2 := by
    apply (mul_le_mul_iff_left₀ hh0).mp
    nlinarith only [hBH, mul_le_mul_of_nonneg_left hbudget hX0.le]
  have hsplit := mellin_poor_centers_finite hX hh hhX F hE
  change _ ≤ (B.card:ℝ) + _ at hsplit
  linarith only [hsplit, hBcard, hpow]

end
end GoldbachBridge.GRHTransfer
