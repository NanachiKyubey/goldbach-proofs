import MellinGoodPrimeRowsFinite

namespace GoldbachBridge.GRHTransfer

open Finset Filter ArithmeticFunction Formalism.MainNotions
open scoped Classical

noncomputable section

/-- The sampled energy bound at the common height and width used for every central row. -/
def MellinPolynomialEnergy (s : ℕ) (K : ℝ) : Prop :=
  ∀ (X H : ℕ), 8 ≤ X → 4 ≤ H → H ≤ X →
    let L := 1 + Real.log (4 * (X : ℝ))
    let T := (X : ℝ) * L ^ 3 / (H : ℝ)
    let δ := (H : ℝ) / (4 * (X : ℝ))
    2 ≤ T → T ≤ (X : ℝ) / 2 →
      ∑ j ∈ range (4*X), ‖mellinWindowPolynomial X δ T ((j : ℝ)/(4*(X : ℝ)))‖ ^ 2 ≤
        K * (H : ℝ) * L ^ s

private theorem grid_height_and_error {X H L logx C : ℝ} (hX : 0 < X)
    (hH : 0 < H) (hHX : H ≤ X) (hL : 2 ≤ L) (hC : 0 < C)
    (hlog : 0 ≤ logx) (hlogL : logx ≤ L) (hCL : 64*C ≤ L) (hHL : 2*L^3 ≤ H) :
    let T := X * L^3 / H
    2 ≤ T ∧ T ≤ X/2 ∧ C * (X * logx^2 / T + logx^2) ≤ H/32 := by
  let T := X*L^3/H
  have hL0 : 0 < L := by linarith
  have hL3 : 2 ≤ L ^ 3 := hL.trans (le_self_pow₀ (by linarith) (by decide))
  have ht : 2 ≤ T := by
    dsimp [T]
    apply (le_div_iff₀ hH).2
    nlinarith only [mul_le_mul_of_nonneg_left hHX (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left hL3 hX.le]
  have ht' : T ≤ X/2 := by
    dsimp [T]
    apply (div_le_iff₀ hH).2
    nlinarith only [mul_le_mul_of_nonneg_left hHL hX.le]
  refine ⟨ht, ht', ?_⟩
  have hT0 : 0 < T := by linarith
  have hs : logx^2 ≤ L^2 := pow_le_pow_left₀ hlog hlogL 2
  have he₁ : X * logx^2 / T ≤ H/L := by
    calc
      _ ≤ X*L^2/T := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hX.le) hT0.le
      _ = H/L := by dsimp [T]; field_simp
  have he₂ : logx^2 ≤ H/L := hs.trans ((le_div_iff₀ hL0).2 (by nlinarith only [hHL, hL3]))
  calc
    _ ≤ C*(H/L + H/L) := mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) hC.le
    _ = (2*C/L)*H := by ring
    _ ≤ (1/32:ℝ)*H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL0).2 (by linarith)) hH.le
    _ = _ := by ring

private theorem bad_rows_cost {X H b K L logx : ℝ} {s : ℕ}
    (hX : 0 ≤ X) (hH : 0 < H) (hK : 0 ≤ K) (hL : 0 ≤ L) (hlog : 0 ≤ logx)
    (hlogL : logx ≤ L) (hsize : (2+16384*K)*L^(s+1) ≤ H)
    (hbad : b*(H/16)^2 ≤ (2*X)*(K*H*L^s)) : b*logx ≤ X/32 := by
  have h1 : b*H ≤ 512*K*X*L^s := by
    apply (mul_le_mul_iff_left₀ hH).mp
    nlinarith only [hbad]
  have h2 : 16384*K*logx*L^s ≤ H := by
    calc
      _ ≤ 16384*K*L*L^s := by gcongr
      _ ≤ (2+16384*K)*L^(s+1) := by
        rw [pow_succ]
        nlinarith only [mul_nonneg hL (pow_nonneg hL s)]
      _ ≤ H := hsize
  apply (mul_le_mul_iff_left₀ hH).mp
  nlinarith only [mul_le_mul_of_nonneg_right h1 hlog, mul_le_mul_of_nonneg_left h2 hX]

/-- For a spectral logarithmic exponent `s ≥ 2`, the first-prime rows carry
a uniform positive fraction of their expected Mangoldt mass in every window of
length at least `(2 + 16384 K) (1+log(4X))^(s+1)`. -/
theorem mellin_good_prime_rows_with_constant (hζ : MellinZetaStrip)
    {s : ℕ} (hs : 2 ≤ s) {K : ℝ} (hK : 0 < K) (energy : MellinPolynomialEnergy s K) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (2+16384*K) * (1+Real.log (4*(X:ℝ)))^(s+1) ≤ (H : ℝ) → H ≤ X →
      (1/1024:ℝ)*(X:ℝ)*H/Real.log X ≤
        ∑ p ∈ mellinCentralPrimes X, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := by
  obtain ⟨C, hC, explicit⟩ := mellin_mangoldt_window_explicit hζ
  obtain ⟨X₀, central⟩ := mellin_central_primes_lower
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 8,
    loglim.eventually_ge_atTop (64*C+2)] with X hX₀ hX hlog₀
  intro H hsize hHX
  let L := 1 + Real.log (4 * (X : ℝ))
  let T := (X : ℝ)*L^3/(H : ℝ)
  let δ := (H : ℝ)/(4*(X : ℝ))
  let F (j : ℕ) : ℂ := mellinWindowPolynomial X δ T ((j : ℝ)/(4*(X : ℝ)))
  have hX8 : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 < (X : ℝ) := by linarith
  change 64*C + 2 ≤ Real.log (X : ℝ) at hlog₀
  have hlog0 : 0 < Real.log (X : ℝ) := by linarith
  have hlog₄ := Real.log_le_log hX0 (by linarith : (X : ℝ) ≤ 4*X)
  have hlogL : Real.log (X : ℝ) ≤ L := by dsimp [L]; linarith
  have hL : 2 ≤ L := by linarith
  have hCL : 64*C ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  change (2+16384*K)*L^(s+1) ≤ (H : ℝ) at hsize
  have hHL : 2*L^3 ≤ (H : ℝ) := by
    apply le_trans _ hsize
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by omega))
      (pow_nonneg hL0.le _) (by linarith)
  have hL3 : 2 ≤ L^3 := hL.trans (le_self_pow₀ (by linarith) (by decide))
  have hH4r : (4 : ℝ) ≤ H := by linarith
  have hH4 : 4 ≤ H := by exact_mod_cast hH4r
  have hH0 : 0 < (H : ℝ) := by linarith
  have hHXr : (H : ℝ) ≤ X := by exact_mod_cast hHX
  obtain ⟨hT, hTX, hE⟩ := grid_height_and_error hX0 hH0 hHXr hL hC
    (hlog0.le.trans hlog₄) (show Real.log (4*(X:ℝ)) ≤ L by dsimp [L]; linarith) hCL hHL
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 4*(X:ℝ))).2
    linarith
  have hsum : ∑ j ∈ range (4*X), ‖F j‖^2 ≤ K*(H:ℝ)*L^s :=
    energy X H hX hH4 hHX hT hTX
  let P := mellinCentralPrimes X
  let B := mellinBadPrimeRows X H F
  have hsub : B ⊆ P := filter_subset _ _
  have hbad : (B.card : ℝ)*Real.log X ≤ (X:ℝ)/32 := bad_rows_cost hX0.le hH0 hK.le hL0.le
    hlog0.le hlogL hsize ((mellin_bad_prime_rows_energy hX F).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity)))
  have hcard : ((P \ B).card : ℝ) + (B.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hcentral : (X:ℝ)/16 ≤ (P.card:ℝ)*Real.log X := central X hX₀
  rw [← hcard, add_mul] at hcentral
  have hgood : (X:ℝ)/32 ≤ ((P \ B).card:ℝ) * Real.log X := by linarith
  have hrow (p : ℕ) (hp : p ∈ P \ B) : (H:ℝ)/32 ≤
      ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := by
    obtain ⟨hpP, hpB⟩ := mem_sdiff.mp hp
    apply mellin_good_row_mass hX hH4 hpP F hpB
    obtain ⟨_, hlo, hhi⟩ := mellin_prime_row_center hpP
    have hj := (mellin_grid_index_spec hX hlo hhi).1
    let j := mellinPrimeRowIndex X p
    have ht : (j:ℝ)/(4*(X:ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity : (0:ℝ) < 4*X)).2
      exact_mod_cast (Finset.mem_range.mp hj).le
    exact (explicit (by linarith : 4 ≤ (X:ℝ)) hT hTX hδ0 hδ1
      (by positivity : 0 ≤ (j:ℝ)/(4*(X:ℝ))) ht).trans hE
  calc
    _ ≤ ((P \ B).card : ℝ) * ((H:ℝ)/32) := by
      apply (div_le_iff₀ hlog0).2
      nlinarith only [mul_le_mul_of_nonneg_right hgood hH0.le]
    _ = ∑ _p ∈ P \ B, (H:ℝ)/32 := by simp
    _ ≤ ∑ p ∈ P \ B, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := sum_le_sum hrow
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => sum_nonneg fun q _ => vonMangoldt_nonneg)

/-- Existential version accepting any proved energy constant. -/
theorem mellin_good_prime_rows_of_grid_energy (hζ : MellinZetaStrip)
    {s : ℕ} (hs : 2 ≤ s) (energy : ∃ K : ℝ, 0 < K ∧ MellinPolynomialEnergy s K) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^(s+1) ≤ (H : ℝ) → H ≤ X →
      (1/1024:ℝ)*(X:ℝ)*H/Real.log X ≤
        ∑ p ∈ mellinCentralPrimes X, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := by
  obtain ⟨K, hK, hE⟩ := energy
  exact ⟨2+16384*K, by positivity, mellin_good_prime_rows_with_constant hζ hs hK hE⟩

/-- At exponent eight the implicit length constant is absorbed by the twelfth
power of the logarithm. -/
theorem mellin_good_prime_rows_large_windows (hζ : MellinZetaStrip)
    (energy : ∃ K : ℝ, 0 < K ∧ MellinPolynomialEnergy 8 K) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (1+Real.log (4*(X:ℝ)))^12 ≤ (H : ℝ) → H ≤ X →
      (1/1024:ℝ)*(X:ℝ)*H/Real.log X ≤
        ∑ p ∈ mellinCentralPrimes X, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := by
  obtain ⟨A, _, rows⟩ := mellin_good_prime_rows_of_grid_energy hζ (by norm_num) energy
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rows, loglim.eventually_ge_atTop (max A 1),
    eventually_ge_atTop 2] with X hX hlog hX₂
  intro H hH hHX
  apply hX H _ hHX
  let L := 1+Real.log (4*(X:ℝ))
  have hxp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogL : Real.log (X:ℝ) ≤ L := by
    dsimp [L]
    linarith [Real.log_le_log hxp (by linarith : (X:ℝ) ≤ 4*X)]
  change max A 1 ≤ Real.log (X:ℝ) at hlog
  have hL := (le_max_right A 1).trans (hlog.trans hlogL)
  have ha := (le_max_left A 1).trans (hlog.trans hlogL)
  change A*L^9 ≤ (H:ℝ)
  calc
    _ ≤ L^3 * L^9 := mul_le_mul_of_nonneg_right
      (ha.trans (le_self_pow₀ hL (by decide))) (pow_nonneg (by linarith) _)
    _ = L^12 := by ring
    _ ≤ _ := hH

end
end GoldbachBridge.GRHTransfer
