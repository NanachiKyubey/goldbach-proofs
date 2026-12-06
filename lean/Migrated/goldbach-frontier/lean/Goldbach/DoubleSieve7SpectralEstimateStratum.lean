import Goldbach.DoubleSieve7SpectralEstimateApprox
import Goldbach.DoubleSieve7SpectralEstimateEnvelope
import Goldbach.DoubleSieve7SpectralEstimateNormalization
import Goldbach.DoubleSieve5TypeI2ShellTaperedTop

namespace Goldbach.DS7

open Finset Function DS5Plan DoubleSieve5TypeI2Shell
open scoped ContDiff

noncomputable section

open private polynomial_divisor_budget from Goldbach.DoubleSieve5TypeI2ShellTopMoment

def stratumVolume (i : ShellDivisorTuple) : ℕ := tripleProduct (shellMultiples i)

def retainedStratum (X : ℕ) (b : TwoSmoothBox) (i : ShellDivisorTuple)
    (W : ℕ → ℝ → ℝ → ℂ) (q a : ℕ) : ℂ :=
  onNumerator (fun _ _ u _ => project
    (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 W) u) q a 0

private theorem commonOffset_scale {X : ℕ} {r β : ℝ} (hx : 0 < x X) (hβ : β ∈ commonOffset X r) :
    x X * |β| ≤ 2 * x X ^ r := calc
  _ ≤ x X * (2 * x X ^ (-1 + r)) := mul_le_mul_of_nonneg_left (abs_le.mpr hβ) hx.le
  _ = 2 * x X ^ r := by
    rw [show x X * (2 * x X ^ (-1 + r)) = 2 * (x X * x X ^ (-1 + r)) by ring]
    nth_rw 1 [← Real.rpow_one (x X)]
    rw [← Real.rpow_add hx, show 1 + (-1 + r) = r by ring]

private theorem divisorEnvelope {X n : ℕ} (hn : (n : ℝ) ≤ x X ^ (4 : ℕ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x X ^ (4 : ℕ) → (n.divisors.card : ℝ) ≤ ρ) :
    (n.divisors.card : ℝ) ≤ ρ := by
  by_cases hn₀ : n = 0
  · simpa [hn₀] using hρ
  · exact h n (by omega) hn

set_option maxHeartbeats 1500000 in
/-- The fixed-stratum estimate on one modulus dyad. Its loss is uniform
on the common offset, and the projection and tail are paid separately. -/
theorem retained_stratum_dyad_bound (hP : PublishedKloostermanBoundWith (1 / 2))
    {r K ε a σ : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hr : 0 < r) (hr₀ : r < 1 / 400) (hrσ : r ≤ σ / 2)
    (hK : 1 ≤ K) (hε : 0 < ε) (hSmall : 130 * r + 10 * ε ≤ 1)
    (hfam : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (S : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (β η H : ℝ)
          (i : ShellDivisorTuple) (g : ℕ) (D : Finset ℕ),
        S ⊆ Icc X (Y X) → x X ^ a ≤ m S → 0 < η →
        b ∈ family X → FixedBox X b K → RetainedSides X b r → b.short ≤ x X ^ (1 / 4 - σ) →
        β ∈ commonOffset X r →
        g ∈ (stratumVolume i).divisors → i.1.1 ∣ g → (stratumVolume i : ℝ) ≤ x X ^ r →
        1 ≤ H → H ≤ Real.sqrt (x X) → x X ^ (1 / 2 - 2 * r) / 2 ≤ H →
        (∀ h ∈ D, H ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * H ∧ h.Coprime (stratumVolume i / g) ∧ g * h ≤ Q X) →
        let Z := x X ^ (130 * r + 10 * ε)
        (∑ h ∈ D, ∑ v ∈ reducedNumerators (g * h),
          spectrumMajorant S η ((v : ℝ) / (g * h : ℕ) + β) *
            ‖retainedStratum X b i (smoothedAmplitude X b E (x X ^ (-10 * r)) β) (g * h) v‖ ^ 2) ≤
          C * x X ^ 2 * (Z ^ 10 / η ^ 2) *
            (x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨Derv, hDerv⟩ := smoothedAmplitude_derivatives K r hK hr
  let M (j : ℕ) := max 0 (Derv j)
  obtain ⟨Ct, hCt, htail⟩ := projected_common_poisson_truncation M (fun _ => le_max_left _ _) hr
  obtain ⟨Cc, hCc, hcoeff⟩ := hfam ε hε
  obtain ⟨Cd, hCd, hder⟩ := commonPoissonCoeff_derivatives_upto_ten
  obtain ⟨Cp, hCp, hp⟩ := published_weightedPoissonMass_le hP ε hε
  let Cw := 1 + M 0
  let Cb := Cd * Cw * Cc
  have hMw : 0 ≤ M 0 := le_max_left _ _
  have hCb : 0 < Cb := by dsimp [Cb, Cw]; positivity
  let Cfix := 1 + Cc + Cb + (2 : ℝ) ^ 10 * Cb ^ 2 + (9 * K + 1)
  let Ce := 2 * Ct + 16 * K
  obtain ⟨Xd, _, hdiv⟩ := polynomial_divisor_budget hε
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 10 ε 2 hε
  obtain ⟨Xk, _, hk⟩ := ps_log_budget_of K (9 * r) 0 (by positivity)
  obtain ⟨Xb, _, hsmall⟩ := ps_log_budget_of Cfix ε 0 hε
  obtain ⟨Xp, _, hlarge⟩ := ps_log_budget_of 2 (2 * σ - 2 * r) 0 (by linarith)
  have hCfix : 0 ≤ Cfix := by dsimp [Cfix]; positivity
  let C := 4 * Cp * K ^ 2 + 2 * Ce ^ 2
  refine ⟨C, by dsimp [C, Ce]; positivity, max 4 (max Xd (max Xl (max Xk (max Xb Xp)))), by omega, ?_⟩
  intro X hX S b E β η H i g D hS hm hη hfamily hBox hside hshort hβ hgV hd hV hH hHX hHmin hD Z
  rcases i with ⟨⟨d₀, d₁, d₂⟩, t₁, t₂⟩
  let i : ShellDivisorTuple := ((d₀, d₁, d₂), t₁, t₂)
  let e₁ := d₁ * t₁
  let e₂ := d₂ * t₂
  let V := d₀ * e₁ * e₂
  let c := V / g
  let A := b.left / (e₁ : ℝ)
  let B := b.right / (e₂ : ℝ)
  let F := b.short / (d₀ : ℝ)
  let J := ⌈9 * K * F * x X ^ (25 * r)⌉₊
  let N := ⌊2 * F⌋₊
  let I := dividedShort X g 1 d₀ b
  let δ := x X ^ (-10 * r)
  let W := smoothedAmplitude X b E δ β
  let U := fun n => W (d₀ * n)
  let b₀ := fun n => b.c (d₀ * n)
  let R := commonRectangle X r A B H
  let v := commonPoissonCoeff R A B H b₀ U
  have hX₀ : 4 ≤ X := by omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hxp := zero_lt_one.trans_le hx
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK₀ := zero_lt_one.trans_le hK
  have hH₀ := zero_lt_one.trans_le hH
  have hlogX : 1 ≤ L X := SieveRangePieces.one_le_L (by omega)
  have hlog₀ := zero_le_one.trans hlogX
  have hXL : L X ≤ 2 * x X := by
    unfold L
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 2 * x X by positivity)]
  have hpow (u w : ℝ) (h : u ≤ w) : x X ^ u ≤ x X ^ w :=
    Real.rpow_le_rpow_of_exponent_le hx h
  change g ∈ V.divisors at hgV
  change d₀ ∣ g at hd
  change (V : ℝ) ≤ x X ^ r at hV
  obtain ⟨hgdvd, hV₀⟩ := Nat.mem_divisors.mp hgV
  have hVp : 0 < V := Nat.pos_of_ne_zero hV₀
  have hg : 0 < g := Nat.pos_of_mem_divisors hgV
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hVp hgdvd) hg
  have hgv := Nat.le_of_dvd hVp hgdvd
  have hd₀ : 0 < d₀ := Nat.pos_of_dvd_of_pos hd hg
  have he₁ : 0 < e₁ := by dsimp [V] at hVp; exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hVp)
  have he₂ : 0 < e₂ := by dsimp [V] at hVp; exact Nat.pos_of_mul_pos_left hVp
  have hV' : (d₀ : ℝ) * e₁ * e₂ ≤ x X ^ r := by simpa only [V, Nat.cast_mul] using hV
  obtain ⟨hA, hB, hFlo, hAX, hBX, _, hProd₁, hProd₂⟩ :=
    retained_divided_scales hx hK hr hBox hside hd₀ he₁ he₂ hV'
  have hA₁ : 1 ≤ A := (Real.one_le_rpow hx (by positivity : 0 ≤ 19 * r)).trans hA
  have hB₁ : 1 ≤ B := (Real.one_le_rpow hx (by positivity : 0 ≤ 19 * r)).trans hB
  have hA₀ := zero_lt_one.trans_le hA₁
  have hB₀ := zero_lt_one.trans_le hB₁
  have hKX : K ≤ x X ^ (9 * r) := by simpa [abs_of_nonneg hK₀.le] using hk X (by omega)
  have hF : 1 ≤ F := ((one_le_div hK₀).mpr hKX).trans hFlo
  have hF₀ := zero_lt_one.trans_le hF
  have hFb : F ≤ b.short := div_le_self (zero_le_one.trans hBox.1) (Nat.one_le_cast.mpr hd₀)
  have hFs := hFb.trans hshort
  have hFX₁ : F ≤ x X ^ (1 / 4 : ℝ) := hFs.trans (hpow _ _ (by linarith))
  have hFX := hFX₁.trans ((hpow _ 1 (by norm_num)).trans_eq (Real.rpow_one _))
  have hPF := shortModulusRatio_lower hxp hF₀ hHmin hFs
  have hXP : (2 : ℝ) ≤ x X ^ (2 * σ - 2 * r) := by simpa using hlarge X (by omega)
  have hFH : F ^ 2 ≤ H := (one_le_div (sq_pos_of_pos hF₀)).mp (by linarith)
  have hZ : 1 ≤ Z := Real.one_le_rpow hx (by positivity)
  have hZX : Z ≤ x X := (hpow _ 1 hSmall).trans_eq (Real.rpow_one _)
  have hZpos := zero_lt_one.trans_le hZ
  have hZr (u : ℝ) (hu : u ≤ 130 * r + 10 * ε) : x X ^ u ≤ Z := hpow u _ hu
  have hlogXε : 10 * L X ^ 2 ≤ x X ^ ε := by simpa using hlog X (by omega)
  have hL₂ : L X ^ 2 ≤ x X ^ ε := by nlinarith only [hlogXε, sq_nonneg (L X)]
  have hlogZ : 10 * L X ≤ Z :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hlogX (by decide : (2 : ℕ) ≠ 0)) (by norm_num)).trans
      (hlogXε.trans (hZr ε (by linarith)))
  have hfix : Cfix ≤ x X ^ ε := by simpa [abs_of_nonneg hCfix] using hsmall X (by omega)
  have hCcoeff : Cc ≤ x X ^ ε := by dsimp [Cfix] at hfix; nlinarith only [hfix, hCb, sq_nonneg Cb, hK]
  have hCbX : Cb ≤ x X ^ ε := by dsimp [Cfix] at hfix; nlinarith only [hfix, hCc, sq_nonneg Cb, hK]
  have hCbX₂ : 2 ^ (10 : ℕ) * Cb ^ 2 ≤ x X ^ ε := by dsimp [Cfix] at hfix; nlinarith only [hfix, hCc, hCb, hK]
  have hJbase : 1 ≤ 9 * K * F * x X ^ (25 * r) := by
    have h := one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow hx (by positivity : 0 ≤ 25 * r))
    nlinarith only [mul_le_mul (show 1 ≤ 9 * K by linarith) h zero_le_one (by positivity)]
  have hJ : 0 < J := Nat.cast_pos.mp <| zero_lt_one.trans_le (hJbase.trans (Nat.le_ceil _))
  have hJF : (J : ℝ) ≤ Z * F := calc
    _ ≤ 9 * K * F * x X ^ (25 * r) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (9 * K + 1) * (F * x X ^ (25 * r)) := by
      have := one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow hx (by positivity : 0 ≤ 25 * r))
      linarith only [this]
    _ ≤ x X ^ ε * (F * x X ^ (25 * r)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [Cfix] at hfix
      nlinarith only [hfix, hCc, hCb, sq_nonneg Cb]
    _ = x X ^ (25 * r + ε) * F := by rw [Real.rpow_add hxp]; ring
    _ ≤ Z * F := mul_le_mul_of_nonneg_right (hZr _ (by linarith)) hF₀.le
  have hJX : (J : ℝ) ≤ x X ^ (4 : ℕ) :=
    hJF.trans ((mul_le_mul hZX hFX hF₀.le hxp.le).trans (by rw [← pow_two]; exact pow_le_pow_right₀ hx (by decide)))
  have hlow (n : ℕ) (hn : n ∈ I) : F ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * F ∧ d₀ * n ∈ dyad X b.short := by
    have ha := ((mem_dividedShort hd₀ (one_dvd (g / d₀))).mp hn).1
    have hrange := (mem_filter.mp ha).2
    have hdR : 0 < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
    refine ⟨(div_le_iff₀ hdR).mpr ?_, ?_, ha⟩
    · simpa [Nat.cast_mul, mul_comm] using hrange.1
    · rw [← mul_div_assoc, le_div_iff₀ hdR]
      simpa [Nat.cast_mul, mul_comm] using hrange.2.le
  have hN : (N : ℝ) ≤ 2 * F := Nat.floor_le (by positivity)
  have hI : I ⊆ Icc 1 N := fun n hn => mem_Icc.mpr
    ⟨Nat.one_le_cast.mp (hF.trans (hlow n hn).1), Nat.le_floor (hlow n hn).2.1⟩
  have hcn : (c : ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Nat.div_le_self V g)).trans (hV.trans (hZr r (by linarith)))
  have hHInv : x X / H ^ 2 ≤ 4 * x X ^ (4 * r) := by
    have hpowH : (x X ^ (1 / 2 - 2 * r) / 2) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) hHmin 2
    have hbnd : x X ^ (1 - 4 * r) / 4 = (x X ^ (1 / 2 - 2 * r) / 2) ^ 2 := by
      rw [div_pow, ← Real.rpow_mul_natCast hxp.le]
      norm_num
      rw [show (1 / 2 - 2 * r) * 2 = 1 - 4 * r by ring]
    calc
      _ ≤ x X / (x X ^ (1 - 4 * r) / 4) := div_le_div_of_nonneg_left hxp.le (by positivity) (hbnd.trans_le hpowH)
      _ = _ := by
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
        congr 1
        nth_rw 1 [← Real.rpow_one (x X)]
        rw [← Real.rpow_sub hxp, show 1 - (1 - 4 * r) = 4 * r by ring]
  have hDiv (n : ℕ) (hn : 0 < n) (hn₄ : (n : ℝ) ≤ x X ^ (4 : ℕ)) :=
    hdiv X (by omega) n hn hn₄
  have hSc := spectralDyadScales_of_ranges hX₀ hε.le hH hHX hF hFH hZ hZX hc hcn hJ hJF hI hN
    (fun n hn => (hlow n hn).1) (hHInv.trans (mul_le_mul_of_nonneg_left (hZr _ (by linarith)) (by norm_num)))
    hlogZ (hZr _ (by linarith)) (fun n hn hn₄ => (hDiv n hn hn₄).trans (hZr _ (by linarith)))
  have hWc (n : ℕ) : ContDiff ℝ ∞ (uncurry (W n)) := smoothedAmplitude_contDiff X b E δ β n
  have hWsp (n : ℕ) (u w : ℝ) (h : u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ w ∉ Set.Icc (1 / 2 : ℝ) 3) :
      W n u w = 0 := smoothedAmplitude_support hδ (zero_lt_one.trans_le hBox.2.1)
        (zero_lt_one.trans_le hBox.2.2.1) n u w h
  have hWder (n j : ℕ) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ M j * x X ^ (11 * r * j) * L X ^ 2 :=
    (hDerv X b E β (by omega) hBox hside (commonOffset_scale hxp hβ) n j p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _))
  have hWabs (n : ℕ) (u w : ℝ) : ‖W n u w‖ ≤ Cw * x X ^ ε := by
    have h := hWder n 0 (u, w)
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, Function.uncurry] at h
    exact h.trans (mul_le_mul (le_add_of_nonneg_left (by norm_num)) hL₂ (sq_nonneg _) (by dsimp [Cw]; positivity))
  have hb₀ (n : ℕ) (hn : n ∈ I) : ‖b₀ n‖ ≤ Cc * x X ^ ε :=
    (hcoeff X b (by omega) hfamily).1 _ (hlow n hn).2.2
  have hJDiv (k : ℤ) (hkJ : k ∈ shortNumerators J) : (k.natAbs.divisors.card : ℝ) ≤ x X ^ ε :=
    divisorEnvelope ((Nat.cast_le.mpr (intAbs_le_of_mem_shortNumerators hkJ)).trans hJX)
      (by positivity) hDiv
  have hvc (n : ℕ) (hn : n ∈ I) (k : ℤ) (hkJ : k ∈ shortNumerators J) :
      ContDiff ℝ ∞ (v n k) ∧ ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
        ‖iteratedFDeriv ℝ j (v n k) u‖ ≤ (Cb * x X ^ (3 * ε)) * (x X ^ (12 * r)) ^ j := by
    obtain ⟨hs, hd⟩ := hder X r A B H (Cw * x X ^ ε) (Cc * x X ^ ε) (x X ^ ε) b₀ U I J hx hr.le
      hA₀ hB₀ hH₀ (by positivity) (by positivity) (by positivity) (fun n => (hWc _).continuous)
      (fun n => hWsp _) (fun n => hWabs _) hb₀ hJDiv n hn k hkJ
    refine ⟨hs, fun j hj u hu => (hd j hj u hu).trans_eq ?_⟩
    dsimp only [Cb]
    rw [show 3 * ε = ε + ε + ε by ring, Real.rpow_add hxp, Real.rpow_add hxp]
    ring
  have hPair (n₁ : ℕ) (hn₁ : n₁ ∈ I) (n₂ : ℕ) (hn₂ : n₂ ∈ I)
      (p : ℤ × ℤ) (hp₀ : p ∈ shortNumerators J ×ˢ shortNumerators J) :
      ContDiff ℝ ∞ (fun u => v n₁ p.1 u * (starRingEnd ℂ) (v n₂ p.2 u)) ∧
      ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
        ‖iteratedFDeriv ℝ j (fun w => v n₁ p.1 w * (starRingEnd ℂ) (v n₂ p.2 w)) u‖ ≤ Z := by
    obtain ⟨h₁, hd₁⟩ := hvc n₁ hn₁ p.1 (mem_product.mp hp₀).1
    obtain ⟨h₂, hd₂⟩ := hvc n₂ hn₂ p.2 (mem_product.mp hp₀).2
    refine ⟨h₁.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h₂), fun j hj u hu => ?_⟩
    calc
      _ ≤ (2 : ℝ) ^ j * ((Cb * x X ^ (3 * ε)) * (Cb * x X ^ (3 * ε))) * (x X ^ (12 * r)) ^ j :=
        norm_modulus_product_derivative_le h₁ h₂ (by positivity) (by positivity)
          (fun k hk => hd₁ k (hk.trans hj) u hu) (fun k hk => hd₂ k (hk.trans hj) u hu)
      _ ≤ (2 : ℝ) ^ (10 : ℕ) * ((Cb * x X ^ (3 * ε)) * (Cb * x X ^ (3 * ε))) * (x X ^ (12 * r)) ^ (10 : ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
          (pow_le_pow_right₀ (Real.one_le_rpow hx (by positivity)) hj) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (10 : ℕ) * Cb ^ 2) * x X ^ (6 * ε) * x X ^ (120 * r) := by
        rw [← Real.rpow_mul_natCast hxp.le, show 6 * ε = 3 * ε + 3 * ε by ring, Real.rpow_add hxp]
        push_cast
        rw [show 12 * r * 10 = 120 * r by ring]
        ring
      _ ≤ Z := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbX₂ (by positivity)) (by positivity)).trans ?_
        rw [← Real.rpow_add hxp, ← Real.rpow_add hxp]
        exact hZr _ (by linarith)
  have hm₀ : 0 < m S := (Real.rpow_pos_of_pos hxp _).trans_le hm
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos.mp hm₀)
  have hMass := hp X g c J N S I H A B F Z η β v hS hne hη hg hSc hPair
  have hABF : A * B * F ≤ K * x X / (V : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hVp)).mpr
    have hh : (V : ℝ) * A * B * F ≤ K * x X := by simpa only [V, Nat.cast_mul] using hProd₂
    nlinarith only [hh]
  have hmain : weightedPoissonMass g c J H A B η β S I v ≤
        (2 * Cp * K ^ 2) * x X ^ 2 * (Z ^ 10 / η ^ 2) *
          (x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ)) := by
    have hBase := poisson_lift_normalization_le hVp hgv hH₀ (by positivity) hABF
    have hmS : 1 / m S ≤ x X ^ (-a) := by
      rw [Real.rpow_neg hxp.le]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < x X ^ a) hm
    have hHinv : H⁻¹ ≤ 2 * x X ^ (-(1 / 4) : ℝ) := calc
      _ ≤ (x X ^ (1 / 2 - 2 * r) / 2)⁻¹ := inv_anti₀ (by positivity) hHmin
      _ = 2 * x X ^ (-(1 / 2 - 2 * r)) := by rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hxp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ _ (by linarith)) (by norm_num)
    have hPsave := shortModulusRatio_saving hx hF₀ hHmin hFs hrσ
    rw [show -(1 / 2 : ℝ) * σ = -σ / 2 by ring] at hPsave
    have hTwo : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr (by norm_num)
    have hPsave' : (H / F ^ 2) ^ (-(1 / 2) : ℝ) ≤ 2 * x X ^ (-σ / 2) :=
      hPsave.trans (mul_le_mul_of_nonneg_right hTwo (by positivity))
    have hLoss : 1 / m S + H⁻¹ + (H / F ^ 2) ^ (-(1 / 2) : ℝ) ≤
        2 * (x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ)) := by
      linarith only [hmS, hHinv, hPsave', Real.rpow_nonneg hxp.le (-a)]
    calc
      _ ≤ _ := hMass
      _ = Cp * ((g : ℝ) * (A * B / H) ^ 2 * (H ^ 2 * F ^ 2)) * (Z ^ 10 / η ^ 2) *
          (1 / m S + H⁻¹ + (H / F ^ 2) ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ Cp * (K * x X) ^ 2 * (Z ^ 10 / η ^ 2) *
          (2 * (x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ))) := by
        gcongr
      _ = _ := by ring
  have hIcard : (I.card : ℝ) ≤ 2 * F :=
    (Nat.cast_le.mpr (show I.card ≤ N by simpa [Nat.card_Icc] using card_le_card hI)).trans hN
  have hZcoeff (n : ℕ) (hn : n ∈ I) : ‖b₀ n‖ ≤ Z := calc
    _ ≤ Cc * x X ^ ε := hb₀ n hn
    _ ≤ x X ^ ε * x X ^ ε := mul_le_mul_of_nonneg_right hCcoeff (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hxp]; exact hZr _ (by linarith)
  have hZval (n : ℕ) (hn : n ∈ I) (k : ℤ) (hk : k ∈ shortNumerators J) (u : ℝ)
      (hu : u ∈ Set.Icc (0 : ℝ) 4) : ‖v n k u‖ ≤ Z := calc
    _ ≤ Cb * x X ^ (3 * ε) := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using (hvc n hn k hk).2 0 (by decide) u hu
    _ ≤ x X ^ ε * x X ^ (3 * ε) := mul_le_mul_of_nonneg_right hCbX (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hxp]; exact hZr _ (by linarith)
  let Er := Ce * x X ^ (1 / 4 + 4 * r) * Z ^ 4
  let T (h a : ℕ) := retainedStratum X b i W (g * h) a
  have hApprox (h : ℕ) (hh : h ∈ D) (a₀ : ℕ) (ha₀ : a₀ ∈ reducedNumerators (g * h)) :
      ‖T h a₀ - ((A * B / h : ℝ) : ℂ) * dyadPoissonSum c J H I v h a₀‖ ≤ Er := by
    obtain ⟨h₁, h₂, hCop, hq⟩ := hD h hh
    change h.Coprime c at hCop
    have hh₀ : 0 < h := Nat.cast_pos.mp (hH₀.trans_le h₁)
    let : NeZero h := ⟨hh₀.ne'⟩
    let : NeZero (g * h) := ⟨(Nat.mul_pos hg hh₀).ne'⟩
    have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh₀
    have hh₁ : (1 : ℝ) ≤ h := hH.trans h₁
    have hhX : (h : ℝ) ≤ x X :=
      Nat.cast_le.mpr ((Nat.le_mul_of_pos_left h hg).trans (q_le_X (by omega) hq))
    have hDy : (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
      constructor
      · exact (le_div_iff₀ hH₀).mpr (by linarith)
      · exact (div_le_iff₀ hH₀).mpr (by linarith)
    have haInv : (x X)⁻¹ ≤ A / (h : ℝ) := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one hhR hhX).trans (div_le_div_of_nonneg_right hA₁ hhR.le)
    have hbInv : (x X)⁻¹ ≤ B / (h : ℝ) := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one hhR hhX).trans (div_le_div_of_nonneg_right hB₁ hhR.le)
    have hABh : A * B / (h : ℝ) ≤ x X ^ 2 :=
      (div_le_self (by positivity) hh₁).trans (by rw [pow_two]; gcongr)
    have hFreq (p : ℤ × ℤ) (hp₀ : p ∈ R) (_ : p.1 * p.2 ≠ 0) : p.1 * p.2 ∈ shortNumerators J := by
      have hProd : x X / K ≤ (V : ℝ) * A * B * F := by simpa only [V, Nat.cast_mul] using hProd₁
      have hp₁ := commonRectangle_frequencies hx hK₀ hA₀ hB₀ hF₀ hH₀ hHX hV hProd hp₀
      have hp₂ := abs_le.mp (hp₁.trans (Nat.le_ceil _ : _ ≤ (J : ℝ)))
      exact mem_Icc.mpr ⟨by exact_mod_cast hp₂.1, by exact_mod_cast hp₂.2⟩
    have ha : a₀.Coprime (g * h) := (mem_filter.mp ha₀).2
    let u := ZMod.unitOfCoprime a₀ ha
    let Fq (v₀ : (ZMod (g * h))ˣ) := ((A * B / h : ℝ) : ℂ) *
      shortPoissonSum c I (shortNumerators J) ((h : ℝ) / H) v (ZMod.unitsMap (dvd_mul_left h g) v₀ : ZMod h)
    have heq₁ : T h a₀ = project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) u := by
      simp only [T, retainedStratum, onNumerator, dif_pos (NeZero.ne (g * h)), dif_pos ha, i, u]
    have heq₂ : Fq u = ((A * B / h : ℝ) : ℂ) * dyadPoissonSum c J H I v h a₀ := by
      exact congrArg (((A * B / h : ℝ) : ℂ) * ·) (dyadPoissonSum_unitsMap ha H I v)
    have htail₀ := htail X g h d₀ d₁ d₂ t₁ t₂ b W H (shortNumerators J) hgdvd hCop hd hH₀ hDy hx
      haInv hbInv hABh hlog₀ hXL hWc hWsp hWder hFreq u
    have htail₁ : ‖T h a₀ - project Fq u‖ ≤ (2 * Ct) * x X ^ (-48 : ℝ) := by
      rw [heq₁]
      have hs : (∑ n ∈ I.filter (fun n => n.Coprime h), ‖b₀ n‖) ≤ 2 * F * Z := calc
        _ ≤ ∑ _n ∈ I, Z := by
          refine (sum_le_sum fun n hn => hZcoeff n (mem_filter.mp hn).1).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hZpos.le)
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
      calc
        _ ≤ _ := htail₀
        _ ≤ Ct * x X ^ (-50 : ℝ) * (2 * F * Z) := by gcongr
        _ ≤ Ct * x X ^ (-50 : ℝ) * (2 * x X * x X) := by gcongr
        _ = _ := by
          rw [show 2 * x X * x X = 2 * x X ^ (2 : ℝ) by rw [Real.rpow_two]; ring]
          rw [show Ct * x X ^ (-50 : ℝ) * (2 * x X ^ (2 : ℝ)) =
            2 * Ct * (x X ^ (-50 : ℝ) * x X ^ (2 : ℝ)) by ring, ← Real.rpow_add hxp]
          norm_num
    have hMean := norm_project_dyad_sub_le hCop I ((h : ℝ) / H) v (P := A * B / h) (by positivity)
      hZpos.le (fun n _ => by simp [v, commonPoissonCoeff, dualCoefficient])
      (fun n hn k hk => hZval n hn k hk _ ⟨by linarith [hDy.1], by linarith [hDy.2]⟩) u
    have hτ := (hDiv h hh₀ (hhX.trans (le_self_pow₀ hx (by decide)))).trans (hZr _ (by linarith))
    have hABF₀ : A * B * F ≤ K * x X :=
      hABF.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr hVp))
    have hInv₂ : x X / (h : ℝ) ^ 2 ≤ 4 * x X ^ (4 * r) :=
      (div_le_div_of_nonneg_left hxp.le (sq_pos_of_pos hH₀) (by gcongr)).trans hHInv
    have hMean' : ‖project Fq u - Fq u‖ ≤ (16 * K) * x X ^ (1 / 4 + 4 * r) * Z ^ 4 := calc
      _ ≤ _ := hMean
      _ ≤ A * B / (h : ℝ) * (2 * F) * Z * (2 * J * Z ^ 2) / h := by gcongr
      _ = 4 * (A * B * F) / (h : ℝ) ^ 2 * (J : ℝ) * Z ^ 3 := by ring
      _ ≤ 4 * (K * x X) / (h : ℝ) ^ 2 * (Z * F) * Z ^ 3 := by gcongr
      _ = 4 * K * (x X / (h : ℝ) ^ 2) * F * Z ^ 4 := by ring
      _ ≤ 4 * K * (4 * x X ^ (4 * r)) * x X ^ (1 / 4 : ℝ) * Z ^ 4 := by gcongr
      _ = _ := by rw [Real.rpow_add hxp]; ring
    have hTail' : (2 * Ct) * x X ^ (-48 : ℝ) ≤ (2 * Ct) * x X ^ (1 / 4 + 4 * r) * Z ^ 4 :=
      ((mul_le_mul_of_nonneg_left (hpow _ _ (by linarith)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ)))
    rw [← heq₂]
    calc
      _ = ‖(T h a₀ - project Fq u) + (project Fq u - Fq u)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ (2 * Ct) * x X ^ (-48 : ℝ) + (16 * K) * x X ^ (1 / 4 + 4 * r) * Z ^ 4 := add_le_add htail₁ hMean'
      _ ≤ _ := (add_le_add hTail' le_rfl).trans_eq (by dsimp [Er, Ce]; ring)
  refine (weightedDyad_le_of_approx hg hH₀ hη hne hD v T hApprox).trans ?_
  have hErrPow : Er ^ 2 * x X ≤ Ce ^ 2 * x X ^ 2 * Z ^ 10 * x X ^ (-(1 / 4) : ℝ) := calc
    _ = Ce ^ 2 * (x X ^ (1 / 4 + 4 * r)) ^ (2 : ℕ) * x X * Z ^ 8 := by dsimp [Er]; ring
    _ = Ce ^ 2 * x X ^ (3 / 2 + 8 * r) * Z ^ 8 := by
      rw [← Real.rpow_mul_natCast hxp.le, show (1 / 4 + 4 * r) * ((2 : ℕ) : ℝ) = 1 / 2 + 8 * r by push_cast; ring]
      nth_rw 2 [← Real.rpow_one (x X)]
      rw [mul_assoc (Ce ^ 2), ← Real.rpow_add hxp, show 1 / 2 + 8 * r + 1 = 3 / 2 + 8 * r by ring]
    _ ≤ Ce ^ 2 * x X ^ (2 - 1 / 4 : ℝ) * Z ^ 10 := by
      have h := hpow (3 / 2 + 8 * r) (2 - 1 / 4) (by linarith)
      have hz : Z ^ 8 ≤ Z ^ 10 := pow_le_pow_right₀ hZ (by decide)
      gcongr
    _ = _ := by rw [show (2 - 1 / 4 : ℝ) = 2 + -(1 / 4) by ring,
      Real.rpow_add hxp, Real.rpow_two]; ring
  let Ls := x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ)
  have hErr : 2 * Er ^ 2 / η ^ 2 * x X ≤ 2 * Ce ^ 2 * x X ^ 2 * (Z ^ 10 / η ^ 2) * Ls := by
    have hLs : x X ^ (-(1 / 4) : ℝ) ≤ Ls := le_add_of_nonneg_left (by positivity)
    calc
      _ = (2 / η ^ 2) * (Er ^ 2 * x X) := by ring
      _ ≤ (2 / η ^ 2) * (Ce ^ 2 * x X ^ 2 * Z ^ 10 * Ls) := by
        refine mul_le_mul_of_nonneg_left (hErrPow.trans ?_) (by positivity)
        gcongr
      _ = _ := by ring
  exact (add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) hErr).trans_eq (by dsimp [C, Ls]; ring)

end

end Goldbach.DS7
