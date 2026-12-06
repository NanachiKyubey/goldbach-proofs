import Goldbach.DoubleSieve5TypeI2ShellPoissonTruncation
import Goldbach.DoubleSieve5TypeI2ShellPoissonScales
import Goldbach.SieveRangeLevelsAuxFourier

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan DoubleSieve5Poisson
open scoped Classical ContDiff

noncomputable section

private theorem polynomial_divisor_budget {η : ℝ} (hη : 0 < η) :
    sr2Eventually fun X => ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x X ^ (4 : ℕ) →
      (n.divisors.card : ℝ) ≤ x X ^ η := by
  obtain ⟨X₀, h₀, h⟩ := sr_divisor_budget_of (η / 4) (by positivity)
  refine ⟨X₀, h₀, fun X hX n hn hn' => ?_⟩
  have hx : 0 ≤ x X := by unfold x; positivity
  have hpow : X ≤ X ^ (4 : ℕ) := Nat.le_self_pow (by decide) _
  have hn₄ : n ≤ X ^ (4 : ℕ) := by unfold x at hn'; exact_mod_cast hn'
  have ht := h (X ^ 4) (hX.trans hpow) n hn (hn₄.trans (by omega))
  have he : x (X ^ 4) ^ (η / 4) = x X ^ η := by
    rw [show x (X ^ 4) = x X ^ (4 : ℕ) by simp [x], ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  exact ht.trans_eq he

private theorem card_dividedShort_le_Y {X q h d : ℕ} {b : TwoSmoothBox} (hd : 0 < d) :
    (dividedShort X q h d b).card ≤ Y X := by
  have hs : (dividedShort X q h d b).card ≤ (Icc 1 (Y X)).card := by
    refine Finset.card_le_card_of_injOn (d * ·) (fun n hn => ?_) (fun n _ j _ he => ?_)
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).2.1).1
    · exact Nat.eq_of_mul_eq_mul_left hd he
  simpa [Nat.card_Icc] using hs

private theorem top_moment_compare {X q h J : ℕ} [NeZero q] [NeZero h]
    {K r η ε F P U₀ S C : ℝ} (hx : 1 ≤ x X) (hK : 1 ≤ K) (hr : 0 < r)
    (hηε : 14 * η ≤ ε) (hF : 0 < F) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hlift : (q.totient : ℝ) / h.totient * h ≤ (q : ℝ) * x X ^ η)
    (hPF : P * F ≤ K * x X ^ (1 / 2 + r))
    (hJ : 1 + 2 * (J : ℝ) / F ≤ (1 + 4 * K) * x X ^ (25 * r))
    (hshort : 1 + F ^ 4 / (h : ℝ) ≤ x X ^ (2 * r) * (1 + S ^ 4 / Real.sqrt (x X))) :
    C * ((q.totient : ℝ) / h.totient) * (h : ℝ) * (P * F) ^ 4 *
        (1 + 2 * J / F) ^ 5 * (1 + F ^ 4 / h) * (U₀ * x X ^ (3 * η)) ^ 4 * x X ^ η ≤
      (C * K ^ 4 * (1 + 4 * K) ^ 5 * U₀ ^ 4) * q *
        x X ^ (2 + 180 * r + ε) * (1 + S ^ 4 / Real.sqrt (x X)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hs : 0 ≤ 1 + S ^ 4 / Real.sqrt (x X) := by positivity
  let G := 1 + S ^ 4 / Real.sqrt (x X)
  calc
    _ = C * ((q.totient : ℝ) / h.totient * h) * (P * F) ^ 4 *
        (1 + 2 * (J : ℝ) / F) ^ 5 * (1 + F ^ 4 / h) * (U₀ * x X ^ (3 * η)) ^ 4 * x X ^ η := by ring
    _ ≤ C * ((q : ℝ) * x X ^ η) * (K * x X ^ (1 / 2 + r)) ^ 4 *
        ((1 + 4 * K) * x X ^ (25 * r)) ^ 5 * (x X ^ (2 * r) * G) *
        (U₀ * x X ^ (3 * η)) ^ 4 * x X ^ η := by gcongr
    _ = (C * K ^ 4 * (1 + 4 * K) ^ 5 * U₀ ^ 4) * q *
        (x X ^ η * x X ^ ((1 / 2 + r) * 4) * x X ^ (25 * r * 5) *
          x X ^ (2 * r) * x X ^ (3 * η * 4) * x X ^ η) * G := by
      simp only [mul_pow, ← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat]
      ring
    _ = (C * K ^ 4 * (1 + 4 * K) ^ 5 * U₀ ^ 4) * q * x X ^ (2 + 131 * r + 14 * η) * G := by
      simp only [← Real.rpow_add hx₀]
      congr 2
      congr 1
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hr, hηε])

set_option maxHeartbeats 850000 in
/-- The smooth retained Poisson stratum has a fourth moment on all unit
numerators, with the short scale and the allowable shell losses exposed. -/
theorem ds5_top_fourth_smooth : TopFourthSmooth := by
  intro r K ε family Derv hr hr' hK hε hfamily
  let η := min (ε / 20) (1 : ℝ)
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηε : 14 * η ≤ ε := by have h := min_le_left (ε / 20) (1 : ℝ); linarith only [h, hε]
  let M (i : ℕ) := max (Derv i) 0
  obtain ⟨Cc, hCc, hcoeff⟩ := hfamily η hη
  obtain ⟨Ct, hCt, htail⟩ := dividedShort_truncation M (fun i => le_max_right _ _) hr
  obtain ⟨Cm, hCm, hmoment⟩ := project_fraction_fourth η 4 hη (by norm_num)
  obtain ⟨Xd, _, hd⟩ := polynomial_divisor_budget hη
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 1 η 2 hη
  obtain ⟨Xk, _, hk⟩ := ps_log_budget_of (2 * K ^ 2) 1 0 (by norm_num)
  obtain ⟨Xf, _, hf⟩ := ps_log_budget_of K (9 * r) 0 (by positivity)
  obtain ⟨Xh, _, hsmall⟩ := ps_log_budget_of 2 (1 / 2 - 2 * r) 0 (by linarith only [hr'])
  let U₀ := 72 * Cc * (1 + M 0)
  let E := 2 * Ct * Cc
  let C₀ := Cm * K ^ 4 * (1 + 4 * K) ^ 5 * U₀ ^ 4
  have hU₀ : 0 < U₀ := by dsimp [U₀]; positivity [show 0 ≤ M 0 from le_max_right _ _]
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨8 * (C₀ + 16 * E ^ 4), by positivity, max 3 (max Xd (max Xl (max Xk (max Xf Xh)))),
    by omega, ?_⟩
  intro X hX b q d₀ d₁ d₂ t₁ t₂ _ W hb hBox hq hqQ hd₀ hd₁ hd₂ ht₁ ht₂ hproduct hleft hright hside hW hS hder
  have hX₃ : 3 ≤ X := by omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hK₀ := zero_lt_one.trans_le hK
  let e₁ := d₁ * t₁
  let e₂ := d₂ * t₂
  let V := d₀ * e₁ * e₂
  let A := b.left / (e₁ : ℝ)
  let B := b.right / (e₂ : ℝ)
  let F := b.short / (d₀ : ℝ)
  let h := q / q.gcd V
  let P := A * B / (h : ℝ)
  let T := x X ^ (12 * r)
  let S := dualRectangle (T / (A / h)) (T / (B / h))
  let I := dividedShort X q h d₀ b
  let J := ⌈K * F * x X ^ (25 * r)⌉₊
  let f (n : ℕ) (p : ℤ × ℤ) :=
    b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)
  let c := poissonFractionCoeffs I S J f
  have hq₀ := NeZero.pos q
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hd₀p := Nat.pos_of_dvd_of_pos hd₀ hq₀
  have hd₁p := Nat.pos_of_dvd_of_pos hd₁ hq₀
  have hd₂p := Nat.pos_of_dvd_of_pos hd₂ hq₀
  have he₁ : 0 < e₁ := Nat.mul_pos hd₁p (Nat.pos_of_dvd_of_pos ht₁ (Nat.div_pos (Nat.le_of_dvd hq₀ hd₁) hd₁p))
  have he₂ : 0 < e₂ := Nat.mul_pos hd₂p (Nat.pos_of_dvd_of_pos ht₂ (Nat.div_pos (Nat.le_of_dvd hq₀ hd₂) hd₂p))
  have hV₀ : 0 < V := Nat.mul_pos (Nat.mul_pos hd₀p he₁) he₂
  have hV : (d₀ : ℝ) * e₁ * e₂ ≤ x X ^ r := by
    dsimp [e₁, e₂]
    push_cast
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hproduct.le
  have hVr : (V : ℝ) ≤ x X ^ r := by simpa only [V, Nat.cast_mul] using hV
  obtain ⟨hhlo, hhhi, hdiv⟩ := retained_reduced_modulus hx hq hqQ hV₀ hVr
  change x X ^ (1 / 2 - 2 * r) < (h : ℝ) at hhlo
  change (h : ℝ) ≤ Real.sqrt (x X) at hhhi
  change h ∣ q at hdiv
  have hh2 : 2 ≤ h := by
    have h₁ : (2 : ℝ) ≤ x X ^ (1 / 2 - 2 * r) := by simpa using hsmall X (by omega)
    exact Nat.cast_le.mp (h₁.trans hhlo.le)
  have hh₀ : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  let : NeZero h := ⟨by omega⟩
  have hhX : (h : ℝ) ≤ x X := hhhi.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hx4 : x X ≤ x X ^ (4 : ℕ) := by
    calc
      x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ x X ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_natCast _ _
  have hh4 : (h : ℝ) ≤ x X ^ (4 : ℕ) := hhX.trans hx4
  have hsides : RetainedSides X b r := ⟨hleft, hright, hside⟩
  obtain ⟨ha₁, hb₁, hf₁, haX, hbX, hfX, hprod₁, hprod₂⟩ :=
    retained_divided_scales hx hK hr hBox hsides hd₀p he₁ he₂ hV
  change x X ^ (19 * r) ≤ A at ha₁
  change x X ^ (19 * r) ≤ B at hb₁
  change x X ^ (9 * r) / K ≤ F at hf₁
  change A ≤ x X at haX
  change B ≤ x X at hbX
  change F ≤ K * x X at hfX
  have hlower : 1 ≤ x X ^ (19 * r) := Real.one_le_rpow hx (by positivity)
  have ha1 : 1 ≤ A := hlower.trans ha₁
  have hb1 : 1 ≤ B := hlower.trans hb₁
  have ha₀ := zero_lt_one.trans_le ha1
  have hb₀ := zero_lt_one.trans_le hb1
  have hf1 : 1 ≤ F := by
    refine ((one_le_div hK₀).2 ?_).trans hf₁
    simpa [abs_of_nonneg hK₀.le] using hf X (by omega)
  have hf₀ := zero_lt_one.trans_le hf1
  have hp₀ : 0 ≤ P := by dsimp [P]; positivity
  have hpX : P ≤ x X ^ 2 := by
    refine (div_le_self (mul_nonneg ha₀.le hb₀.le) (show 1 ≤ (h : ℝ) by exact_mod_cast (show 1 ≤ h by omega))).trans ?_
    rw [pow_two]
    exact mul_le_mul haX hbX hb₀.le hx₀.le
  have haInv : (x X)⁻¹ ≤ A / (h : ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hh₀ hhX).trans
      (div_le_div_of_nonneg_right ha1 hh₀.le)
  have hbInv : (x X)⁻¹ ≤ B / (h : ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hh₀ hhX).trans
      (div_le_div_of_nonneg_right hb1 hh₀.le)
  have hg₀ := Nat.gcd_pos_of_pos_left V hq₀
  have hcop : (V / q.gcd V).Coprime h := (Nat.coprime_div_gcd_div_gcd hg₀).symm
  let u : (ZMod h)ˣ := ZMod.unitOfCoprime _ hcop
  let z := (-1 : (ZMod h)ˣ) * u⁻¹
  have hhD : h ∣ q / d₀ := ds5_reduced_modulus_dvd hd₀ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hI : I ⊆ shortDenominators h F := Finset.filter_subset _ _
  have hJ₀ : 1 ≤ K * F * x X ^ (25 * r) := by
    have hp := Real.one_le_rpow hx (show 0 ≤ 25 * r by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hf1) hp
  have hJ1 : 1 ≤ J := Nat.one_le_cast.mp (hJ₀.trans (Nat.le_ceil _))
  have hJupper : (J : ℝ) ≤ 2 * (K * F * x X ^ (25 * r)) := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hJ₀)
    change (J : ℝ) < K * F * x X ^ (25 * r) + 1 at h
    linarith only [h, hJ₀]
  have hKX : 2 * K ^ 2 ≤ x X := by
    have hpos : 0 ≤ 2 * K ^ 2 := by positivity
    simpa [abs_of_nonneg hpos] using hk X (by omega)
  have hK' : K ≤ x X := by
    have h := mul_le_mul_of_nonneg_left hK hK₀.le
    nlinarith only [hKX, h, hK]
  have hF4 : F ≤ x X ^ (4 : ℕ) :=
    (hfX.trans (mul_le_mul_of_nonneg_right hK' hx₀.le)).trans (by
      calc
        x X * x X = x X ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
        _ ≤ x X ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = _ := Real.rpow_natCast _ _)
  have hJ4 : (J : ℝ) ≤ x X ^ (4 : ℕ) := calc
    _ ≤ 2 * (K * F * x X ^ (25 * r)) := hJupper
    _ ≤ (2 * K ^ 2) * (x X * x X ^ (25 * r)) := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfX (show 0 ≤ 2 * K by positivity))
        (Real.rpow_nonneg hx₀.le (25 * r))
      nlinarith only [hh]
    _ ≤ x X * (x X * x X ^ (25 * r)) := mul_le_mul_of_nonneg_right hKX (by positivity)
    _ = x X ^ (2 + 25 * r) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one (x X)]
      rw [show x X * x X ^ (25 * r) = x X ^ (1 + 25 * r) by
        conv_lhs => enter [1]; rw [← Real.rpow_one (x X)]
        rw [← Real.rpow_add hx₀], ← Real.rpow_add hx₀]
      congr 1
      ring
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx (show 2 + 25 * r ≤ (4 : ℝ) by linarith only [hr'])).trans_eq
      (Real.rpow_natCast _ _)
  have hJS (p : ℤ × ℤ) (hp : p ∈ S) (_ : p.1 * p.2 ≠ 0) : p.1 * p.2 ∈ shortNumerators J := by
    have hprod : x X / K ≤ (V : ℝ) * A * B * F := by
      simpa only [V, Nat.cast_mul] using hprod₁
    have h := (retained_rectangle_product hx hK₀ ha₀ hb₀ hf₀ hh₀ hhhi hVr hprod hp).trans (Nat.le_ceil _)
    have h₁ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
  have hDL (n : ℕ) (j : ℤ) : ‖c n j‖ ≤ U₀ * x X ^ (3 * η) := by
    change ‖poissonFractionCoeffs I S J f n j‖ ≤ _
    unfold poissonFractionCoeffs
    split_ifs with hn
    · have hc := (hcoeff X b hX₃ hb).1 (d₀ * n) ((Finset.mem_filter.mp hn.1).2.1)
      have hFT (p : ℤ × ℤ) : ‖f n p‖ ≤ (36 * Cc * (1 + M 0)) * (x X ^ η * x X ^ η) := by
        have hcut (pt : ℝ × ℝ) (hpt : pt ∉ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :
            W (d₀ * n) pt.1 pt.2 = 0 := by
          apply hS
          simp only [Set.mem_prod, not_and_or] at hpt
          exact hpt.imp (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
            (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
        have ht := ft2_derivative_bound (hW _) hcut (fun _ => M 0 * L X ^ 2) 0
          (fun i hi pt => by
            have hi' : i = 0 := by omega
            subst i
            have he := hder (d₀ * n) 0 pt
            simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at he
            exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
          ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)
        have ht' : ‖ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)‖ ≤
            36 * (M 0 * L X ^ 2) := by simpa using ht
        have hlog : L X ^ 2 ≤ x X ^ η := by simpa using hl X (by omega)
        unfold f
        rw [norm_mul]
        calc
          _ ≤ (Cc * x X ^ η) * (36 * (M 0 * L X ^ 2)) := mul_le_mul hc ht' (norm_nonneg _) (by positivity)
          _ ≤ (Cc * x X ^ η) * (36 * ((1 + M 0) * x X ^ η)) := by
            have hM : 0 ≤ M 0 := le_max_right _ _
            gcongr
            linarith only [hM]
          _ = _ := by ring
      by_cases hj : j = 0
      · rw [dualCoefficient, if_pos hj, norm_zero]
        exact mul_nonneg hU₀.le (Real.rpow_nonneg hx₀.le _)
      · have hjp : 1 ≤ j.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hj)
        have hjq : (j.natAbs : ℝ) ≤ x X ^ (4 : ℕ) := by
          have hcoe : |(j : ℝ)| ≤ (J : ℝ) := abs_le.mpr
            ⟨by exact_mod_cast (Finset.mem_Icc.mp hn.2).1, by exact_mod_cast (Finset.mem_Icc.mp hn.2).2⟩
          exact (by simpa only [Nat.cast_natAbs, Int.cast_abs] using hcoe :
            (j.natAbs : ℝ) ≤ (J : ℝ)).trans hJ4
        have hτ := hd X (by omega) j.natAbs hjp hjq
        calc
          _ ≤ (2 * (j.natAbs.divisors.card : ℝ)) * ((36 * Cc * (1 + M 0)) * (x X ^ η * x X ^ η)) :=
            dualCoefficient_le S (f n) j _ (by positivity [show 0 ≤ M 0 from le_max_right _ _]) fun p _ => hFT p
          _ ≤ (2 * x X ^ η) * ((36 * Cc * (1 + M 0)) * (x X ^ η * x X ^ η)) := by
            have hM : 0 ≤ M 0 := le_max_right _ _
            gcongr
          _ = _ := by
            unfold U₀
            rw [show (3 : ℝ) * η = η + (η + η) by ring, Real.rpow_add hx₀, Real.rpow_add hx₀]
            ring
    · rw [norm_zero]
      positivity
  let U := U₀ * x X ^ (3 * η)
  let G (a : (ZMod q)ˣ) := (P : ℂ) * ∑ n ∈ I, ∑ p ∈ S, f n p *
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) * invResidue n)
  let H (a : (ZMod q)ˣ) := (P : ℂ) * shortFractionSum F J c (↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h)
  have hproj (a : (ZMod q)ˣ) : project G a = project H a := project_poisson_rectangle hdiv z _ hI hJS f a
  have hp4 : x X ^ (4 : ℝ) = x X ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have hMom := hmoment X q h hdiv F J c P U z (by omega) hh2
    (hp4.symm ▸ hh4) (by linarith only [hf1]) (hp4.symm ▸ hF4) hJ1 (hp4.symm ▸ hJ4)
    hp₀ (by positivity) hDL
  have hLift : (q.totient : ℝ) / h.totient * h ≤ (q : ℝ) * x X ^ η := by
    have hφ : 0 < (h.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos h))
    have hφτ : (h : ℝ) ≤ (h.totient : ℝ) * h.divisors.card := by
      rw [mul_comm]
      exact_mod_cast Linnik4Model.le_card_divisors_mul_totient h (NeZero.pos h)
    have h₁ : (h : ℝ) / h.totient ≤ x X ^ η :=
      ((div_le_iff₀ hφ).2 (by simpa only [mul_comm] using hφτ)).trans (hd X (by omega) h (by omega) hh4)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.totient_le q)) h₁ (by positivity) (Nat.cast_nonneg _)
  have hPF : P * F ≤ K * x X ^ (1 / 2 + r) := by
    have hV' : 0 < (V : ℝ) := Nat.cast_pos.mpr hV₀
    have hg : (q : ℝ) = (q.gcd V : ℝ) * h := by
      exact_mod_cast (Nat.mul_div_cancel_left' (Nat.gcd_dvd_left q V)).symm
    have hgV : (q.gcd V : ℝ) ≤ V := Nat.cast_le.mpr (Nat.le_of_dvd hV₀ (Nat.gcd_dvd_right q V))
    have hprod : (V : ℝ) * A * B * F ≤ K * x X := by simpa only [V, Nat.cast_mul] using hprod₂
    calc
      _ = ((V : ℝ) * A * B * F) / ((V : ℝ) * h) := by dsimp [P]; field_simp
      _ ≤ (K * x X) / ((V : ℝ) * h) := div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ (K * x X) / q := div_le_div_of_nonneg_left (by positivity) hqR
        (by rw [hg]; exact mul_le_mul_of_nonneg_right hgV hh₀.le)
      _ ≤ (K * x X) / x X ^ (1 / 2 - r) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx₀ _) hq.le
      _ = _ := by
        rw [mul_div_assoc]
        conv_lhs => enter [2, 1]; rw [← Real.rpow_one (x X)]
        rw [← Real.rpow_sub hx₀]
        congr 2
        ring
  have hJF : 1 + 2 * (J : ℝ) / F ≤ (1 + 4 * K) * x X ^ (25 * r) := by
    have h₁ : 2 * (J : ℝ) / F ≤ 4 * K * x X ^ (25 * r) := by
      apply (div_le_iff₀ hf₀).2
      linarith only [mul_le_mul_of_nonneg_left hJupper (show (0 : ℝ) ≤ 2 by norm_num)]
    have h₂ := Real.one_le_rpow hx (show 0 ≤ 25 * r by positivity)
    nlinarith only [h₁, h₂]
  have hShort : 1 + F ^ 4 / (h : ℝ) ≤ x X ^ (2 * r) * (1 + b.short ^ 4 / Real.sqrt (x X)) := by
    have hF' : F ≤ b.short := div_le_self (zero_le_one.trans hBox.1) (Nat.one_le_cast.mpr hd₀p)
    have h₁ : F ^ 4 / (h : ℝ) ≤ x X ^ (2 * r) * (b.short ^ 4 / Real.sqrt (x X)) := calc
      _ ≤ b.short ^ 4 / x X ^ (1 / 2 - 2 * r) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hf₀.le hF' 4) hh₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx₀ _) hhlo.le)
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_sub hx₀]; field_simp
    have h₂ := Real.one_le_rpow hx (show 0 ≤ 2 * r by positivity)
    nlinarith only [h₁, h₂]
  let R := x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X))
  have hR : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hMain : (∑ a : (ZMod q)ˣ, ‖project G a‖ ^ 4) ≤ C₀ * q * R := by
    simp_rw [hproj]
    apply hMom.trans
    exact (top_moment_compare hx hK hr hηε hf₀ hp₀ hCm.le hLift hPF hJF hShort).trans_eq (by
      unfold C₀ R
      ring)
  have hTail (a : (ZMod q)ˣ) : ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a - G a‖ ≤ E := by
    have hL : 0 ≤ L X := zero_le_one.trans (SieveRangePieces.one_le_L hX₃)
    have hLX : L X ≤ 2 * x X := by unfold L; linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * x X by positivity)]
    have ht := htail X q h d₀ d₁ d₂ t₁ t₂ b W hd₀ hdiv rfl hx haInv hbInv hpX hL hLX hW hS
      (fun n j p => (hder n j p).trans (by dsimp [M]; gcongr; exact le_max_left _ _)) u rfl a
    refine ht.trans ?_
    have hc : (∑ n ∈ I, ‖b.c (d₀ * n)‖) ≤ (Y X : ℝ) * (Cc * x X ^ η) := calc
      _ ≤ ∑ _n ∈ I, Cc * x X ^ η := Finset.sum_le_sum fun n hn =>
        (hcoeff X b hX₃ hb).1 _ (Finset.mem_filter.mp hn).2.1
      _ = (I.card : ℝ) * (Cc * x X ^ η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_dividedShort_le_Y hd₀p)) (by positivity)
    calc
      _ ≤ Ct * x X ^ (-50 : ℝ) * ((Y X : ℝ) * (Cc * x X ^ η)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = E * (x X ^ (-50 : ℝ) * x X ^ (1 : ℝ) * x X ^ η) := by
        rw [Real.rpow_one, show (Y X : ℝ) = 2 * x X by simp [Y, x]]
        unfold E
        ring
      _ ≤ E * 1 := by
        simp only [← Real.rpow_add hx₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hη₁])) (by positivity)
      _ = E := mul_one _
  have hErr : (∑ a : (ZMod q)ˣ, ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a - G a‖ ^ 4) ≤ (q : ℝ) * E ^ 4 := calc
    _ ≤ ∑ _a : (ZMod q)ˣ, E ^ 4 := Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hTail a) 4
    _ = (q.totient : ℝ) * E ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card_units_eq_totient]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
  refine (project_fourth_compare _ G).trans ?_
  calc
    _ ≤ 8 * (C₀ * q * R + 16 * ((q : ℝ) * E ^ 4)) := by gcongr
    _ ≤ 8 * (C₀ * q * R + 16 * ((q : ℝ) * E ^ 4 * R)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hR) (by norm_num))
    _ = _ := by unfold R; ring

end

end Goldbach.DoubleSieve5TypeI2Shell
