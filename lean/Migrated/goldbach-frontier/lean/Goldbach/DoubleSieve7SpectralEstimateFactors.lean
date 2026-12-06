import Goldbach.DoubleSieve7PublishedBound

namespace Goldbach.DS7

noncomputable section

/-- The part of Pascadi's bound that is independent of the coefficient
vector and the Fourier modulation. -/
def publishedScaleFactor (R m : ℕ) (H J ε : ℝ) : ℝ :=
  let C := H * Real.sqrt (R : ℝ)
  let g := (R.gcd m : ℝ)
  let M := (m : ℝ) * J
  let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) * Real.sqrt (max J (R : ℝ)))
  ((R : ℝ) * m * J * C) ^ ε * (1 + T) ^ (1 / 2 : ℝ) * (C ^ 2 / (C + Real.sqrt M)) *
    Real.sqrt (1 + M / C ^ 2 + Real.sqrt (g * m) / (R : ℝ)) *
    Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))

theorem publishedScaleFactor_nonneg (R m : ℕ) {H J : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (ε : ℝ) :
    0 ≤ publishedScaleFactor R m H J ε := by
  unfold publishedScaleFactor
  positivity

theorem published_classical_bound (hP : PublishedKloostermanBoundWith (1 / 2)) (ω : ℝ → ℂ)
    (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hsω : Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
      0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) →
        ‖classicalModulusAverage R m H J s γ ω τ‖ ≤
          K * publishedScaleFactor R m H J ε *
            ((1 + |τ|) ^ (7 : ℕ) * Real.sqrt (∑ j ∈ determinantDyad J, ‖γ j‖ ^ 2)) := by
  obtain ⟨K, hK, h⟩ := hP ω hω hsω ε hε
  refine ⟨K, hK, fun R m H J τ s γ hR hm hH hJ hs => (h R m H J τ s γ hR hm hH hJ hs).trans_eq ?_⟩
  dsimp [publishedScaleFactor]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The same denominator controls both T and T times the diagonal coefficient factor. -/
private theorem coupled_inputs {R g H m J : ℝ} (hR : 0 < R) (hg : 0 < g) (hH : 0 ≤ H) :
    let T := H * Real.sqrt R /
      (Real.sqrt (max m (R ^ 2 / g)) * Real.sqrt (max J R))
    let t := Real.sqrt (g * m) / R
    T ≤ H * Real.sqrt g / R ∧ T * t ≤ H * Real.sqrt g / R := by
  intro T t
  let D := Real.sqrt (max m (R ^ 2 / g))
  let E := Real.sqrt (max J R)
  have hg' := Real.sqrt_pos.mpr hg
  have hD : 0 < D := Real.sqrt_pos.mpr ((div_pos (sq_pos_of_pos hR) hg).trans_le (le_max_right _ _))
  have hE : 0 < E := Real.sqrt_pos.mpr (hR.trans_le (le_max_right _ _))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTD : T * D ≤ H := calc
    T * D = H * Real.sqrt R / E := by dsimp [T, D, E] at *; field_simp
    _ ≤ H := (div_le_iff₀ hE).mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right J R)) hH)
  have hDR : R / Real.sqrt g ≤ D := calc
    R / Real.sqrt g = Real.sqrt (R ^ 2 / g) := by
      rw [Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
    _ ≤ D := Real.sqrt_le_sqrt (le_max_right _ _)
  have hTR : T * (R / Real.sqrt g) ≤ H := (mul_le_mul_of_nonneg_left hDR hT).trans hTD
  have hTm : T * Real.sqrt m ≤ H :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left m (R ^ 2 / g))) hT).trans hTD
  constructor
  · apply (le_div_iff₀ hR).mpr
    rw [← mul_div_assoc] at hTR
    exact (div_le_iff₀ hg').mp hTR
  · dsimp only [t]
    rw [Real.sqrt_mul hg.le, ← mul_div_assoc, mul_comm (Real.sqrt g) (Real.sqrt m), ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTm hg'.le) hR.le

/-- The squared product at Selberg's exponent; applicable to the present DS7 scale signature. -/
private theorem coupled_product {T t z Q U : ℝ}
    (hU : 1 ≤ U) (hQ : 1 ≤ Q) (hz₀ : 0 ≤ z)
    (hT : T ≤ Q) (hTt : T * t ≤ Q) (ht : t ≤ U * Q) (hz : z ≤ U ^ 2) :
    (1 + T) * (1 + z + t) ≤ 6 * U ^ 2 * Q := by
  have hU₀ := zero_le_one.trans hU
  have hQ₀ := zero_le_one.trans hQ
  have hU₂ : U ≤ U ^ 2 := by nlinarith [mul_nonneg hU₀ (sub_nonneg.mpr hU)]
  have h₁ : 1 + T ≤ 2 * Q := by linarith
  have h₂ : 1 + z ≤ 2 * U ^ 2 := by linarith
  have hmain := mul_le_mul h₁ h₂ (by linarith : 0 ≤ 1 + z) (by linarith : 0 ≤ 2 * Q)
  have ht' := ht.trans (mul_le_mul_of_nonneg_right hU₂ hQ₀)
  have hbudget : Q ≤ U ^ 2 * Q := by simpa using mul_le_mul_of_nonneg_right (hU.trans hU₂) hQ₀
  nlinarith only [hmain, ht', hTt.trans hbudget]

/-- RNX1's coupled scale comparison. The product of the exceptional
factor and the fixed-index square root costs one power of `P_*^(1/2)`. -/
theorem publishedScaleFactor_le {R m : ℕ} {H J F U ε : ℝ}
    (hR : 0 < R) (hH : 0 < H) (hF : 0 < F) (hJ : 0 ≤ J) (hU : 1 ≤ U)
    (hFR : F ^ 2 ≤ (R : ℝ)) (hFH : F ^ 2 ≤ H)
    (hJU : J / (R : ℝ) ≤ U) (hmU : (m : ℝ) / H ^ 2 ≤ U) :
    let P := H / F ^ 2
    let g := (R.gcd m : ℝ)
    let C := H * Real.sqrt (R : ℝ)
    publishedScaleFactor R m H J ε ≤
      8 * (((R : ℝ) * m * J * C) ^ ε) * C * U ^ 2 * P ^ (1 / 2 : ℝ) * g ^ (1 / 4 : ℝ) := by
  intro P g C
  let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) * Real.sqrt (max J (R : ℝ)))
  let M := (m : ℝ) * J
  let Q := P * Real.sqrt g
  let z := M / C ^ 2
  let t := Real.sqrt (g * m) / R
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hg : 1 ≤ g := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left m hR)
  have hg' : 0 < g := zero_lt_one.trans_le hg
  have hC : 0 < C := mul_pos hH (Real.sqrt_pos.mpr hR')
  have hP : 1 ≤ P := (one_le_div (sq_pos_of_pos hF)).mpr hFH
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hP (Real.one_le_sqrt.mpr hg)
  have hRratio : H * Real.sqrt g / R ≤ Q := calc
    _ ≤ H * Real.sqrt g / F ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hF) hFR
    _ = Q := by dsimp [Q, P]; ring
  obtain ⟨hT, hTt⟩ := coupled_inputs (J := J) (m := (m : ℝ)) hR' hg' hH.le
  have hU₀ := zero_le_one.trans hU
  have hU₂ : U ≤ U ^ 2 := by nlinarith [mul_nonneg hU₀ (sub_nonneg.mpr hU)]
  have hz₀ : 0 ≤ z := by dsimp [z, M]; positivity
  have hz : z ≤ U ^ 2 := calc
    _ = ((m : ℝ) / H ^ 2) * (J / R) := by
      dsimp [z, M, C]
      rw [mul_pow, Real.sq_sqrt hR'.le, mul_div_mul_comm]
    _ ≤ U * U := mul_le_mul hmU hJU (by positivity) hU₀
    _ = U ^ 2 := (sq U).symm
  have hms : Real.sqrt (m : ℝ) ≤ U * H := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow]
    exact ((div_le_iff₀ (sq_pos_of_pos hH)).mp hmU).trans
      (mul_le_mul_of_nonneg_right hU₂ (sq_nonneg H))
  have ht : t ≤ U * Q := calc
    _ = Real.sqrt g * Real.sqrt (m : ℝ) / R := by dsimp only [t]; rw [Real.sqrt_mul hg'.le]
    _ ≤ Real.sqrt g * (U * H) / R := by gcongr
    _ = U * (H * Real.sqrt g / R) := by ring
    _ ≤ U * Q := mul_le_mul_of_nonneg_left hRratio hU₀
  have hprod : (1 + T) * (1 + z + t) ≤ 6 * U ^ 2 * Q :=
    coupled_product hU hQ hz₀ (hT.trans hRratio) (hTt.trans hRratio) ht hz
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hroots : Real.sqrt (1 + T) * Real.sqrt (1 + z + t) ≤ (3 * U) * Real.sqrt Q := calc
    _ = Real.sqrt ((1 + T) * (1 + z + t)) := (Real.sqrt_mul (by linarith) _).symm
    _ ≤ Real.sqrt ((3 * U) ^ 2 * Q) := Real.sqrt_le_sqrt
      (hprod.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg U]) (zero_le_one.trans hQ)))
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hlast : Real.sqrt (1 + z + J / R) ≤ 2 * U :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hz, hJU, hU₂, hU]⟩
  have hlead : C ^ 2 / (C + Real.sqrt M) ≤ C := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hC (Real.sqrt_nonneg _))).mpr
    nlinarith only [mul_nonneg hC.le (Real.sqrt_nonneg M)]
  have hQsqrt : Real.sqrt Q = P ^ (1 / 2 : ℝ) * g ^ (1 / 4 : ℝ) := by
    dsimp only [Q]
    rw [Real.sqrt_mul (zero_le_one.trans hP), Real.sqrt_eq_rpow P,
      Real.sqrt_eq_rpow (Real.sqrt g), Real.sqrt_eq_rpow g, ← Real.rpow_mul hg'.le]
    norm_num
  let L := ((R : ℝ) * m * J * C) ^ ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change L * (1 + T) ^ (1 / 2 : ℝ) * _ * Real.sqrt (1 + z + t) * Real.sqrt (1 + z + J / R) ≤ _
  rw [← Real.sqrt_eq_rpow]
  calc
    _ = L * (C ^ 2 / (C + Real.sqrt M)) * (Real.sqrt (1 + T) * Real.sqrt (1 + z + t)) *
        Real.sqrt (1 + z + J / R) := by ring
    _ ≤ L * C * ((3 * U) * Real.sqrt Q) * (2 * U) := by gcongr
    _ ≤ 8 * L * C * U ^ 2 * (P ^ (1 / 2 : ℝ) * g ^ (1 / 4 : ℝ)) := by
      rw [← hQsqrt]
      nlinarith only [show 0 ≤ L * C * U ^ 2 * Real.sqrt Q by positivity]
    _ = _ := by dsimp [L]; ring

end

end Goldbach.DS7
