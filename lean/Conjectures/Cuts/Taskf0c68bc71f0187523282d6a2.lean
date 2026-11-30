import Mathlib
import Conjectures.Goldbach.MajorFixed144

-- Proof of L-goldbach-cut-f0c68bc71f0187523282d6a2 (major-arc lower bound for binary-shift
-- prime correlations, Discussion 6333 by wolfstride).
-- Uses Conjectures.Goldbach.MajorFixed144 for the uniform Siegel-Walfisz prime-sum
-- initial-sum error, Ramanujan sums, and multiplicative local factors, following the
-- major-arc approximation pattern of Conjectures.Cuts.Taskdf66078f0d38b0a329672618.

open Finset MeasureTheory Real Complex Set Filter
open scoped BigOperators Topology
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc
  (cutoff phase primeWeight primeSum kernel unitMean prefixError errorEnvelope
    shifted_sum_error uniform_prefix_error envelope_saving
    ram ram_one ram_mul ram_prime ram_primePower unitMean_eq_ram
    localCoefficient coefficient coefficient_one coefficient_mul coefficient_prime
    coefficient_higher_power sum_centers_eq_coefficient badFactor negative_factors_lower)

namespace Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux

noncomputable section

def Q (X : ℕ) : ℕ := Nat.log 2 X

def L (X : ℕ) : ℕ := Nat.log 2 X / 2

def B (X : ℕ) : ℕ := 2 * X - 2 ^ L X

def win (X : ℕ) : Finset ℕ := Finset.Ico X (B X)

def SX (X : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ win X, (primeWeight k : ℂ) * phase ((k : ℝ) * t)

def VX (X : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ win X, phase ((k : ℝ) * β)

def delta (X q : ℕ) : ℝ := (Q X : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ))

def center (q a : ℕ) : ℝ := (a : ℝ) / (q : ℝ)

def numerators (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter (fun a => a.Coprime q)

def myWindow (X q a : ℕ) : Set ℝ := Set.Icc (center q a - delta X q) (center q a + delta X q)

def myArcs (X : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q ∧
    |t - center q a| ≤ delta X q}

def myLeft (X q a : ℕ) : ℝ := max (center q a - delta X q) 0 - center q a

def myRight (X q a : ℕ) : ℝ := min (center q a + delta X q) 1 - center q a

def integrand (X h : ℕ) (t : ℝ) : ℝ :=
  ‖SX X t‖ ^ 2 * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)

def midModel (X h q a : ℕ) (t : ℝ) : ℝ :=
  ‖unitMean q a * VX X (t - center q a)‖ ^ 2 * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)

def frozenModel (X h q a : ℕ) (t : ℝ) : ℝ :=
  ‖unitMean q a * VX X (t - center q a)‖ ^ 2 *
    Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)

def W (X q : ℕ) : ℝ := ∫ β in -delta X q..delta X q, ‖VX X β‖ ^ 2

def Wcut (X q : ℕ) : ℝ := if q ≤ Q X then W X q else 0

def dirSum (m : ℕ) (β : ℝ) : ℂ := ∑ j ∈ Finset.range m, phase ((j : ℝ) * β)

/-! ### Part 1: Basic elementary bounds -/

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_sub (x y : ℝ) : phase (x - y) = phase x * starRingEnd ℂ (phase y) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma delta_nonneg (X q : ℕ) : 0 ≤ delta X q := by
  unfold delta
  positivity

lemma delta_pos {X q : ℕ} (hQ : 0 < Q X) (hq : 0 < q) (hX : 0 < X) : 0 < delta X q := by
  unfold delta
  positivity

lemma primeWeight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma primeWeight_le {k m : ℕ} (hk : k ≤ m) (hm : 1 ≤ m) :
    primeWeight k ≤ Real.log (m : ℝ) := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hm)

lemma two_pow_L_sq_le (X : ℕ) (hX : 1 ≤ X) : (2 ^ L X) ^ 2 ≤ X := by
  have h1 : (2 ^ L X) ^ 2 = 2 ^ (2 * L X) := by
    rw [← pow_mul, mul_comm]
  rw [h1]
  have h2 : 2 * L X ≤ Nat.log 2 X := Nat.mul_div_le (Nat.log 2 X) 2
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h2).trans
    (Nat.pow_log_le_self 2 (by omega))

lemma two_pow_L_le_sqrt (X : ℕ) (hX : 1 ≤ X) : ((2 ^ L X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : ((2 ^ L X : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
    exact_mod_cast two_pow_L_sq_le X hX
  exact h

lemma two_pow_L_le_div_thousand {X : ℕ} (hX : 1000000 < X) : 1000 * 2 ^ L X ≤ X := by
  have hsq : (2 ^ L X) ^ 2 ≤ X := two_pow_L_sq_le X (by omega)
  have hmul : (1000 * 2 ^ L X) ^ 2 ≤ X ^ 2 := by
    calc (1000 * 2 ^ L X) ^ 2 = 1000000 * (2 ^ L X) ^ 2 := by ring
      _ ≤ 1000000 * X := Nat.mul_le_mul_left 1000000 hsq
      _ ≤ X * X := Nat.mul_le_mul_right X (by omega)
      _ = X ^ 2 := by ring
  nlinarith

lemma X_lt_B {X : ℕ} (hX : 1000000 < X) : X < B X := by
  have h := two_pow_L_le_div_thousand hX
  unfold B
  omega

lemma B_le_two_X (X : ℕ) : B X ≤ 2 * X := by
  unfold B
  exact Nat.sub_le (2 * X) (2 ^ L X)

lemma Q_ge_20 {X : ℕ} (hX : 2 ^ 20 ≤ X) : 20 ≤ Q X := by
  unfold Q
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hX

lemma Q_le_two_log {X : ℕ} (hX : 2 ≤ X) : (Q X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hpow : (2 : ℝ) ^ Q X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Q X) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hQnn : (0 : ℝ) ≤ (Q X : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma Q_le_cutoff_two_X {X : ℕ} (hX : 1 ≤ X) : Q X ≤ cutoff (2 * X) := by
  unfold Q cutoff
  have h1 : Nat.log 2 X ≤ Nat.log 2 (2 * X + 2) := Nat.log_mono_right (by omega)
  exact h1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

lemma shift_even_and_le_sqrt {X a b : ℕ} (hX : 1 ≤ X)
    (ha : a ∈ Finset.Icc 1 (L X / 2))
    (hb : b ∈ Finset.Icc (L X / 2 + 1) (L X)) :
    Even (2 ^ b - 2 ^ a) ∧ ((2 ^ b - 2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
  have hd1 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hd2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
  refine ⟨even_iff_two_dvd.mpr (Nat.dvd_sub hd2 hd1), ?_⟩
  have hle : 2 ^ b - 2 ^ a ≤ 2 ^ L X :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb2)
  exact (by exact_mod_cast hle : ((2 ^ b - 2 ^ a : ℕ) : ℝ) ≤ ((2 ^ L X : ℕ) : ℝ)).trans
    (two_pow_L_le_sqrt X hX)

/-! ### Part 2: Dirichlet-kernel Parseval lower bound -/

lemma dirSum_add_one (m : ℕ) (β : ℝ) : dirSum m (β + 1) = dirSum m β := by
  unfold dirSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (j : ℝ) * (β + 1) = (j : ℝ) * β + ((j : ℤ) : ℝ) := by push_cast; ring
  rw [h, phase_add, phase_int, mul_one]

lemma VX_norm_eq_dirSum (X : ℕ) (hXB : X ≤ B X) (β : ℝ) :
    ‖VX X β‖ = ‖dirSum (B X - X) β‖ := by
  have hsum : VX X β = phase ((X : ℝ) * β) * dirSum (B X - X) β := by
    unfold VX win dirSum
    rw [Finset.mul_sum]
    have hbij : Finset.Ico X (B X) = (Finset.range (B X - X)).image (fun j => X + j) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨k - X, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hbij, Finset.sum_image (fun i _ j _ h => Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ((X + j : ℕ) : ℝ) * β = (X : ℝ) * β + (j : ℝ) * β := by push_cast; ring
    rw [h, phase_add]
  rw [hsum, norm_mul, norm_phase, one_mul]

lemma integral_phase_int (k : ℤ) :
    (∫ β in (0 : ℝ)..1, phase ((k : ℝ) * β)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [phase]
  · rw [ite_eq_right hk]
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero
      · exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (Int.cast_ne_zero.mpr hk)
      · exact Complex.I_ne_zero
    have hfun : (fun β : ℝ => phase ((k : ℝ) * β)) = fun β : ℝ => Complex.exp (c * (β : ℂ)) := by
      funext β
      unfold phase
      dsimp [c]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have hexp : Complex.exp c = 1 := phase_int k
    simp [hexp]

lemma continuous_dirSum (m : ℕ) : Continuous (dirSum m) := by
  unfold dirSum phase
  fun_prop

lemma integral_norm_sq_dirSum (m : ℕ) :
    (∫ β in (0 : ℝ)..1, ‖dirSum m β‖ ^ 2) = (m : ℝ) := by
  have hcast : ∀ β : ℝ, ((‖dirSum m β‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    push_cast
    rw [← Complex.mul_conj', dirSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : (((j : ℝ) - (k : ℝ)) * β) = (j : ℝ) * β - (k : ℝ) * β := by ring
    rw [h, phase_sub]
  have hint : ((∫ β in (0 : ℝ)..1, ‖dirSum m β‖ ^ 2 : ℝ) : ℂ) = (m : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hcast]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ j ∈ Finset.range m, (1 : ℂ)
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [integral_phase_int]
          have h1 : (∑ k ∈ Finset.range m, if (j : ℤ) - (k : ℤ) = 0 then (1 : ℂ) else 0) =
              ∑ k ∈ Finset.range m, if k = j then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hiff : ((j : ℤ) - (k : ℤ) = 0) ↔ k = j := by omega
            simp [hiff]
          rw [h1, Finset.sum_ite_eq' (Finset.range m) j, ite_eq_left hj]
        · intro k _
          exact (show Continuous (fun β : ℝ => phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * β)) by
            unfold phase; fun_prop).intervalIntegrable 0 1
      · simp
    · intro j _
      exact (show Continuous (fun β : ℝ => ∑ k ∈ Finset.range m,
          phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * β)) by
        unfold phase; fun_prop).intervalIntegrable 0 1
  exact_mod_cast hint

lemma norm_phase_sub_one (β : ℝ) : ‖phase β - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
  have hsq : ‖phase β - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * β)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (phase β - 1).re = Real.cos (2 * Real.pi * β) - 1 := by
      unfold phase
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (phase β - 1).im = Real.sin (2 * Real.pi * β) := by
      unfold phase
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [hre, him, mul_pow, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * β)
    have h2 : Real.cos (2 * Real.pi * β) = 1 - 2 * Real.sin (Real.pi * β) ^ 2 := by
      have h := Real.cos_two_mul' (Real.pi * β)
      have harg : 2 * (Real.pi * β) = 2 * Real.pi * β := by ring
      rw [harg] at h
      have hsc2 := Real.sin_sq_add_cos_sq (Real.pi * β)
      linarith
    nlinarith
  have h1 : 0 ≤ ‖phase β - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * β)| := by positivity
  nlinarith [sq_nonneg (‖phase β - 1‖ - 2 * |Real.sin (Real.pi * β)|)]

lemma norm_dirSum_le_inv_sin (m : ℕ) {β : ℝ} (hs : 0 < |Real.sin (Real.pi * β)|) :
    ‖dirSum m β‖ ≤ 1 / |Real.sin (Real.pi * β)| := by
  have hgeom : dirSum m β * (phase β - 1) = (phase β) ^ m - 1 := by
    have hpow : ∀ j : ℕ, phase ((j : ℝ) * β) = (phase β) ^ j := by
      intro j
      unfold phase
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold dirSum
    simp_rw [hpow]
    exact geom_sum_mul (phase β) m
  have hnorm : ‖dirSum m β‖ * (2 * |Real.sin (Real.pi * β)|) ≤ 2 := by
    rw [← norm_phase_sub_one β, ← norm_mul, hgeom]
    calc ‖(phase β) ^ m - 1‖
        ≤ ‖(phase β) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 ^ m + 1 := by rw [norm_pow, norm_phase, norm_one]
      _ = 2 := by norm_num
  rw [le_div_iff₀ hs]
  linarith

lemma dirSum_tail_left (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (∫ β in δ..(1 / 2 : ℝ), ‖dirSum m β‖ ^ 2) ≤ 1 / (4 * δ) := by
  have hmono : ∀ β ∈ Set.Icc δ (1 / 2 : ℝ), ‖dirSum m β‖ ^ 2 ≤ 1 / (4 * β ^ 2) := by
    intro β hβ
    have hβ0 : 0 < β := lt_of_lt_of_le hδ0 hβ.1
    have hpiβ : 0 ≤ Real.pi * β := by positivity
    have hpiβ2 : Real.pi * β ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hβ.2]
    have hsin : 2 * β ≤ Real.sin (Real.pi * β) := by
      have h := Real.mul_le_sin hpiβ hpiβ2
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : 2 / Real.pi * (Real.pi * β) = 2 * β := by field_simp
      linarith
    have habs : 2 * β ≤ |Real.sin (Real.pi * β)| := by
      rw [abs_of_nonneg (by linarith)]
      exact hsin
    have h1 : ‖dirSum m β‖ ≤ 1 / (2 * β) := by
      refine (norm_dirSum_le_inv_sin m (by linarith)).trans ?_
      exact one_div_le_one_div_of_le (by linarith) habs
    calc ‖dirSum m β‖ ^ 2 ≤ (1 / (2 * β)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 1 / (4 * β ^ 2) := by ring
  have hcont2 : ContinuousOn (fun β : ℝ => 1 / (4 * β ^ 2)) (Set.uIcc δ (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le hδ]
    intro β hβ
    have hβ0 : (4 * β ^ 2 : ℝ) ≠ 0 := by
      have : 0 < β := lt_of_lt_of_le hδ0 hβ.1
      positivity
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hβ0).continuousWithinAt
  have hFTC : (∫ β in δ..(1 / 2 : ℝ), (1 / (4 * β ^ 2) : ℝ)) =
      ((-1 / 4 : ℝ) * (1 / 2 : ℝ)⁻¹) - ((-1 / 4 : ℝ) * δ⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (-1 / 4 : ℝ) * x⁻¹) ?_
      hcont2.intervalIntegrable
    intro β hβ
    rw [Set.uIcc_of_le hδ] at hβ
    have hβ0 : β ≠ 0 := (lt_of_lt_of_le hδ0 hβ.1).ne'
    have hd : HasDerivAt (fun x : ℝ => (-1 / 4 : ℝ) * x⁻¹) ((-1 / 4 : ℝ) * (-(β ^ 2)⁻¹)) β :=
      (hasDerivAt_inv hβ0).const_mul (-1 / 4 : ℝ)
    convert hd using 1
    field_simp
  have hint1 : IntervalIntegrable (fun β => ‖dirSum m β‖ ^ 2) MeasureTheory.volume δ (1 / 2) :=
    ((continuous_dirSum m).norm.pow 2).intervalIntegrable _ _
  have hcalc : ((-1 / 4 : ℝ) * (1 / 2 : ℝ)⁻¹) - ((-1 / 4 : ℝ) * δ⁻¹) = 1 / (4 * δ) - 1 / 2 := by
    have hδne : δ ≠ 0 := hδ0.ne'
    field_simp
    ring
  calc (∫ β in δ..(1 / 2 : ℝ), ‖dirSum m β‖ ^ 2)
      ≤ ∫ β in δ..(1 / 2 : ℝ), (1 / (4 * β ^ 2) : ℝ) :=
        intervalIntegral.integral_mono_on hδ hint1 hcont2.intervalIntegrable hmono
    _ = 1 / (4 * δ) - 1 / 2 := by rw [hFTC, hcalc]
    _ ≤ 1 / (4 * δ) := by linarith

lemma dirSum_tail_right (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (∫ β in (1 / 2 : ℝ)..(1 - δ), ‖dirSum m β‖ ^ 2) ≤ 1 / (4 * δ) := by
  have hsym : ∀ β : ℝ, ‖dirSum m (1 - β)‖ = ‖dirSum m β‖ := by
    intro β
    have hconj : dirSum m (1 - β) = starRingEnd ℂ (dirSum m β) := by
      unfold dirSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j : ℝ) * (1 - β) = ((j : ℤ) : ℝ) - (j : ℝ) * β := by push_cast; ring
      rw [h1, phase_sub, phase_int, one_mul]
    rw [hconj, Complex.norm_conj]
  have hcomp : (∫ β in (1 / 2 : ℝ)..(1 - δ), ‖dirSum m β‖ ^ 2) =
      ∫ u in δ..(1 / 2 : ℝ), ‖dirSum m (1 - u)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => ‖dirSum m x‖ ^ 2) (1 : ℝ)
      (a := δ) (b := 1 / 2)
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub] at h
    exact h.symm
  rw [hcomp]
  simp_rw [hsym]
  exact dirSum_tail_left m hδ0 hδ

theorem dirSum_window_lower (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (m : ℝ) - 1 / (2 * δ) ≤ ∫ β in -δ..δ, ‖dirSum m β‖ ^ 2 := by
  have hc : Continuous (fun β : ℝ => ‖dirSum m β‖ ^ 2) := (continuous_dirSum m).norm.pow 2
  have hshift : (∫ β in -δ..0, ‖dirSum m β‖ ^ 2) = ∫ β in (1 - δ)..1, ‖dirSum m β‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_right (fun x => ‖dirSum m x‖ ^ 2) (1 : ℝ)
      (a := -δ) (b := 0)
    have h1 : -δ + 1 = 1 - δ := by ring
    have h2 : (0 : ℝ) + 1 = 1 := by ring
    rw [h1, h2] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [dirSum_add_one]
  have hsplit1 : (∫ β in -δ..δ, ‖dirSum m β‖ ^ 2) =
      (∫ β in -δ..0, ‖dirSum m β‖ ^ 2) + ∫ β in (0 : ℝ)..δ, ‖dirSum m β‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)).symm
  have hsplit2 : (∫ β in (0 : ℝ)..1, ‖dirSum m β‖ ^ 2) =
      (∫ β in (0 : ℝ)..δ, ‖dirSum m β‖ ^ 2) +
        (∫ β in δ..(1 / 2 : ℝ), ‖dirSum m β‖ ^ 2) +
        (∫ β in (1 / 2 : ℝ)..(1 - δ), ‖dirSum m β‖ ^ 2) +
        (∫ β in (1 - δ)..1, ‖dirSum m β‖ ^ 2) := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2))
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) (1 - δ))
    have a3 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - δ))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (1 - δ) 1)
    linarith
  have hm := integral_norm_sq_dirSum m
  have hl := dirSum_tail_left m hδ0 hδ
  have hr := dirSum_tail_right m hδ0 hδ
  have hsum : 1 / (4 * δ) + 1 / (4 * δ) = 1 / (2 * δ) := by ring
  linarith

/-! ### Part 3: Arc separation and integral splitting -/

lemma mem_myWindow (X q a : ℕ) (t : ℝ) :
    t ∈ myWindow X q a ↔ |t - center q a| ≤ delta X q := by
  change _ ∧ _ ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma center_in_unit {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    0 ≤ center q a ∧ center q a ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact ⟨by unfold center; positivity, (div_le_one hq').mpr (by exact_mod_cast ha)⟩

lemma clipped_order {X q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    -delta X q ≤ myLeft X q a ∧ myLeft X q a ≤ myRight X q a ∧
      myRight X q a ≤ delta X q := by
  obtain ⟨h1, h2⟩ := center_in_unit hq ha
  have hw := delta_nonneg X q
  unfold myLeft myRight
  constructor
  · linarith [le_max_left (center q a - delta X q) 0]
  constructor
  · apply sub_le_sub_right
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  · linarith [min_le_left (center q a + delta X q) 1]

lemma indicator_clipped_real {X q a : ℕ} (hq : 0 < q) (ha : a ≤ q) (G : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, (myWindow X q a).indicator G t) =
      ∫ β in myLeft X q a..myRight X q a, G (center q a + β) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (clipped_order (X := X) hq ha).2.1
  unfold myLeft myRight at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    myWindow, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.Icc_inter_Icc,
    intervalIntegral.integral_of_le
      (by linarith : max (center q a - delta X q) 0 ≤ min (center q a + delta X q) 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma cross_eq_of_overlap {X q r a b : ℕ} {t : ℝ} (hsep : 2 * (Q X) ^ 3 < X)
    (hq : q ∈ Finset.Icc 1 (Q X)) (hr : r ∈ Finset.Icc 1 (Q X))
    (ha : t ∈ myWindow X q a) (hb : t ∈ myWindow X r b) : a * r = b * q := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hr1, hrQ⟩ := Finset.mem_Icc.mp hr
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr1
  have hXr : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsmall : (Q X) ^ 2 * r + (Q X) ^ 2 * q < X := by
    have h1 : (Q X) ^ 2 * r ≤ (Q X) ^ 3 := by
      calc (Q X) ^ 2 * r ≤ (Q X) ^ 2 * Q X := Nat.mul_le_mul_left _ hrQ
        _ = (Q X) ^ 3 := by ring
    have h2 : (Q X) ^ 2 * q ≤ (Q X) ^ 3 := by
      calc (Q X) ^ 2 * q ≤ (Q X) ^ 2 * Q X := Nat.mul_le_mul_left _ hqQ
        _ = (Q X) ^ 3 := by ring
    omega
  have hradii : delta X q + delta X r < 1 / ((q : ℝ) * r) := by
    unfold delta
    calc (Q X : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ)) + (Q X : ℝ) ^ 2 / ((r : ℝ) * (X : ℝ))
        = ((Q X : ℝ) ^ 2 * r + (Q X : ℝ) ^ 2 * q) / ((q : ℝ) * r * X) := by field_simp
      _ < (X : ℝ) / ((q : ℝ) * r * X) :=
          (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
      _ = 1 / ((q : ℝ) * r) := by field_simp
  by_contra hne
  have hsep_frac : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
    rw [show (a : ℝ) / q - (b : ℝ) / r = ((a : ℝ) * r - (b : ℝ) * q) / ((q : ℝ) * r) by field_simp,
      abs_div, abs_of_pos (mul_pos hqr hrr)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (a : ℝ) * r + 1 ≤ (b : ℝ) * q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a : ℝ) * r - (b : ℝ) * q)]
    · have hgap : (b : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a : ℝ) * r - (b : ℝ) * q)]
  have ht := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) t] at ht
  have h1 := (mem_myWindow X q a t).mp ha
  have h2 := (mem_myWindow X r b t).mp hb
  unfold center at h1 h2
  linarith

lemma center_unique {X q r a b : ℕ} {t : ℝ} (hsep : 2 * (Q X) ^ 3 < X)
    (hq : q ∈ Finset.Icc 1 (Q X)) (hr : r ∈ Finset.Icc 1 (Q X))
    (ha : a ∈ numerators q) (hb : b ∈ numerators r)
    (hta : t ∈ myWindow X q a) (htb : t ∈ myWindow X r b) : q = r ∧ a = b := by
  have he := cross_eq_of_overlap hsep hq hr hta htb
  have hc := (Finset.mem_filter.mp ha).2
  have hc' := (Finset.mem_filter.mp hb).2
  have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp hq).1 he⟩

lemma arcs_indicator_sum {X : ℕ} (hsep : 2 * (Q X) ^ 3 < X) (f : ℝ → ℝ) (t : ℝ) :
    (myArcs X).indicator f t =
      ∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ numerators q, (myWindow X q a).indicator f t := by
  classical
  by_cases ht : t ∈ myArcs X
  · rw [Set.indicator_of_mem ht]
    obtain ⟨q, a, hq1, hqQ, ha, hc, habs⟩ := ht
    have hq := Finset.mem_Icc.mpr ⟨hq1, hqQ⟩
    have ha' : a ∈ numerators q :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
    have hw := (mem_myWindow X q a t).mpr habs
    symm
    calc ∑ r ∈ Finset.Icc 1 (Q X), ∑ b ∈ numerators r, (myWindow X r b).indicator f t
        = ∑ b ∈ numerators q, (myWindow X q b).indicator f t := by
          apply Finset.sum_eq_single_of_mem q hq
          intro r hr hrq
          exact Finset.sum_eq_zero fun b hb =>
            Set.indicator_of_notMem
              (fun ht' => hrq (center_unique hsep hr hq hb ha' ht' hw).1) _
      _ = (myWindow X q a).indicator f t := by
          exact Finset.sum_eq_single_of_mem a ha' fun b hb hba =>
            Set.indicator_of_notMem
              (fun ht' => hba (center_unique hsep hq hq hb ha' ht' hw).2) _
      _ = f t := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => ht
      ⟨q, a, (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2,
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
        (Finset.mem_filter.mp ha).2, (mem_myWindow X q a t).mp hw⟩) _

lemma arcs_integral_split {X : ℕ} (hsep : 2 * (Q X) ^ 3 < X) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, (myArcs X).indicator f t) =
      ∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ numerators q,
        ∫ β in myLeft X q a..myRight X q a, f (center q a + β) := by
  have hInt (q a : ℕ) : IntervalIntegrable ((myWindow X q a).indicator f)
      MeasureTheory.volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hf.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  rw [show (fun t => (myArcs X).indicator f t) =
      (fun t => ∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ numerators q,
        (myWindow X q a).indicator f t) from funext (arcs_indicator_sum hsep f)]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact indicator_clipped_real (Finset.mem_Icc.mp hq).1
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) f
  · intro q _
    exact ⟨MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).1),
      MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩

lemma delta_lt_half {X q : ℕ} (hQ1 : 1 ≤ Q X) (hsep : 2 * (Q X) ^ 3 < X) (hq : 1 ≤ q) :
    delta X q < 1 / 2 := by
  unfold delta
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2Q2 : 2 * (Q X) ^ 2 < X := by
    have : (Q X) ^ 2 ≤ (Q X) ^ 3 := by
      calc (Q X) ^ 2 = (Q X) ^ 2 * 1 := by ring
        _ ≤ (Q X) ^ 2 * Q X := Nat.mul_le_mul_left _ hQ1
        _ = (Q X) ^ 3 := by ring
    omega
  have h2Q2r : 2 * (Q X : ℝ) ^ 2 < (X : ℝ) := by exact_mod_cast h2Q2
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

lemma uncut_arc {X q a : ℕ} (hQ1 : 1 ≤ Q X) (hsep : 2 * (Q X) ^ 3 < X)
    (hq : 2 ≤ q) (ha : a ∈ numerators q) :
    myLeft X q a = -delta X q ∧ myRight X q a = delta X q := by
  obtain ⟨har, hcop⟩ := Finset.mem_filter.mp ha
  have hale : a ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp har)
  have ha0 : 1 ≤ a := by
    by_contra h
    have haeq : a = 0 := by omega
    rw [haeq, Nat.coprime_zero_left] at hcop
    omega
  have haq : a ≤ q - 1 := by
    by_contra h
    have haeq : a = q := by omega
    rw [haeq, Nat.coprime_self] at hcop
    omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hQ2ltX : (Q X : ℝ) ^ 2 < (X : ℝ) := by
    have h1 : (Q X) ^ 2 ≤ (Q X) ^ 3 := by
      calc (Q X) ^ 2 = (Q X) ^ 2 * 1 := by ring
        _ ≤ (Q X) ^ 2 * Q X := Nat.mul_le_mul_left _ hQ1
        _ = (Q X) ^ 3 := by ring
    exact_mod_cast (show (Q X) ^ 2 < X by omega)
  have hd_lt : delta X q < 1 / (q : ℝ) := by
    unfold delta
    rw [div_lt_div_iff₀ (by positivity) hqr]
    nlinarith
  have hc_low : 1 / (q : ℝ) ≤ center q a := by
    unfold center
    rw [div_le_div_iff_of_pos_right hqr]
    exact_mod_cast ha0
  have hc_hi : center q a ≤ 1 - 1 / (q : ℝ) := by
    unfold center
    have : (a : ℝ) ≤ (q : ℝ) - 1 := by
      have : a + 1 ≤ q := by omega
      have hcast : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
      linarith
    rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp]
    exact (div_le_div_iff_of_pos_right hqr).mpr this
  unfold myLeft myRight
  constructor
  · rw [max_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith)]
    ring

lemma q_one_ends {X : ℕ} (hQ1 : 1 ≤ Q X) (hsep : 2 * (Q X) ^ 3 < X) :
    myLeft X 1 0 = 0 ∧ myRight X 1 0 = delta X 1 ∧
      myLeft X 1 1 = -delta X 1 ∧ myRight X 1 1 = 0 := by
  have hd0 : 0 ≤ delta X 1 := delta_nonneg X 1
  have hd1 : delta X 1 < 1 / 2 := delta_lt_half hQ1 hsep le_rfl
  unfold myLeft myRight center
  simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_sub, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

/-! ### Part 4: Approximation error (Error 1) and phase-freezing error (Error 2) -/

lemma prefixError_mono {N n : ℕ} (h : N ≤ n) (r : ℝ) (A : ℂ) :
    prefixError N r A ≤ prefixError n r A := by
  unfold prefixError
  apply Finset.sup'_le
  intro m hm
  have hm' : m ∈ Finset.range (n + 2) :=
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
  exact Finset.le_sup'
    (f := fun m => ‖∑ k ∈ Finset.range m,
      Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.centerErrorTerm r A k‖) hm'

lemma prefixError_nonneg (n : ℕ) (r : ℝ) (A : ℂ) : 0 ≤ prefixError n r A := by
  have h0 : (0 : ℝ) ≤ ‖∑ k ∈ Finset.range 0,
      Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.centerErrorTerm r A k‖ :=
    norm_nonneg _
  have h1 := Finset.le_sup'
    (s := Finset.range (n + 2))
    (f := fun m => ‖∑ k ∈ Finset.range m,
      Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.centerErrorTerm r A k‖)
    (Finset.mem_range.mpr (show 0 < n + 2 by omega))
  exact h0.trans h1

lemma norm_unitMean_le (q a : ℕ) (hq : 0 < q) : ‖unitMean q a‖ ≤ 1 := by
  let U := (Finset.range q).filter (fun r => r.Coprime q)
  have hcard : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h : U = (Finset.range q).filter (fun r => q.Coprime r) := by
      ext k
      simp [U, Nat.coprime_comm]
    rw [h]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  change ∑ r ∈ U, ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ ≤ _
  simp only [norm_phase, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, le_refl]

lemma SX_eq_sub {X : ℕ} (hX : 1 ≤ X) (hXB : X ≤ B X) (t : ℝ) :
    SX X t = primeSum (B X - 1) t - primeSum (X - 1) t := by
  unfold SX win primeSum
  rw [Finset.sum_Ico_eq_sub _ hXB]
  have h1 : B X - 1 + 1 = B X := Nat.sub_add_cancel (by omega)
  have h2 : X - 1 + 1 = X := Nat.sub_add_cancel hX
  rw [h1, h2]

lemma VX_eq_sub {X : ℕ} (hX : 1 ≤ X) (hXB : X ≤ B X) (β : ℝ) :
    VX X β = kernel (B X - 1) β - kernel (X - 1) β := by
  unfold VX win kernel
  rw [Finset.sum_Ico_eq_sub _ hXB]
  have h1 : B X - 1 + 1 = B X := Nat.sub_add_cancel (by omega)
  have h2 : X - 1 + 1 = X := Nat.sub_add_cancel hX
  rw [h1, h2]

lemma norm_VX_le {X : ℕ} (hXB : X ≤ B X) (β : ℝ) : ‖VX X β‖ ≤ (X : ℝ) := by
  unfold VX win
  calc ‖∑ k ∈ Finset.Ico X (B X), phase ((k : ℝ) * β)‖
      ≤ ∑ k ∈ Finset.Ico X (B X), ‖phase ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = ((Finset.Ico X (B X)).card : ℝ) := by simp [norm_phase]
    _ ≤ (X : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (show B X - X ≤ X by
          have := B_le_two_X X
          omega)

lemma norm_SX_le {X : ℕ} (hX : 2 ≤ X) (hXB : X ≤ B X) (t : ℝ) :
    ‖SX X t‖ ≤ (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
  unfold SX win
  calc ‖∑ k ∈ Finset.Ico X (B X), (primeWeight k : ℂ) * phase ((k : ℝ) * t)‖
      ≤ ∑ k ∈ Finset.Ico X (B X), ‖(primeWeight k : ℂ) * phase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.Ico X (B X), primeWeight k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (primeWeight_nonneg k)]
    _ ≤ ∑ _k ∈ Finset.Ico X (B X), Real.log ((2 * X : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt := (Finset.mem_Ico.mp hk).2
        have hB2 := B_le_two_X X
        exact primeWeight_le (by omega) (by omega)
    _ = ((Finset.Ico X (B X)).card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by simp
    _ ≤ (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
        have hcard : ((B X - X : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (show B X - X ≤ X by
          have := B_le_two_X X
          omega)
        have hlog : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
        exact mul_le_mul_of_nonneg_right hcard hlog

lemma SX_approx_error {X q a : ℕ} {β : ℝ} (hX : 1 ≤ X) (hXB : X ≤ B X) :
    ‖SX X (center q a + β) - unitMean q a * VX X β‖ ≤
      2 * prefixError (2 * X) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((2 * X : ℕ) : ℝ) * |β|) := by
  have hN1 : B X - 1 ≤ 2 * X := by have := B_le_two_X X; omega
  have hN0 : X - 1 ≤ 2 * X := by omega
  have h1 := shifted_sum_error (B X - 1) (center q a) β (unitMean q a)
  have h2 := shifted_sum_error (X - 1) (center q a) β (unitMean q a)
  have hp1 := prefixError_mono hN1 (center q a) (unitMean q a)
  have hp2 := prefixError_mono hN0 (center q a) (unitMean q a)
  have hD : 0 ≤ prefixError (2 * X) (center q a) (unitMean q a) := prefixError_nonneg _ _ _
  have hL1 : 1 + 2 * Real.pi * ((B X - 1 : ℕ) : ℝ) * |β| ≤
      1 + 2 * Real.pi * ((2 * X : ℕ) : ℝ) * |β| := by
    have hle : ((B X - 1 : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hN1
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi))
      (abs_nonneg β)
    linarith
  have hL2 : 1 + 2 * Real.pi * ((X - 1 : ℕ) : ℝ) * |β| ≤
      1 + 2 * Real.pi * ((2 * X : ℕ) : ℝ) * |β| := by
    have hle : ((X - 1 : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hN0
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi))
      (abs_nonneg β)
    linarith
  have e1 := h1.trans (mul_le_mul hp1 hL1 (by positivity) hD)
  have e2 := h2.trans (mul_le_mul hp2 hL2 (by positivity) hD)
  have hcomb : (primeSum (B X - 1) (center q a + β) - unitMean q a * kernel (B X - 1) β) -
      (primeSum (X - 1) (center q a + β) - unitMean q a * kernel (X - 1) β) =
      SX X (center q a + β) - unitMean q a * VX X β := by
    rw [SX_eq_sub hX hXB, VX_eq_sub hX hXB]
    ring
  rw [← hcomb]
  calc ‖(primeSum (B X - 1) (center q a + β) - unitMean q a * kernel (B X - 1) β) -
      (primeSum (X - 1) (center q a + β) - unitMean q a * kernel (X - 1) β)‖
      ≤ ‖primeSum (B X - 1) (center q a + β) - unitMean q a * kernel (B X - 1) β‖ +
        ‖primeSum (X - 1) (center q a + β) - unitMean q a * kernel (X - 1) β‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

lemma errorEnvelope_nonneg {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hL : 1 ≤ Real.log (m : ℝ)) :
    0 ≤ errorEnvelope M m := by
  unfold errorEnvelope
  have hL0 : 0 ≤ Real.log (m : ℝ) := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ M * 2 ^ 16 * (m : ℝ) / (Real.log (m : ℝ)) ^ 16 := by positivity
  have h2 : 0 ≤ 32 * (Real.log (m : ℝ)) ^ 3 := by positivity
  have h3 : 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by positivity
  have h4 : 0 ≤ (Real.log 4 + 1) * (Real.sqrt (m : ℝ) + 1) := by positivity
  linarith

lemma arc_err1_bound {X h q a : ℕ} {M : ℝ}
    (hX : 1000000 < X) (hQ1 : 1 ≤ Q X) (hq : 0 < q) (ha : a ≤ q)
    (hL2 : 1 ≤ Real.log ((2 * X : ℕ) : ℝ)) (hM : 0 ≤ M)
    (hpre : prefixError (2 * X) (center q a) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M (2 * X)) :
    |∫ β in myLeft X q a..myRight X q a,
      (integrand X h (center q a + β) - midModel X h q a (center q a + β))| ≤
      136 * (Q X : ℝ) ^ 4 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by
  have hXB : X ≤ B X := (X_lt_B hX).le
  have hord := clipped_order (X := X) hq ha
  have henv : 0 ≤ errorEnvelope M (2 * X) := errorEnvelope_nonneg hM hL2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1r : (1 : ℝ) ≤ Q X := by exact_mod_cast hQ1
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hC : ∀ β ∈ Set.uIoc (myLeft X q a) (myRight X q a),
      ‖integrand X h (center q a + β) - midModel X h q a (center q a + β)‖ ≤
        68 * (q : ℝ) * (Q X : ℝ) ^ 2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) *
          errorEnvelope M (2 * X) := by
    intro β hβ
    rw [Set.uIoc_of_le hord.2.1] at hβ
    have hbw : |β| ≤ delta X q := abs_le.mpr ⟨by linarith [hord.1, hβ.1], by linarith [hord.2.2, hβ.2]⟩
    rw [Real.norm_eq_abs]
    unfold integrand midModel
    have hsub : center q a + β - center q a = β := by ring
    rw [hsub, ← sub_mul, abs_mul]
    have hcos : |Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hsqdiff : |‖SX X (center q a + β)‖ ^ 2 - ‖unitMean q a * VX X β‖ ^ 2| ≤
        ‖SX X (center q a + β) - unitMean q a * VX X β‖ *
          (‖SX X (center q a + β)‖ + ‖unitMean q a * VX X β‖) := by
      have hid : ‖SX X (center q a + β)‖ ^ 2 - ‖unitMean q a * VX X β‖ ^ 2 =
          (‖SX X (center q a + β)‖ - ‖unitMean q a * VX X β‖) *
            (‖SX X (center q a + β)‖ + ‖unitMean q a * VX X β‖) := by ring
      rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum_norm : ‖SX X (center q a + β)‖ + ‖unitMean q a * VX X β‖ ≤
        2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
      have h1 := norm_SX_le (by omega) hXB (center q a + β)
      have h2 : ‖unitMean q a * VX X β‖ ≤ (X : ℝ) := by
        rw [norm_mul]
        calc ‖unitMean q a‖ * ‖VX X β‖ ≤ 1 * (X : ℝ) :=
              mul_le_mul (norm_unitMean_le q a hq) (norm_VX_le hXB β) (norm_nonneg _) zero_le_one
          _ = (X : ℝ) := one_mul _
      have h3 : (X : ℝ) ≤ (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by nlinarith
      linarith
    have hfac : 1 + 2 * Real.pi * ((2 * X : ℕ) : ℝ) * |β| ≤ 17 * (Q X : ℝ) ^ 2 := by
      have h2Xδ : ((2 * X : ℕ) : ℝ) * delta X q = 2 * (Q X : ℝ) ^ 2 / (q : ℝ) := by
        unfold delta
        push_cast
        field_simp
      have hle1 : ((2 * X : ℕ) : ℝ) * |β| ≤ 2 * (Q X : ℝ) ^ 2 := by
        calc ((2 * X : ℕ) : ℝ) * |β| ≤ ((2 * X : ℕ) : ℝ) * delta X q :=
              mul_le_mul_of_nonneg_left hbw (by positivity)
          _ = 2 * (Q X : ℝ) ^ 2 / (q : ℝ) := h2Xδ
          _ ≤ 2 * (Q X : ℝ) ^ 2 := div_le_self (by positivity) hq1
      have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have hQ2ge1 : (1 : ℝ) ≤ (Q X : ℝ) ^ 2 := by nlinarith
      have hmul : 2 * Real.pi * (((2 * X : ℕ) : ℝ) * |β|) ≤ 8 * (2 * (Q X : ℝ) ^ 2) :=
        mul_le_mul hpi hle1 (by positivity) (by norm_num)
      linarith
    have happ : ‖SX X (center q a + β) - unitMean q a * VX X β‖ ≤
        34 * (q : ℝ) * (Q X : ℝ) ^ 2 * errorEnvelope M (2 * X) := by
      refine (SX_approx_error (by omega) hXB).trans ?_
      have hpre2 : 2 * prefixError (2 * X) (center q a) (unitMean q a) ≤
          2 * ((q : ℝ) * errorEnvelope M (2 * X)) := by linarith
      calc 2 * prefixError (2 * X) (center q a) (unitMean q a) *
            (1 + 2 * Real.pi * ((2 * X : ℕ) : ℝ) * |β|)
          ≤ (2 * ((q : ℝ) * errorEnvelope M (2 * X))) * (17 * (Q X : ℝ) ^ 2) :=
            mul_le_mul hpre2 hfac (by positivity) (by positivity)
        _ = 34 * (q : ℝ) * (Q X : ℝ) ^ 2 * errorEnvelope M (2 * X) := by ring
    calc |‖SX X (center q a + β)‖ ^ 2 - ‖unitMean q a * VX X β‖ ^ 2| *
          |Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β))|
        ≤ |‖SX X (center q a + β)‖ ^ 2 - ‖unitMean q a * VX X β‖ ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |‖SX X (center q a + β)‖ ^ 2 - ‖unitMean q a * VX X β‖ ^ 2| := mul_one _
      _ ≤ ‖SX X (center q a + β) - unitMean q a * VX X β‖ *
            (‖SX X (center q a + β)‖ + ‖unitMean q a * VX X β‖) := hsqdiff
      _ ≤ (34 * (q : ℝ) * (Q X : ℝ) ^ 2 * errorEnvelope M (2 * X)) *
            (2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) :=
          mul_le_mul happ hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 68 * (q : ℝ) * (Q X : ℝ) ^ 2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) *
            errorEnvelope M (2 * X) := by ring
  have hlen : |myRight X q a - myLeft X q a| ≤ 2 * delta X q := by
    rw [abs_le]
    constructor <;> linarith [hord.1, hord.2.1, hord.2.2]
  have hmul_cancel : (q : ℝ) * (X : ℝ) * (2 * delta X q) = 2 * (Q X : ℝ) ^ 2 := by
    unfold delta
    field_simp
  rw [← Real.norm_eq_abs]
  calc ‖∫ β in myLeft X q a..myRight X q a,
        (integrand X h (center q a + β) - midModel X h q a (center q a + β))‖
      ≤ (68 * (q : ℝ) * (Q X : ℝ) ^ 2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) *
          errorEnvelope M (2 * X)) * |myRight X q a - myLeft X q a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ (68 * (q : ℝ) * (Q X : ℝ) ^ 2 * (X : ℝ) * Real.log ((2 * X : ℕ) : ℝ) *
          errorEnvelope M (2 * X)) * (2 * delta X q) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 68 * ((q : ℝ) * (X : ℝ) * (2 * delta X q)) * (Q X : ℝ) ^ 2 *
          Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by ring
    _ = 136 * (Q X : ℝ) ^ 4 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by
        rw [hmul_cancel]
        ring

lemma arc_err2_bound {X h q a : ℕ}
    (hX : 1000000 < X) (hq : 0 < q) (ha : a ≤ q) (hh : (h : ℝ) ≤ Real.sqrt (X : ℝ)) :
    |∫ β in myLeft X q a..myRight X q a,
      (midModel X h q a (center q a + β) - frozenModel X h q a (center q a + β))| ≤
      4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ) := by
  have hXB : X ≤ B X := (X_lt_B hX).le
  have hord := clipped_order (X := X) hq ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hC : ∀ β ∈ Set.uIoc (myLeft X q a) (myRight X q a),
      ‖midModel X h q a (center q a + β) - frozenModel X h q a (center q a + β)‖ ≤
        (X : ℝ) ^ 2 * (2 * Real.pi * Real.sqrt (X : ℝ) * delta X q) := by
    intro β hβ
    rw [Set.uIoc_of_le hord.2.1] at hβ
    have hbw : |β| ≤ delta X q := abs_le.mpr ⟨by linarith [hord.1, hβ.1], by linarith [hord.2.2, hβ.2]⟩
    rw [Real.norm_eq_abs]
    unfold midModel frozenModel
    have hsub : center q a + β - center q a = β := by ring
    rw [hsub, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hnorm_mv : ‖unitMean q a * VX X β‖ ^ 2 ≤ (X : ℝ) ^ 2 := by
      have h1 : ‖unitMean q a * VX X β‖ ≤ (X : ℝ) := by
        rw [norm_mul]
        calc ‖unitMean q a‖ * ‖VX X β‖ ≤ 1 * (X : ℝ) :=
              mul_le_mul (norm_unitMean_le q a hq) (norm_VX_le hXB β) (norm_nonneg _) zero_le_one
          _ = (X : ℝ) := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcos_lip : |Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β)) -
        Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)| ≤
        2 * Real.pi * Real.sqrt (X : ℝ) * delta X q := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul
        ((2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β))
        ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hdiff : (2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β) -
          (2 : ℝ) * Real.pi * (h : ℝ) * center q a = 2 * Real.pi * (h : ℝ) * β := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (h : ℝ))] at hlip
      calc |Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * (center q a + β)) -
            Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)|
          ≤ 2 * Real.pi * (h : ℝ) * |β| := hlip
        _ ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * delta X q := by
            have h1 : 2 * Real.pi * (h : ℝ) ≤ 2 * Real.pi * Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
            exact mul_le_mul h1 hbw (abs_nonneg _) (by positivity)
    exact mul_le_mul hnorm_mv hcos_lip (abs_nonneg _) (by positivity)
  have hlen : |myRight X q a - myLeft X q a| ≤ 2 * delta X q := by
    rw [abs_le]
    constructor <;> linarith [hord.1, hord.2.1, hord.2.2]
  have hsq_eq : (X : ℝ) ^ 2 * (2 * Real.pi * Real.sqrt (X : ℝ) * delta X q) * (2 * delta X q) =
      4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ) ^ 2 := by
    unfold delta
    field_simp
    ring
  have hδnn : 0 ≤ delta X q := delta_nonneg X q
  rw [← Real.norm_eq_abs]
  calc ‖∫ β in myLeft X q a..myRight X q a,
        (midModel X h q a (center q a + β) - frozenModel X h q a (center q a + β))‖
      ≤ ((X : ℝ) ^ 2 * (2 * Real.pi * Real.sqrt (X : ℝ) * delta X q)) *
          |myRight X q a - myLeft X q a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ ((X : ℝ) ^ 2 * (2 * Real.pi * Real.sqrt (X : ℝ) * delta X q)) * (2 * delta X q) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ) ^ 2 := hsq_eq
    _ ≤ 4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith

/-! ### Part 5: Frozen model equals singular-series sum with Wcut -/

lemma ram_one_real (q : ℕ) : ∃ r : ℝ, ram q 1 = (r : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by simp [ram]⟩
  | prime_pow p k hp =>
    cases k with
    | zero => exact ⟨1, by simp [ram_one]⟩
    | succ j =>
      cases j with
      | zero =>
        have h1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
        refine ⟨-1, ?_⟩
        rw [pow_one, ram_prime hp 1, ite_eq_right h1]
        norm_num
      | succ m =>
        have h1 : ¬ p ^ (m + 2) ∣ 1 := fun h =>
          hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega)).trans h))
        have h2 : ¬ p ^ (m + 1) ∣ 1 := fun h =>
          hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega)).trans h))
        refine ⟨0, ?_⟩
        rw [ram_primePower p (m + 1) 1 hp, ite_eq_right h1, ite_eq_right h2]
        simp
  | coprime a b ha hb hab ia ib =>
    obtain ⟨ra, hra⟩ := ia
    obtain ⟨rb, hrb⟩ := ib
    refine ⟨ra * rb, ?_⟩
    rw [ram_mul (by omega) (by omega) hab, hra, hrb, Complex.ofReal_mul]

lemma norm_sq_unitMean_eq {q a : ℕ} (ha : a.Coprime q) :
    ((‖unitMean q a‖ ^ 2 : ℝ) : ℂ) = (unitMean q a) ^ 2 := by
  obtain ⟨r, hr⟩ := ram_one_real q
  rw [unitMean_eq_ram ha, hr]
  have hcast : ((r : ℂ) / (q.totient : ℂ)) = ((r / (q.totient : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

lemma sum_norm_sq_cos_eq_coefficient_re (q h : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)) =
      (coefficient q h).re := by
  rw [← sum_centers_eq_coefficient q h, Complex.re_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  rw [← norm_sq_unitMean_eq hcop, Complex.re_ofReal_mul]
  congr 1
  unfold phase center
  rw [Complex.exp_ofReal_mul_I_re]
  have harg : 2 * Real.pi * (-(h : ℝ) * ((a : ℝ) / (q : ℝ))) =
      -((2 : ℝ) * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by ring
  rw [harg, Real.cos_neg]

lemma frozenModel_sum_eq {X h : ℕ} (hQ1 : 1 ≤ Q X) (hsep : 2 * (Q X) ^ 3 < X) :
    (∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ numerators q,
      ∫ β in myLeft X q a..myRight X q a, frozenModel X h q a (center q a + β)) =
      ∑ q ∈ Finset.Icc 1 (Q X), (coefficient q h).re * Wcut X q := by
  have hcVX : Continuous (fun β : ℝ => ‖VX X β‖ ^ 2) := by
    have : Continuous (VX X) := by unfold VX phase; fun_prop
    exact this.norm.pow 2
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  rw [Wcut, ite_eq_left hqQ]
  by_cases hq_eq : q = 1
  · subst hq_eq
    have hnum1 : numerators 1 = {0, 1} := by decide
    rw [hnum1, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    obtain ⟨hl0, hr0, hl1, hr1⟩ := q_one_ends hQ1 hsep
    rw [hl0, hr0, hl1, hr1]
    have hu0 : ‖unitMean 1 0‖ ^ 2 = 1 := by
      rw [unitMean_eq_ram (by decide : Nat.Coprime 0 1), ram_one]
      simp
    have hu1 : ‖unitMean 1 1‖ ^ 2 = 1 := by
      rw [unitMean_eq_ram (by decide : Nat.Coprime 1 1), ram_one]
      simp
    have hcos0 : Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center 1 0) = 1 := by
      simp [center]
    have hcos1 : Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center 1 1) = 1 := by
      unfold center
      have harg : (2 : ℝ) * Real.pi * (h : ℝ) * ((1 : ℕ) / (1 : ℕ)) = (h : ℝ) * (2 * Real.pi) := by
        simp [mul_comm, mul_left_comm]
      rw [harg]
      exact Real.cos_nat_mul_two_pi h
    have hf0 : ∀ β : ℝ, frozenModel X h 1 0 (center 1 0 + β) = ‖VX X β‖ ^ 2 := by
      intro β
      unfold frozenModel
      have hs : center 1 0 + β - center 1 0 = β := by ring
      rw [hs, norm_mul, mul_pow, hu0, hcos0, one_mul, mul_one]
    have hf1 : ∀ β : ℝ, frozenModel X h 1 1 (center 1 1 + β) = ‖VX X β‖ ^ 2 := by
      intro β
      unfold frozenModel
      have hs : center 1 1 + β - center 1 1 = β := by ring
      rw [hs, norm_mul, mul_pow, hu1, hcos1, one_mul, mul_one]
    simp_rw [hf0, hf1]
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hcVX.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcVX.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    rw [coefficient_one, Complex.one_re, one_mul]
    rfl
  · have hq2 : 2 ≤ q := by omega
    have hnumq : numerators q = (Finset.range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [numerators, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hlt, hcop⟩
        refine ⟨?_, hcop⟩
        by_contra hge
        have haq : a = q := by omega
        rw [haq, Nat.coprime_self] at hcop
        omega
      · intro ⟨hlt, hcop⟩
        exact ⟨by omega, hcop⟩
    have hterm : ∀ a ∈ numerators q,
        (∫ β in myLeft X q a..myRight X q a, frozenModel X h q a (center q a + β)) =
          (‖unitMean q a‖ ^ 2 * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)) * W X q := by
      intro a ha
      obtain ⟨hl, hr⟩ := uncut_arc hQ1 hsep hq2 ha
      rw [hl, hr]
      have hf : ∀ β : ℝ, frozenModel X h q a (center q a + β) =
          (‖unitMean q a‖ ^ 2 * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * center q a)) *
            ‖VX X β‖ ^ 2 := by
        intro β
        unfold frozenModel
        have hs : center q a + β - center q a = β := by ring
        rw [hs, norm_mul, mul_pow]
        ring
      simp_rw [hf]
      rw [intervalIntegral.integral_const_mul]
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hnumq, sum_norm_sq_cos_eq_coefficient_re]

/-! ### Part 6: Strengthened singular-series lower bound keeping p = 2 explicitly -/

lemma coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q) (hs : ¬ Squarefree q) :
    coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

lemma coefficient_prime_product (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      coefficient_mul hprime.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

lemma reindex_denominators (m n : ℕ) (f : ℕ → ℝ) (hcut : ∀ q, m < q → f q = 0) :
    (∑ q ∈ Finset.Icc 1 m, (coefficient q n).re * f q) =
      ∑ t ∈ ((Finset.range (m + 1)).filter Nat.Prime).powerset,
        (∏ p ∈ t, localCoefficient p n) * f (∏ p ∈ t, p) := by
  classical
  let P := (Finset.range (m + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_not_squarefree n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
          Nat.prime_of_mem_primeFactors hp⟩
    have hc := coefficient_prime_product n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub,
      fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [coefficient_prime_product n t (hprime ht), Complex.ofReal_re]

lemma signed_powerset_floor (n : ℕ) (f : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ f k)
    (hmono : ∀ i j, 0 < i → i ≤ j → f j ≤ f i)
    (Bset Gset : Finset ℕ) (hB : ∀ p ∈ Bset, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ Gset, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    f d / 3 ≤ ∑ t ∈ (Gset ∪ Bset).powerset,
      (∏ p ∈ t, localCoefficient p n) * f (d * ∏ p ∈ t, p) := by
  classical
  induction Gset using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) f hnonneg hmono hd).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    simp [localCoefficient, badFactor, (hB p (Finset.mem_powerset.mp ht hp)).2]
  | @insert p Gset hp ih =>
    have hp' := hG p (Finset.mem_insert_self _ _)
    have hG' : ∀ r ∈ Gset, r.Prime ∧ r ∣ n := fun r hr => hG _ (Finset.mem_insert_of_mem hr)
    have hpB : p ∉ Bset := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ Gset ∪ Bset := by simp [hp, hpB]
    have hsign : 0 ≤ localCoefficient p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [localCoefficient, hp'.2, le_of_lt h]
    rw [Finset.insert_union, Finset.sum_powerset_insert hpGB]
    have hsecond : 0 ≤ ∑ t ∈ (Gset ∪ Bset).powerset,
        (∏ r ∈ insert p t, localCoefficient r n) * f (d * ∏ r ∈ insert p t, r) := by
      calc 0 ≤ localCoefficient p n *
            (∑ t ∈ (Gset ∪ Bset).powerset,
              (∏ r ∈ t, localCoefficient r n) * f (d * p * ∏ r ∈ t, r)) :=
            mul_nonneg hsign
              ((div_nonneg (hnonneg _) (by norm_num)).trans
                (ih hG' _ (Nat.mul_pos hd hp'.1.pos)))
        _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t ht
            have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
            rw [Finset.prod_insert hpt, Finset.prod_insert hpt,
              ← mul_assoc d, mul_assoc (localCoefficient p n)]
    linarith [ih hG' d hd]

theorem arithmetic_floor_two {m n : ℕ} (hm : 2 ≤ m) (hn : Even n) (f : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ f k) (hmono : ∀ i j, 0 < i → i ≤ j → f j ≤ f i)
    (hcut : ∀ q, m < q → f q = 0) :
    (f 1 + f 2) / 3 ≤ ∑ q ∈ Finset.Icc 1 m, (coefficient q n).re * f q := by
  classical
  let P := (Finset.range (m + 1)).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let Bset := P.filter (fun p => ¬ p ∣ n)
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hn
  have h2G : 2 ∈ G := by
    simp only [G, P, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, Nat.prime_two⟩, h2dvd⟩
  let G' := G.erase 2
  have hGeq : insert 2 G' = G := Finset.insert_erase h2G
  have hGB : insert 2 G' ∪ Bset = P := by
    rw [hGeq]
    ext p
    simp [G, Bset]
    tauto
  have hB (p : ℕ) (hp : p ∈ Bset) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ h2dvd)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG' (p : ℕ) (hp : p ∈ G') : p.Prime ∧ p ∣ n := by
    have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
    exact ⟨(Finset.mem_filter.mp hp'.1).2, hp'.2⟩
  have h2notB : 2 ∉ Bset := fun h => (hB 2 h).2 h2dvd
  have h2not : 2 ∉ G' ∪ Bset := by simp [G', h2notB]
  have hloc2 : localCoefficient 2 n = 1 := by
    unfold localCoefficient
    rw [ite_eq_left h2dvd]
    norm_num
  rw [reindex_denominators m n f hcut]
  change (f 1 + f 2) / 3 ≤ ∑ t ∈ P.powerset, (∏ p ∈ t, localCoefficient p n) * f (∏ p ∈ t, p)
  rw [← hGB, Finset.insert_union, Finset.sum_powerset_insert h2not]
  have hfirst : f 1 / 3 ≤ ∑ t ∈ (G' ∪ Bset).powerset,
      (∏ p ∈ t, localCoefficient p n) * f (∏ p ∈ t, p) := by
    simpa only [one_mul] using signed_powerset_floor n f hnonneg hmono Bset G' hB hG' 1 zero_lt_one
  have hsecond : f 2 / 3 ≤ ∑ t ∈ (G' ∪ Bset).powerset,
      (∏ p ∈ insert 2 t, localCoefficient p n) * f (∏ p ∈ insert 2 t, p) := by
    have hraw := signed_powerset_floor n f hnonneg hmono Bset G' hB hG' 2 (by decide)
    refine hraw.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun t ht => ?_
    have h2t : 2 ∉ t := fun h => h2not (Finset.mem_powerset.mp ht h)
    rw [Finset.prod_insert h2t, Finset.prod_insert h2t, hloc2, one_mul]
  linarith

/-! ### Part 7: Weight properties, asymptotic errors, and main theorem -/

lemma Wcut_nonneg (X q : ℕ) : 0 ≤ Wcut X q := by
  unfold Wcut
  split_ifs
  · unfold W
    exact intervalIntegral.integral_nonneg (by linarith [delta_nonneg X q])
      (fun _ _ => sq_nonneg _)
  · exact le_rfl

lemma Wcut_mono (X : ℕ) (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : Wcut X j ≤ Wcut X i := by
  unfold Wcut
  by_cases hj : j ≤ Q X
  · have hiQ : i ≤ Q X := hij.trans hj
    rw [ite_eq_left hj, ite_eq_left hiQ]
    unfold W
    have hd : delta X j ≤ delta X i := by
      unfold delta
      by_cases hX : X = 0
      · subst hX; simp
      · have hXr : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
        have hir : (0 : ℝ) < i := by exact_mod_cast hi
        have hijr : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_right hijr hXr.le)
    have hc : Continuous (fun β : ℝ => ‖VX X β‖ ^ 2) := by
      have : Continuous (VX X) := by unfold VX phase; fun_prop
      exact this.norm.pow 2
    exact intervalIntegral.integral_mono_interval (neg_le_neg hd)
      (by linarith [delta_nonneg X j]) hd (Eventually.of_forall fun _ => sq_nonneg _)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  · rw [ite_eq_right hj]
    split_ifs
    · unfold W
      exact intervalIntegral.integral_nonneg (by linarith [delta_nonneg X i])
        (fun _ _ => sq_nonneg _)
    · exact le_rfl

lemma W_ge_nine_tenths {X q : ℕ} (hX20 : 2 ^ 20 ≤ X) (hsep : 2 * (Q X) ^ 3 < X)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (9 / 10 : ℝ) * (X : ℝ) ≤ W X q := by
  have hX106 : 1000000 < X := by omega
  have hXB : X ≤ B X := (X_lt_B hX106).le
  have hQ20 : 20 ≤ Q X := Q_ge_20 hX20
  have hd0 : 0 < delta X q := delta_pos (by omega) (by omega) (by omega)
  have hd_half : delta X q ≤ 1 / 2 := (delta_lt_half (by omega) hsep hq1).le
  have hW_eq : W X q = ∫ β in -delta X q..delta X q, ‖dirSum (B X - X) β‖ ^ 2 := by
    unfold W
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [VX_norm_eq_dirSum X hXB β]
  rw [hW_eq]
  have hlow := dirSum_window_lower (B X - X) hd0 hd_half
  have hlen : (999 / 1000 : ℝ) * (X : ℝ) ≤ ((B X - X : ℕ) : ℝ) := by
    have h2L := two_pow_L_le_div_thousand hX106
    have hnat : 999 * X ≤ 1000 * (B X - X) := by unfold B; omega
    have hcast : (999 : ℝ) * (X : ℝ) ≤ 1000 * ((B X - X : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have htail : 1 / (2 * delta X q) ≤ (1 / 400 : ℝ) * (X : ℝ) := by
    unfold delta
    have hQr : (20 : ℝ) ≤ Q X := by exact_mod_cast hQ20
    have hqr : (q : ℝ) ≤ 2 := by exact_mod_cast hq2
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hQpos : (0 : ℝ) < Q X := by linarith
    have heq : 1 / (2 * ((Q X : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ)))) =
        (q : ℝ) * (X : ℝ) / (2 * (Q X : ℝ) ^ 2) := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
      field_simp
    rw [heq, div_le_iff₀ (by positivity)]
    have hQ2 : (400 : ℝ) ≤ (Q X : ℝ) ^ 2 := by nlinarith
    have h1 : (q : ℝ) ≤ (1 / 400 : ℝ) * (2 * (Q X : ℝ) ^ 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hX0.le
    linarith
  linarith

lemma log_pow5_div_sqrt_tendsto :
    Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have h5 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 10 : ℝ)) ^ 5) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 5 ≠ 0)] using h1.pow 5
  have hcomp := h5.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  simp only [Function.comp_def, div_pow]
  congr 1
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  rw [← Real.rpow_natCast, ← Real.rpow_mul hXnn, Real.sqrt_eq_rpow]
  norm_num

lemma two_mul_tendsto : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun X hX => by omega⟩

theorem main_asymptotic :
    ∃ N : ℕ, ∀ X ≥ max N 3, 1000000 < X →
      ∀ a ∈ Finset.Icc 1 (L X / 2),
      ∀ b ∈ Finset.Icc (L X / 2 + 1) (L X),
        (1 / 2 : ℝ) * (X : ℝ) ≤
          ∫ t in (0 : ℝ)..1, (myArcs X).indicator (integrand X (2 ^ b - 2 ^ a)) t := by
  obtain ⟨M, hM, hpre_all⟩ := uniform_prefix_error
  have hpre2 : ∀ᶠ X : ℕ in atTop, ∀ q a : ℕ, 0 < q → q ≤ cutoff (2 * X) →
      prefixError (2 * X) ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M (2 * X) :=
    two_mul_tendsto.eventually hpre_all
  have hsave2 : Tendsto (fun X : ℕ =>
      (Real.log ((2 * X : ℕ) : ℝ)) ^ 10 * errorEnvelope M (2 * X) / ((2 * X : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (envelope_saving M).comp two_mul_tendsto
  have herr1_t : Tendsto (fun X : ℕ =>
      34816 * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 10 * errorEnvelope M (2 * X) / ((2 * X : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hsave2.const_mul (34816 : ℝ)
  have herr2_t : Tendsto (fun X : ℕ =>
      256 * Real.pi * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using log_pow5_div_sqrt_tendsto.const_mul (256 * Real.pi)
  have hsep_t : Tendsto (fun X : ℕ =>
      16 * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using log_pow5_div_sqrt_tendsto.const_mul (16 : ℝ)
  have hlog : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hev : ∀ᶠ X : ℕ in atTop,
      1000000 < X →
      ∀ a ∈ Finset.Icc 1 (L X / 2),
      ∀ b ∈ Finset.Icc (L X / 2 + 1) (L X),
        (1 / 2 : ℝ) * (X : ℝ) ≤
          ∫ t in (0 : ℝ)..1, (myArcs X).indicator (integrand X (2 ^ b - 2 ^ a)) t := by
    filter_upwards [hpre2, hlog, eventually_ge_atTop (2 ^ 20 : ℕ),
      herr1_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 40),
      herr2_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 40),
      hsep_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with
      X hpre hL1 hX20 hE1lt hE2lt hseplt
    intro hX106 a ha b hb
    set h : ℕ := 2 ^ b - 2 ^ a
    obtain ⟨heven, hh_sqrt⟩ := shift_even_and_le_sqrt (by omega) ha hb
    have hQ20 : 20 ≤ Q X := Q_ge_20 hX20
    have hQ1 : 1 ≤ Q X := by omega
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hsep : 2 * (Q X) ^ 3 < X := by
      have hQle := Q_le_two_log (by omega : 2 ≤ X)
      have hQ3 : (2 : ℝ) * (Q X : ℝ) ^ 3 ≤ 16 * (Real.log (X : ℝ)) ^ 3 := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (Q X)) hQle 3
        linarith
      have hL35 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hL1 (by decide)
      have hsqle : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
        nlinarith [Real.sq_sqrt hXpos.le]
      have hdiv : 16 * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ≤
          16 * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ)) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div₀ (by positivity) hL35 hsqrt_pos hsqle
      have hlt1 : 2 * (Q X : ℝ) ^ 3 / (X : ℝ) < 1 := by
        have := div_le_div_of_nonneg_right hQ3 hXpos.le
        linarith
      have hlt2 : (2 : ℝ) * (Q X : ℝ) ^ 3 < (X : ℝ) := (div_lt_one hXpos).mp hlt1
      exact_mod_cast hlt2
    have hL2 : 1 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
      have := Real.log_le_log hXpos (by exact_mod_cast (show X ≤ 2 * X by omega) :
        (X : ℝ) ≤ ((2 * X : ℕ) : ℝ))
      linarith
    have hcont_int : Continuous (integrand X h) := by
      unfold integrand SX phase
      fun_prop
    rw [arcs_integral_split hsep hcont_int]
    have hcont_mid (q a' : ℕ) : Continuous (fun β : ℝ => midModel X h q a' (center q a' + β)) := by
      unfold midModel VX phase
      fun_prop
    have hcont_froz (q a' : ℕ) : Continuous (fun β : ℝ => frozenModel X h q a' (center q a' + β)) := by
      unfold frozenModel VX phase
      fun_prop
    have hcont_act (q a' : ℕ) : Continuous (fun β : ℝ => integrand X h (center q a' + β)) :=
      hcont_int.comp (continuous_const.add continuous_id)
    have hdecomp :
        (∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a', integrand X h (center q a' + β)) =
        (∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a', frozenModel X h q a' (center q a' + β)) +
        (∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a',
            (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))) +
        (∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a',
            (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      have i1 := (hcont_act q a').intervalIntegrable (μ := MeasureTheory.volume)
        (myLeft X q a') (myRight X q a')
      have i2 := (hcont_mid q a').intervalIntegrable (μ := MeasureTheory.volume)
        (myLeft X q a') (myRight X q a')
      have i3 := (hcont_froz q a').intervalIntegrable (μ := MeasureTheory.volume)
        (myLeft X q a') (myRight X q a')
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub i2 i3]
      ring
    rw [hdecomp, frozenModel_sum_eq hQ1 hsep]
    have hmain_floor : (3 / 5 : ℝ) * (X : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 (Q X), (coefficient q h).re * Wcut X q := by
      have hfl := arithmetic_floor_two (m := Q X) (n := h) (by omega) heven (Wcut X)
        (Wcut_nonneg X) (Wcut_mono X) (fun q hq => by unfold Wcut; rw [ite_eq_right (not_le.mpr hq)])
      have hW1 : (9 / 10 : ℝ) * (X : ℝ) ≤ Wcut X 1 := by
        unfold Wcut
        rw [ite_eq_left (by omega)]
        exact W_ge_nine_tenths hX20 hsep le_rfl (by decide)
      have hW2 : (9 / 10 : ℝ) * (X : ℝ) ≤ Wcut X 2 := by
        unfold Wcut
        rw [ite_eq_left (by omega)]
        exact W_ge_nine_tenths hX20 hsep (by decide) le_rfl
      linarith
    have hErr1 : |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
        ∫ β in myLeft X q a'..myRight X q a',
          (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))| ≤
        (1 / 40 : ℝ) * (X : ℝ) := by
      have henv : 0 ≤ errorEnvelope M (2 * X) := errorEnvelope_nonneg hM.le hL2
      set B1 := 136 * (Q X : ℝ) ^ 4 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X)
      have hB1 : 0 ≤ B1 := by positivity
      have hsum1 : |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a',
            (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))| ≤
          272 * (Q X : ℝ) ^ 6 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by
        calc |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
              ∫ β in myLeft X q a'..myRight X q a',
                (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))|
            ≤ ∑ q ∈ Finset.Icc 1 (Q X), |∑ a' ∈ numerators q,
                ∫ β in myLeft X q a'..myRight X q a',
                  (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Finset.Icc 1 (Q X), (2 * (Q X : ℝ) * B1) := by
              refine Finset.sum_le_sum fun q hq => ?_
              obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
              calc |∑ a' ∈ numerators q,
                    ∫ β in myLeft X q a'..myRight X q a',
                      (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))|
                  ≤ ∑ a' ∈ numerators q,
                      |∫ β in myLeft X q a'..myRight X q a',
                        (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _a' ∈ numerators q, B1 := by
                    refine Finset.sum_le_sum fun a' ha' => ?_
                    have hale := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
                    exact arc_err1_bound hX106 hQ1 hq1 hale hL2 hM.le
                      (hpre q a' hq1 (hqQ.trans (Q_le_cutoff_two_X (by omega))))
                _ = ((numerators q).card : ℝ) * B1 := by simp
                _ ≤ (2 * (Q X : ℝ)) * B1 := by
                    have hcard : (numerators q).card ≤ 2 * Q X := by
                      have h1 : (numerators q).card ≤ q + 1 :=
                        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
                      omega
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB1
          _ = ((Finset.Icc 1 (Q X)).card : ℝ) * (2 * (Q X : ℝ) * B1) := by simp
          _ = (Q X : ℝ) * (2 * (Q X : ℝ) * B1) := by
              rw [Nat.card_Icc]
              have : Q X + 1 - 1 = Q X := by omega
              rw [this]
          _ = 272 * (Q X : ℝ) ^ 6 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by
              dsimp [B1]; ring
      have hQle2 : (Q X : ℝ) ≤ 2 * Real.log ((2 * X : ℕ) : ℝ) := by
        have h1 := Q_le_two_log (by omega : 2 ≤ X)
        have h2 := Real.log_le_log hXpos (by exact_mod_cast (show X ≤ 2 * X by omega) :
          (X : ℝ) ≤ ((2 * X : ℕ) : ℝ))
        linarith
      have hQ6 : (Q X : ℝ) ^ 6 ≤ 64 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 6 := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (Q X)) hQle2 6
        linarith
      have hL7 : (Real.log ((2 * X : ℕ) : ℝ)) ^ 7 ≤ (Real.log ((2 * X : ℕ) : ℝ)) ^ 10 :=
        pow_le_pow_right₀ hL2 (by decide)
      have h2Xpos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by positivity
      calc |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
            ∫ β in myLeft X q a'..myRight X q a',
              (integrand X h (center q a' + β) - midModel X h q a' (center q a' + β))|
          ≤ 272 * (Q X : ℝ) ^ 6 * Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := hsum1
        _ ≤ 272 * (64 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 6) *
              Real.log ((2 * X : ℕ) : ℝ) * errorEnvelope M (2 * X) := by
            have := mul_le_mul_of_nonneg_left hQ6 (by norm_num : (0 : ℝ) ≤ 272)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right this (by linarith)) henv
        _ = 17408 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 7 * errorEnvelope M (2 * X) := by ring
        _ ≤ 17408 * (Real.log ((2 * X : ℕ) : ℝ)) ^ 10 * errorEnvelope M (2 * X) := by
            have := mul_le_mul_of_nonneg_left hL7 (by norm_num : (0 : ℝ) ≤ 17408)
            exact mul_le_mul_of_nonneg_right this henv
        _ = 34816 * ((Real.log ((2 * X : ℕ) : ℝ)) ^ 10 * errorEnvelope M (2 * X) /
              ((2 * X : ℕ) : ℝ)) * (X : ℝ) := by
            push_cast
            field_simp
            ring
        _ ≤ (1 / 40 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hE1lt.le hXpos.le
    have hErr2 : |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
        ∫ β in myLeft X q a'..myRight X q a',
          (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))| ≤
        (1 / 40 : ℝ) * (X : ℝ) := by
      have hsum2 : |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
          ∫ β in myLeft X q a'..myRight X q a',
            (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))| ≤
          8 * Real.pi * (Q X : ℝ) ^ 5 * Real.sqrt (X : ℝ) := by
        calc |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
              ∫ β in myLeft X q a'..myRight X q a',
                (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))|
            ≤ ∑ q ∈ Finset.Icc 1 (Q X), |∑ a' ∈ numerators q,
                ∫ β in myLeft X q a'..myRight X q a',
                  (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Finset.Icc 1 (Q X), (8 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
              have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
              calc |∑ a' ∈ numerators q,
                    ∫ β in myLeft X q a'..myRight X q a',
                      (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))|
                  ≤ ∑ a' ∈ numerators q,
                      |∫ β in myLeft X q a'..myRight X q a',
                        (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _a' ∈ numerators q, (4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ)) := by
                    refine Finset.sum_le_sum fun a' ha' => ?_
                    have hale := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
                    exact arc_err2_bound hX106 hq1 hale hh_sqrt
                _ = ((numerators q).card : ℝ) *
                      (4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ)) := by simp
                _ ≤ (2 * (q : ℝ)) *
                      (4 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) / (q : ℝ)) := by
                    have hcard : (numerators q).card ≤ 2 * q := by
                      have h1 : (numerators q).card ≤ q + 1 :=
                        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
                      omega
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
                _ = 8 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ) := by
                    field_simp
                    ring
          _ = ((Finset.Icc 1 (Q X)).card : ℝ) *
                (8 * Real.pi * (Q X : ℝ) ^ 4 * Real.sqrt (X : ℝ)) := by simp
          _ = 8 * Real.pi * (Q X : ℝ) ^ 5 * Real.sqrt (X : ℝ) := by
              rw [Nat.card_Icc]
              have : Q X + 1 - 1 = Q X := by omega
              rw [this]
              ring
      have hQ5 : (Q X : ℝ) ^ 5 ≤ 32 * (Real.log (X : ℝ)) ^ 5 := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (Q X)) (Q_le_two_log (by omega : 2 ≤ X)) 5
        linarith
      calc |∑ q ∈ Finset.Icc 1 (Q X), ∑ a' ∈ numerators q,
            ∫ β in myLeft X q a'..myRight X q a',
              (midModel X h q a' (center q a' + β) - frozenModel X h q a' (center q a' + β))|
          ≤ 8 * Real.pi * (Q X : ℝ) ^ 5 * Real.sqrt (X : ℝ) := hsum2
        _ ≤ 8 * Real.pi * (32 * (Real.log (X : ℝ)) ^ 5) * Real.sqrt (X : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ5 (by positivity)) (Real.sqrt_nonneg _)
        _ = 256 * Real.pi * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
            have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt hXpos.le
            calc 8 * Real.pi * (32 * (Real.log (X : ℝ)) ^ 5) * Real.sqrt (X : ℝ)
                = 256 * Real.pi * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ)) *
                    (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
                  field_simp [hsqrt_pos.ne']
                  ring
              _ = 256 * Real.pi * ((Real.log (X : ℝ)) ^ 5 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
                  rw [hsq]
        _ ≤ (1 / 40 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hE2lt.le hXpos.le
    have hE1neg := (abs_le.mp hErr1).1
    have hE2neg := (abs_le.mp hErr2).1
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N, fun X hX hX106 a ha b hb => hN X ((le_max_left N 3).trans hX) hX106 a ha b hb⟩

end

end Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux

theorem Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Ico x2 ((2 : ℕ) * x2 - (2 : ℕ) ^ (Nat.log (2 : ℕ) x2 / (2 : ℕ))), ↑(x1 x4) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) x3; have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) ^ (2 : ℕ) / (↑x6 * ↑x4)}; ∃ (x5 : ℕ), ∀ x6 ≥ Max.max x5 (3 : ℕ), (1000000 : ℕ) < x6 → ∀ x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ) / (2 : ℕ)), ∀ x11 ∈ Finset.Icc (Nat.log (2 : ℕ) x6 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x6 / (2 : ℕ)), (1 / 2 : ℝ) * ↑x6 ≤ intervalIntegral ((x4 x6).indicator fun (x13 : ℝ) => ‖x2 x6 x13‖ ^ (2 : ℕ) * Real.cos ((2 : ℝ) * Real.pi * ↑((2 : ℕ) ^ x11 - (2 : ℕ) ^ x9) * x13)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume) := by
  dsimp only
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.main_asymptotic
  refine ⟨N, fun X hX hX106 a ha b hb => ?_⟩
  have hmain := hN X hX hX106 a ha b hb
  have hSXeq : ∀ t : ℝ,
      Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.SX X t =
        ∑ k ∈ Finset.Ico X ((2 : ℕ) * X - (2 : ℕ) ^ (Nat.log (2 : ℕ) X / (2 : ℕ))),
          ((if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ) : ℝ) : ℂ) *
            Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ) * t) * Complex.I) := by
    intro t
    unfold Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.SX
      Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.win
      Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.B
      Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.L
      primeWeight phase
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (2 : ℝ) * Real.pi * ((k : ℝ) * t) = (2 : ℝ) * Real.pi * (k : ℝ) * t by ring]
  have hfun : (Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.myArcs X).indicator
      (Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.integrand X ((2 : ℕ) ^ b - (2 : ℕ) ^ a)) =
      {t : ℝ | ∃ (q a' : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Nat.log (2 : ℕ) X ∧ a' ≤ q ∧ a'.Coprime q ∧
        |t - (a' : ℝ) / (q : ℝ)| ≤ (Nat.log (2 : ℕ) X : ℝ) ^ (2 : ℕ) / ((q : ℝ) * (X : ℝ))}.indicator
        (fun t : ℝ =>
          ‖∑ k ∈ Finset.Ico X ((2 : ℕ) * X - (2 : ℕ) ^ (Nat.log (2 : ℕ) X / (2 : ℕ))),
            ((if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ) : ℝ) : ℂ) *
              Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ) * t) * Complex.I)‖ ^ (2 : ℕ) *
            Real.cos ((2 : ℝ) * Real.pi * ↑((2 : ℕ) ^ b - (2 : ℕ) ^ a) * t)) := by
    funext t
    have hset : Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.myArcs X =
        {t : ℝ | ∃ (q a' : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Nat.log (2 : ℕ) X ∧ a' ≤ q ∧ a'.Coprime q ∧
          |t - (a' : ℝ) / (q : ℝ)| ≤ (Nat.log (2 : ℕ) X : ℝ) ^ (2 : ℕ) / ((q : ℝ) * (X : ℝ))} := rfl
    rw [hset]
    by_cases ht : t ∈ {t : ℝ | ∃ (q a' : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Nat.log (2 : ℕ) X ∧ a' ≤ q ∧
        a'.Coprime q ∧ |t - (a' : ℝ) / (q : ℝ)| ≤
          (Nat.log (2 : ℕ) X : ℝ) ^ (2 : ℕ) / ((q : ℝ) * (X : ℝ))}
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      unfold Conjectures.Cuts.Taskf0c68bc71f0187523282d6a2_aux.integrand
      rw [hSXeq t]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  simpa only [hfun] using hmain
