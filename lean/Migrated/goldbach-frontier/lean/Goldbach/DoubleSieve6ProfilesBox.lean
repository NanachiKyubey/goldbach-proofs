import Goldbach.DoubleSieve6ProfilesCells
import Goldbach.DoubleSieve6ProfilesPrime
import Goldbach.DoubleSieve5ProfilesAuxRegular

/-! Exact continuous increments and limiting densities of the fixed fine boxes. -/

namespace Goldbach.DS6

open Finset Filter MeasureTheory DS5Plan DS5Profile
open scoped Classical Topology

noncomputable section

def fineExponents {J k : ℕ} (z : ℝ) (j : FineCell J k) : List (ℝ × ℝ) :=
  List.ofFn fun i => (max (fineLo J (j i)) z, max (fineHi J (j i)) z)

def fineContinuous {J k : ℕ} (g : Layout) (X : ℕ) (j : FineCell J k) : List (ℝ × ℝ) :=
  physicalBox (x X) (fineExponents (movingCutoff g X) j)

def fineUnitMass {J k : ℕ} (g : Layout) (X n : ℕ) (j : FineCell J k) : ℝ :=
  Real.log (x X) * (DSBox.cont (fineContinuous g X j) n -
    DSBox.cont (fineContinuous g X j) (↑(n - 1 : ℕ)))

def fineProfile {J k : ℕ} (s : Slot) (g : Layout) (j : FineCell J k) : DSWeight :=
  fun X n => commonCutoff s X n * fineUnitMass g X n j

def fineMass {J k : ℕ} (g : Layout) (j : FineCell J k) : ℝ :=
  sliceDensity (fineExponents g.cutoff j) 1

theorem fineExponents_bounded {J k : ℕ} (hJ : 0 < J) {z : ℝ} (hz : 1 / 8 ≤ z) (hz' : z ≤ 2)
    (j : FineCell J k) :
    ∀ ab ∈ fineExponents z j, (1 / 8 : ℝ) ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 2 := by
  intro ab hab
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
  dsimp only
  have hm : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hle : fineLo J (j i) ≤ fineHi J (j i) :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  have hhi : fineHi J (j i) ≤ 2 := by
    have h : (j i).val + 1 ≤ 2 * J := by have := (j i).isLt; omega
    exact (div_le_iff₀ hm).mpr (by exact_mod_cast h)
  exact ⟨hz.trans (le_max_right ..), max_le_max_right _ hle, max_le hhi hz'⟩

private theorem fineExponents_displacement {J k : ℕ} (s t : ℝ) (j : FineCell J k) :
    List.Forall₂ (fun e e' : ℝ × ℝ => |e.1 - e'.1| + |e.2 - e'.2| ≤ 2 * |s - t|)
      (fineExponents s j) (fineExponents t j) := by
  have h (c : ℝ) : |max c s - max c t| ≤ |s - t| := by
    simpa using abs_max_sub_max_le_max c s c t
  induction k with
  | zero => simp [fineExponents]
  | succ k ih =>
    simp only [fineExponents, List.ofFn_succ]
    apply List.Forall₂.cons _ (ih (fun i => j i.succ))
    dsimp only
    linarith [h (fineLo J (j 0)), h (fineHi J (j 0))]

theorem fineUnitMass_eq {J k X n : ℕ} (hJ : 0 < J) {g : Layout} (hX : 1 < X) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X) (h₁ : movingCutoff g X ≤ 2) (j : FineCell J k) :
    fineUnitMass g X n j = ∫ v in ((n : ℝ) - 1)..n,
      sliceDensity (fineExponents (movingCutoff g X) j) (Real.log v / Real.log (x X)) := by
  unfold fineUnitMass fineContinuous
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact box_coarea (Nat.one_lt_cast.mpr hX) (by norm_num : (0 : ℝ) < 1 / 8)
    (by intro h; have := congrArg List.length h; simp [fineExponents] at this; omega)
    (fineExponents_bounded hJ h₀ h₁ j) (by linarith) (by linarith)

private def fineDensityError : ℝ := 128 ^ 7 * (4 * 136 + 7 * 32)

private theorem fineUnitMass_close {J k X n : ℕ} (hJ : 0 < J) {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 16 ≤ X) (hlog : 1 ≤ Real.log (x X)) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7)
    (hn : X / 8 < n) (hn' : n ≤ Y X) (j : FineCell J k) :
    |fineUnitMass g X n j - sliceDensity (fineExponents g.cutoff j) 1| ≤
      fineDensityError / Real.log (x X) := by
  let l := fineExponents (movingCutoff g X) j
  let l' := fineExponents g.cutoff j
  let c := sliceDensity l' 1
  let ℓ := Real.log (x X)
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; linarith
  obtain ⟨hcut₀, hcut₁⟩ := movingCutoff_close (by omega : 1 < X) (by linarith : 0 < g.cutoff)
  have hb₀ : (1 / 8 : ℝ) ≤ movingCutoff g X := ht.le.trans hcut₀
  have hb₁ : movingCutoff g X ≤ 2 := by
    have he : (g.cutoff + 1) / ℓ ≤ g.cutoff + 1 := (div_le_iff₀ hℓ).mpr
      (le_mul_of_one_le_right (by linarith) hlog)
    linarith
  have hn₂ : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hxR : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hnlo : x X ≤ 8 * (n : ℝ) := by unfold x; exact_mod_cast (show X ≤ 8 * n by omega)
  have hnhi : (n : ℝ) ≤ 2 * x X := by unfold x Y at *; exact_mod_cast hn'
  have hlen : l.length = k := by simp [l, fineExponents]
  have hl := fineExponents_bounded hJ hb₀ hb₁ j
  have hl' := fineExponents_bounded hJ ht.le (by linarith : g.cutoff ≤ 2) j
  have hlen0 : 2 ≤ l.length := by rwa [hlen]
  have htAbs : |movingCutoff g X - g.cutoff| ≤ 2 / ℓ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hcut₀)]
    exact hcut₁.trans (div_le_div_of_nonneg_right (by linarith) hℓ.le)
  have hδ : 2 * |movingCutoff g X - g.cutoff| ≤ 4 / ℓ :=
    (mul_le_mul_of_nonneg_left htAbs (by norm_num)).trans_eq (by ring)
  have hE (v : ℝ) (hv₀ : x X / 16 ≤ v) (hv₁ : v ≤ 2 * x X) :
      |sliceDensity l (Real.log v / ℓ) - c| ≤ fineDensityError / ℓ := by
    let d := Real.log v / ℓ - 1
    have hd : |d| ≤ 4 / ℓ := log_scaled_close (by omega) hv₀ hv₁
    have hL := sliceDensity_translation_error (by norm_num : (0 : ℝ) < 1 / 8) hlen0 hl 1 d
    have he : 1 + d = Real.log v / ℓ := by dsimp [d]; ring
    rw [he, hlen] at hL
    norm_num at hL
    have hD := sliceDensity_endpoint_error (by norm_num : (0 : ℝ) < 1 / 8)
      (by positivity : 0 ≤ 2 * |movingCutoff g X - g.cutoff|) hlen0 hl hl'
      (fineExponents_displacement (movingCutoff g X) g.cutoff j) 1
    rw [hlen] at hD
    norm_num at hD
    have hp : (128 : ℝ) ^ (k - 1) ≤ 128 ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hkr : (k : ℝ) ≤ 7 := by exact_mod_cast hk'
    have hL' : |sliceDensity l (Real.log v / ℓ) - sliceDensity l 1| ≤
        (128 : ℝ) ^ 7 * 136 * (4 / ℓ) := hL.trans (by gcongr)
    have hD' : |sliceDensity l 1 - sliceDensity l' 1| ≤ (7 : ℝ) * 128 ^ 7 * (32 / ℓ) := by
      refine hD.trans ?_
      have hh : 2 * |movingCutoff g X - g.cutoff| / (1 / 8 : ℝ) ≤ 32 / ℓ := by
        exact (div_le_div_of_nonneg_right hδ (by norm_num)).trans_eq (by ring)
      exact mul_le_mul (mul_le_mul hkr hp (by positivity) (by norm_num)) hh (by positivity) (by positivity)
    calc _ ≤ |sliceDensity l (Real.log v / ℓ) - sliceDensity l 1| + |sliceDensity l 1 - c| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add hL' hD').trans_eq (by unfold fineDensityError; ring)
  rw [fineUnitMass_eq hJ (by omega) hn₂ hk hb₀ hb₁]
  have hmeas : Measurable fun v : ℝ => sliceDensity l (Real.log v / ℓ) :=
    (sliceDensity_measurable fun e he => (hl e he).2.1).comp (Real.measurable_log.div_const _)
  have hi := DSBox.intervalIntegrable_of_bdd hmeas (a := (n : ℝ) - 1) (b := (n : ℝ))
    (fun v => by
      rw [abs_of_nonneg (sliceDensity_nonneg (fun e he => ⟨by linarith [(hl e he).1], (hl e he).2.1⟩) _)]
      exact sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl _)
  have hconstant : (∫ _ in ((n : ℝ) - 1)..(n : ℝ), c) = c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  change |(∫ v in ((n : ℝ) - 1)..(n : ℝ), sliceDensity l (Real.log v / ℓ)) - c| ≤ _
  rw [← hconstant, ← intervalIntegral.integral_sub hi intervalIntegrable_const, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v =>
      sliceDensity l (Real.log v / ℓ) - c) (C := fineDensityError / ℓ)
    (a := (n : ℝ) - 1) (b := (n : ℝ)) (fun v hv => by
      rw [Set.uIoc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
      rw [Real.norm_eq_abs]
      exact hE v (by linarith [hv.1]) (hv.2.trans hnhi))
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using hnorm

private theorem fineUnitMass_abs_le {J k X n : ℕ} (hJ : 0 < J) {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 1 < X) (hn : 2 ≤ n) (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X)
    (h₁ : movingCutoff g X ≤ 2) (j : FineCell J k) : |fineUnitMass g X n j| ≤ 128 ^ (7 : ℕ) := by
  rw [fineUnitMass_eq hJ hX hn hk h₀ h₁]
  have hl := fineExponents_bounded hJ h₀ h₁ j
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => sliceDensity (fineExponents (movingCutoff g X) j) (Real.log v / Real.log (x X)))
    (a := (n : ℝ) - 1) (b := n) (C := 128 ^ (7 : ℕ)) (fun v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sliceDensity_nonneg (fun p hp =>
        ⟨by linarith [(hl p hp).1], (hl p hp).2.1⟩) _)]
      have hs := sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl (Real.log v / Real.log (x X))
      simp only [fineExponents, List.length_ofFn] at hs
      norm_num at hs
      exact hs.trans (pow_le_pow_right₀ (by norm_num) hk'))
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using h

private def fineIncrementBound : ℝ := 128 ^ 7 * 136 * 16

private theorem log_succ_le_inv {v : ℝ} (hv : 0 < v) :
    |Real.log (v + 1) - Real.log v| ≤ 1 / v := by
  have hv' : 0 < v + 1 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv (by linarith))),
    ← Real.log_div hv'.ne' hv.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hv' hv)).trans_eq (by field_simp; ring)

private theorem fineUnitMass_succ_le {J k X n : ℕ} (hJ : 0 < J) {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 16 ≤ X) (hlog : 1 ≤ Real.log (x X)) (hn : X / 8 < n)
    (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X) (h₁ : movingCutoff g X ≤ 2) (j : FineCell J k) :
    |fineUnitMass g X (n + 1) j - fineUnitMass g X n j| ≤ fineIncrementBound / x X := by
  let l := fineExponents (movingCutoff g X) j
  let f (v : ℝ) := sliceDensity l (Real.log v / Real.log (x X))
  have hl := fineExponents_bounded hJ h₀ h₁ j
  have hlen : l.length = k := List.length_ofFn
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hx₁₆ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hn₀ : 2 ≤ n := by omega
  have hv₀ : x X / 16 ≤ (n : ℝ) - 1 := by
    have h : x X ≤ 8 * (n : ℝ) := by unfold x; exact_mod_cast (show X ≤ 8 * n by omega)
    linarith
  have hlog₀ : 0 < Real.log (x X) := by linarith
  have hmeas := (sliceDensity_measurable fun p hp => (hl p hp).2.1).comp
    (Real.measurable_log.div_const (Real.log (x X)))
  have hf (v : ℝ) : |f v| ≤ (128 : ℝ) ^ k := by
    calc _ = sliceDensity l (Real.log v / Real.log (x X)) := abs_of_nonneg
          (sliceDensity_nonneg (fun p hp => ⟨by linarith [(hl p hp).1], (hl p hp).2.1⟩) _)
      _ ≤ _ := by
        have he := sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl (Real.log v / Real.log (x X))
        rw [← hlen]
        norm_num at he
        exact he
  rw [fineUnitMass_eq hJ (by omega) (by omega : 2 ≤ n + 1) hk h₀ h₁,
    fineUnitMass_eq hJ (by omega) hn₀ hk h₀ h₁]
  change |(∫ v in (↑(n + 1 : ℕ) - 1 : ℝ)..((n + 1 : ℕ) : ℝ), f v) -
    ∫ v in ((n : ℝ) - 1)..n, f v| ≤ _
  push_cast
  rw [show (n : ℝ) + 1 - 1 = ((n : ℝ) - 1) + 1 by ring,
    ← intervalIntegral.integral_comp_add_right f 1]
  have hi : IntervalIntegrable f volume ((n : ℝ) - 1) n :=
    DSBox.intervalIntegrable_of_bdd hmeas hf ((n : ℝ) - 1) n
  have hi' : IntervalIntegrable (fun v => f (v + 1)) volume ((n : ℝ) - 1) n :=
    DSBox.intervalIntegrable_of_bdd (hmeas.comp (measurable_id.add_const 1))
    (fun v => hf (v + 1)) ((n : ℝ) - 1) n
  rw [← intervalIntegral.integral_sub hi' hi, ← Real.norm_eq_abs]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v => f (v + 1) - f v)
    (a := (n : ℝ) - 1) (b := n) (C := fineIncrementBound / x X) (fun v hv => by
      rw [Set.uIoc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
      have hv' : x X / 16 ≤ v := hv₀.trans hv.1.le
      have hvpos : 0 < v := (div_pos hx (by norm_num : (0 : ℝ) < 16)).trans_le hv'
      let s := Real.log v / Real.log (x X)
      let d := Real.log (v + 1) / Real.log (x X) - s
      have hd : |d| ≤ 16 / x X := by
        dsimp [d, s]
        rw [← sub_div, abs_div, abs_of_pos hlog₀]
        calc _ ≤ (1 / v) / Real.log (x X) := div_le_div_of_nonneg_right (log_succ_le_inv hvpos) hlog₀.le
          _ ≤ 1 / v := (div_le_iff₀ hlog₀).mpr (le_mul_of_one_le_right (by positivity) hlog)
          _ ≤ 1 / (x X / 16) := one_div_le_one_div_of_le (by positivity) hv'
          _ = _ := by ring
      have he := sliceDensity_translation_error (by norm_num : (0 : ℝ) < 1 / 8)
        (by rwa [hlen]) hl s d
      rw [show s + d = Real.log (v + 1) / Real.log (x X) by dsimp [d]; ring, hlen] at he
      norm_num at he
      rw [Real.norm_eq_abs]
      refine he.trans ?_
      have hp : (128 : ℝ) ^ (k - 1) ≤ 128 ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (128 : ℝ) ^ 7 * 136 * (16 / x X) := by gcongr
        _ = _ := by unfold fineIncrementBound; ring)
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using hh

private theorem movingCutoff_range {g : Layout} {X : ℕ} (hX : 1 < X)
    (hlog : 1 ≤ Real.log (x X)) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) :
    (1 / 8 : ℝ) ≤ movingCutoff g X ∧ movingCutoff g X ≤ 2 := by
  obtain ⟨h₀, h₁⟩ := movingCutoff_close hX (by linarith : 0 < g.cutoff)
  have hℓ : 0 < Real.log (x X) := by linarith
  have h := (div_le_iff₀ hℓ).mpr
    (le_mul_of_one_le_right (by linarith : 0 ≤ g.cutoff + 1) hlog)
  exact ⟨ht.le.trans h₀, by linarith⟩

/-- Uniform approximation by the limiting slice mass holds on the exact
common ramp, including cells with zero limiting slice. -/
theorem fineProfile_uniform {J k : ℕ} (hJ : 0 < J) (hk : 2 ≤ k) (hk' : k ≤ 7)
    (s : Slot) {g : Layout} (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (j : FineCell J k) :
    UniformProfile (fineProfile s g j) (commonCutoff s) (fineMass g j) := by
  intro ε hε
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (max 1 (fineDensityError / ε))
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hLog
  refine ⟨max 16 X₀, by omega, fun X hX n _ => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left ..).trans hX
  have hℓ : max 1 (fineDensityError / ε) ≤ Real.log (x X) := h₀ X ((le_max_right ..).trans hX)
  have hℓ₁ : 1 ≤ Real.log (x X) := (le_max_left ..).trans hℓ
  have hℓ₀ : 0 < Real.log (x X) := by linarith
  by_cases hn : commonCutoff s X n = 0
  · simp [fineProfile, hn, hε.le]
  obtain ⟨hlo, hhi⟩ := cutoff_window_support s (by omega : 0 < X) hn
  have hUnit := fineUnitMass_close hJ hk hk' hX16 hℓ₁ ht ht' hlo (hhi.trans (by unfold Y; omega)) j
  have hErr : fineDensityError / Real.log (x X) ≤ ε :=
    (div_le_iff₀ hℓ₀).mpr (by
      have hh := (div_le_iff₀ hε).mp ((le_max_right ..).trans hℓ)
      linarith)
  rw [fineProfile, mul_comm (fineMass g j), ← mul_sub, abs_mul, abs_of_nonneg (cutoff_nonneg s X n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one s X n)).trans (hUnit.trans hErr)

theorem fineProfile_regular {J k : ℕ} (hJ : 0 < J) (hk : 2 ≤ k) (hk' : k ≤ 7)
    (s : Slot) {g : Layout} (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (j : FineCell J k) :
    ProfileRegular (fineProfile s g j) := by
  let A : ℝ := 128 ^ (7 : ℕ)
  let C := 1000 * A + fineIncrementBound
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C, fineIncrementBound]; positivity
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hLog
  refine ⟨1 + A + 2 * C, by positivity, max 16 X₀, by omega, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left ..).trans hX
  have hℓ : 1 ≤ Real.log (x X) := h₀ X ((le_max_right ..).trans hX)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hcut₀, hcut₁⟩ := movingCutoff_range (by omega) hℓ ht ht'
  let w := commonCutoff s X
  let V (n : ℕ) := fineUnitMass g X n j
  have hn₂ (n : ℕ) (hn : w n ≠ 0) : 2 ≤ n := by
    have := (cutoff_window_support s (by omega : 0 < X) hn).1
    omega
  have hV (n : ℕ) (hn : w n ≠ 0) : |V n| ≤ A :=
    fineUnitMass_abs_le hJ hk hk' (by omega) (hn₂ n hn) hcut₀ hcut₁ j
  have hInc (n : ℕ) (hn : w n ≠ 0) : |V (n + 1) - V n| ≤ fineIncrementBound / x X :=
    fineUnitMass_succ_le hJ hk hk' hX16 hℓ (cutoff_window_support s (by omega) hn).1 hcut₀ hcut₁ j
  constructor
  · intro n _
    change 0 ≤ w n * V n ∧ w n * V n ≤ _
    by_cases hn : w n = 0
    · rw [hn, zero_mul]
      exact ⟨le_rfl, by positivity⟩
    have hV₀ : 0 ≤ V n := by
      dsimp [V]
      rw [fineUnitMass_eq hJ (by omega) (hn₂ n hn) hk hcut₀ hcut₁]
      apply intervalIntegral.integral_nonneg (by linarith)
      intro u _
      exact sliceDensity_nonneg (fun e he =>
        ⟨by linarith [(fineExponents_bounded hJ hcut₀ hcut₁ j e he).1],
          (fineExponents_bounded hJ hcut₀ hcut₁ j e he).2.1⟩) _
    exact ⟨mul_nonneg (cutoff_nonneg s X n) hV₀,
      (mul_le_of_le_one_left hV₀ (cutoff_le_one s X n)).trans
        ((le_abs_self _).trans ((hV n hn).trans (by linarith)))⟩
  have hpt (n : ℕ) :
      |w (n + 1) * V (n + 1) - w n * V n| ≤ A * |w (n + 1) - w n| + fineIncrementBound / x X := by
    have hI₀ : 0 ≤ fineIncrementBound / x X := by dsimp [fineIncrementBound]; positivity
    by_cases hn : w n = 0
    · by_cases hn' : w (n + 1) = 0
      · simp [hn, hn', hI₀]
      · rw [hn, zero_mul, sub_zero, sub_zero, abs_mul, mul_comm (|w (n + 1)|)]
        exact (mul_le_mul_of_nonneg_right (hV _ hn') (abs_nonneg _)).trans
          (le_add_of_nonneg_right hI₀)
    · rw [show w (n + 1) * V (n + 1) - w n * V n =
        V n * (w (n + 1) - w n) + w (n + 1) * (V (n + 1) - V n) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hV n hn) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (cutoff_nonneg s X (n + 1))]
        exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one s X (n + 1))).trans (hInc n hn)
  calc
    _ ≤ ∑ _n ∈ Icc 1 (Y X), C / x X := by
      refine sum_le_sum fun n _ => (hpt n).trans ?_
      have h := mul_le_mul_of_nonneg_left (cutoff_succ_bound s (X := X) (by omega) n) hA
      exact (add_le_add h le_rfl).trans_eq (by dsimp [C]; ring)
    _ = 2 * C := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Y, x, Nat.cast_mul, Nat.cast_ofNat]
      have hX₀ : (X : ℝ) ≠ 0 := hx.ne'
      field_simp
    _ ≤ _ := by linarith

end

end Goldbach.DS6
