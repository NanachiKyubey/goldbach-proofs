import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped BigOperators

private def arcNumerators (q : ℕ) : Finset ℕ :=
  (range (q + 1)).filter (fun a => a.Coprime q)

private noncomputable def arcCenter (q a : ℕ) : ℝ := (a : ℝ) / q

private noncomputable def arcRadius (n B q : ℕ) : ℝ := (B : ℝ) / ((q : ℝ) * n)

private noncomputable def fullArc (n B q a : ℕ) : Set ℝ :=
  Set.Icc (arcCenter q a - arcRadius n B q) (arcCenter q a + arcRadius n B q)

private noncomputable def clippedArc (n B q a : ℕ) : Set ℝ := Set.Icc 0 1 ∩ fullArc n B q a

private theorem mem_fullArc {n B q a : ℕ} {t : ℝ} :
    t ∈ fullArc n B q a ↔ |t - arcCenter q a| ≤ arcRadius n B q := by
  change (_ ≤ t ∧ t ≤ _) ↔ _
  rw [abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

-- Distinct reduced rational centers have separation at least the reciprocal of their denominator product.
private theorem arcs_unique {n B Q q d a b : ℕ} {t : ℝ} (hn : 0 < n)
    (hsize : 2 * B * Q < n) (hq : q ∈ Icc 1 Q) (hd : d ∈ Icc 1 Q)
    (ha : a ∈ arcNumerators q) (hb : b ∈ arcNumerators d)
    (hta : t ∈ fullArc n B q a) (htb : t ∈ fullArc n B d b) : q = d ∧ a = b := by
  obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdr : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnum : B * d + B * q < n := calc
    _ ≤ B * Q + B * Q :=
      Nat.add_le_add (Nat.mul_le_mul_left B hdQ) (Nat.mul_le_mul_left B hqQ)
    _ = 2 * B * Q := by ring
    _ < n := hsize
  have hradii : arcRadius n B q + arcRadius n B d < 1 / ((q : ℝ) * d) := calc
    _ = ((B : ℝ) * d + B * q) / ((q : ℝ) * d * n) := by
      unfold arcRadius
      field_simp
    _ < (n : ℝ) / ((q : ℝ) * d * n) :=
      (div_lt_div_iff_of_pos_right (by positivity)).2 (by exact_mod_cast hnum)
    _ = _ := by field_simp
  have hcross : a * d = b * q := by
    by_contra hne
    have hsep : 1 / ((q : ℝ) * d) ≤ |arcCenter q a - arcCenter d b| := by
      rw [show arcCenter q a - arcCenter d b = ((a : ℝ) * d - b * q) / (q * d) by
        unfold arcCenter
        field_simp]
      rw [abs_div, abs_of_pos (mul_pos hqr hdr)]
      apply (div_le_div_iff_of_pos_right (mul_pos hqr hdr)).2
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hgap : (a : ℝ) * d + 1 ≤ b * q := by exact_mod_cast Nat.succ_le_of_lt hab
        linarith [neg_le_abs ((a : ℝ) * d - b * q)]
      · have hgap : (b : ℝ) * q + 1 ≤ a * d := by exact_mod_cast Nat.succ_le_of_lt hba
        linarith [le_abs_self ((a : ℝ) * d - b * q)]
    have htriangle := abs_sub_le (arcCenter q a) t (arcCenter d b)
    rw [abs_sub_comm (arcCenter q a) t] at htriangle
    linarith [mem_fullArc.mp hta, mem_fullArc.mp htb]
  have hcq := (mem_filter.mp ha).2
  have hcd := (mem_filter.mp hb).2
  have hqd : q ∣ d := hcq.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q b)
  have hdq : d ∣ q := hcd.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left d a)
  obtain rfl := Nat.dvd_antisymm hqd hdq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq₁ hcross⟩

private theorem radius_le_reciprocal {n B Q q : ℕ} (hn : 0 < n)
    (hsize : 2 * B * Q < n) (hq : q ∈ Icc 1 Q) : arcRadius n B q ≤ 1 / (q : ℝ) := by
  obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBn : B ≤ n := calc
    _ = B * 1 := by simp
    _ ≤ B * Q := Nat.mul_le_mul_left B (hq₁.trans hqQ)
    _ ≤ 2 * B * Q := by rw [Nat.mul_assoc]; omega
    _ ≤ n := hsize.le
  unfold arcRadius
  rw [mul_comm (q : ℝ) (n : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one hnr).2 (by exact_mod_cast hBn)) hqr.le

private theorem interior_numerator {q a : ℕ} (hq : 1 < q) (ha : a ∈ arcNumerators q) :
    0 < a ∧ a < q := by
  obtain ⟨ha, hc⟩ := mem_filter.mp ha
  have hle : a ≤ q := Nat.le_of_lt_succ (mem_range.mp ha)
  have han : a ≠ 0 := by
    intro he
    subst a
    simp [Nat.Coprime] at hc
    omega
  have haq : a ≠ q := by
    intro he
    subst a
    simp [Nat.Coprime] at hc
    omega
  omega

private theorem numerators_eq_reduced {q : ℕ} (hq : 1 < q) :
    arcNumerators q = (range q).filter (fun a => a.Coprime q) := by
  ext a
  constructor
  · intro ha
    exact mem_filter.mpr ⟨mem_range.mpr (interior_numerator hq ha).2, (mem_filter.mp ha).2⟩
  · intro ha
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ha).trans (Nat.lt_succ_self q)), hc⟩

private theorem unclipped_interior {n B Q q a : ℕ} (hn : 0 < n)
    (hsize : 2 * B * Q < n) (hq : q ∈ Icc 1 Q) (hq' : 1 < q)
    (ha : a ∈ arcNumerators q) : clippedArc n B q a = fullArc n B q a := by
  obtain ⟨ha₁, haq⟩ := interior_numerator hq' ha
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr := radius_le_reciprocal hn hsize hq
  have hl : 1 / (q : ℝ) ≤ arcCenter q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₁) hqr.le
  have hu : arcCenter q a + 1 / (q : ℝ) ≤ 1 := by
    unfold arcCenter
    rw [← add_div, div_le_one hqr]
    exact_mod_cast Nat.succ_le_of_lt haq
  apply Set.inter_eq_right.mpr
  intro t ht
  change _ ≤ t ∧ t ≤ _ at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem endpoint_arcs {n B Q : ℕ} (hn : 0 < n) (hsize : 2 * B * Q < n)
    (hq : 1 ∈ Icc 1 Q) :
    clippedArc n B 1 0 = Set.Icc 0 (arcRadius n B 1) ∧
    clippedArc n B 1 1 = Set.Icc (1 - arcRadius n B 1) 1 := by
  have hle : arcRadius n B 1 ≤ 1 := by simpa using radius_le_reciprocal hn hsize hq
  have hnonneg : 0 ≤ arcRadius n B 1 := by unfold arcRadius; positivity
  constructor
  · ext t
    simp only [clippedArc, fullArc, arcCenter, Nat.cast_zero, zero_div, zero_sub, zero_add,
      Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hl, _⟩, ⟨_, hu⟩⟩
      exact ⟨hl, hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨⟨hl, hu.trans hle⟩, ⟨by linarith, hu⟩⟩
  · ext t
    simp only [clippedArc, fullArc, arcCenter, Nat.cast_one, div_one,
      Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, hu⟩, ⟨hl, _⟩⟩
      exact ⟨hl, hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨⟨by linarith, hu⟩, ⟨hl, by linarith⟩⟩

private theorem integral_arc_union {n B Q : ℕ} (hn : 0 < n) (hsize : 2 * B * Q < n)
    {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in Set.Icc (0 : ℝ) 1 ∩
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
        |t - arcCenter q a| ≤ arcRadius n B q}, f t) =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ arcNumerators q, ∫ t in clippedArc n B q a, f t := by
  let arcs := (Icc 1 Q).sigma arcNumerators
  let piece (i : Σ _ : ℕ, ℕ) := clippedArc n B i.1 i.2
  have hset : Set.Icc (0 : ℝ) 1 ∩
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
        |t - arcCenter q a| ≤ arcRadius n B q} = ⋃ i ∈ arcs, piece i := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, q, a, hq₁, hqQ, haq, hc, hr⟩
      refine ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq₁, hqQ⟩, ?_⟩, ⟨hu, mem_fullArc.mpr hr⟩⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haq), hc⟩
    · rintro ⟨⟨q, a⟩, hi, hu, ht⟩
      obtain ⟨hq, ha⟩ := mem_sigma.mp hi
      obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
      obtain ⟨ha, hc⟩ := mem_filter.mp ha
      exact ⟨hu, q, a, hq₁, hqQ, Nat.le_of_lt_succ (mem_range.mp ha), hc, mem_fullArc.mp ht⟩
  have hm (i : Σ _ : ℕ, ℕ) (_ : i ∈ arcs) : MeasurableSet (piece i) :=
    measurableSet_Icc.inter measurableSet_Icc
  have hd : Set.Pairwise (↑arcs : Set (Σ _ : ℕ, ℕ)) (fun i j => Disjoint (piece i) (piece j)) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro t hti htj
    obtain ⟨hqi, hai⟩ := mem_sigma.mp (show i ∈ arcs from hi)
    obtain ⟨hqj, haj⟩ := mem_sigma.mp (show j ∈ arcs from hj)
    obtain ⟨heq₁, heq₂⟩ := arcs_unique hn hsize hqi hqj hai haj hti.2 htj.2
    exact hij (by cases i; cases j; simp_all)
  have hi : IntegrableOn f (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [hset, integral_biUnion_finset arcs hm hd (fun _ _ => hi.mono_set Set.inter_subset_left)]
  exact sum_sigma _ _ _

private noncomputable def mode (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

private theorem symmetric_frequency (w r : ℝ) :
    (∫ t in -r..r, Complex.exp (((w * t : ℝ) : ℂ) * Complex.I)) =
      ((2 * r * Real.sinc (w * r) : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · simp [hw, two_mul]
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hw,
    mul_neg, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  norm_cast
  field_simp

private theorem mode_symmetric (m : ℤ) (r : ℝ) :
    (∫ t in -r..r, mode m t) =
      ((2 * r * Real.sinc (2 * Real.pi * (m : ℝ) * r) : ℝ) : ℂ) := by
  have hmode : mode m = fun t : ℝ =>
      Complex.exp ((((2 * Real.pi * (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    unfold mode
    push_cast
    congr 1
    ring
  rw [hmode]
  exact symmetric_frequency _ _

private theorem mode_add (m : ℤ) (t c : ℝ) : mode m (t + c) = mode m c * mode m t := by
  rw [mode, Complex.ofReal_add, mul_add, Complex.exp_add]
  exact mul_comm _ _

private theorem mode_interval (m : ℤ) (c r : ℝ) (hr : 0 ≤ r) :
    (∫ t in Set.Icc (c - r) (c + r), mode m t) = mode m c *
      ((2 * r * Real.sinc (2 * Real.pi * (m : ℝ) * r) : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show c - r ≤ c + r by linarith)]
  calc
    _ = ∫ t in -r..r, mode m (t + c) := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    _ = _ := by
      simp_rw [mode_add]
      rw [intervalIntegral.integral_const_mul, mode_symmetric]

private theorem mode_periodic (m : ℤ) : Function.Periodic (mode m) 1 := by
  intro t
  rw [mode_add]
  simp [mode, Complex.exp_int_mul_two_pi_mul_I]

private theorem mode_endpoints (m : ℤ) (r : ℝ) (hr : 0 ≤ r) :
    (∫ t in Set.Icc 0 r, mode m t) + (∫ t in Set.Icc (1 - r) 1, mode m t) =
      (∫ t in Set.Icc (-r) r, mode m t) := by
  have hinterval (a b : ℝ) (hab : a ≤ b) :
      (∫ t in Set.Icc a b, mode m t) = ∫ t in a..b, mode m t := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  rw [hinterval 0 r hr, hinterval (1 - r) 1 (by linarith), hinterval (-r) r (by linarith)]
  have hshift : (∫ t in 1 - r..1, mode m t) = ∫ t in -r..0, mode m t := by
    calc
      _ = ∫ t in -r..0, mode m (t + 1) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
        congr 1
        ring
      _ = _ := by
        simp_rw [show ∀ t : ℝ, mode m (t + 1) = mode m t from mode_periodic m]
  rw [hshift, add_comm]
  have hc : Continuous (mode m) := by unfold mode; fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

private noncomputable def modeMass (m : ℤ) (r : ℝ) : ℂ :=
  ((2 * r * Real.sinc (2 * Real.pi * (m : ℝ) * r) : ℝ) : ℂ)

private theorem arcIntegral_by_denominator {n B Q q : ℕ} (hn : 0 < n)
    (hsize : 2 * B * Q < n) (hq : q ∈ Icc 1 Q) (m : ℤ) :
    (∑ a ∈ arcNumerators q, ∫ t in clippedArc n B q a, mode m t) =
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), mode m (arcCenter q a)) *
        modeMass m (arcRadius n B q) := by
  have hr : 0 ≤ arcRadius n B q := by unfold arcRadius; positivity
  rcases eq_or_lt_of_le (mem_Icc.mp hq).1 with hq₁ | hq₁
  · subst q
    obtain ⟨hleft, hright⟩ := endpoint_arcs hn hsize hq
    rw [show arcNumerators 1 = {0, 1} by decide, sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      sum_singleton, hleft, hright, mode_endpoints m _ hr]
    rw [show ((range 1).filter (fun a => a.Coprime 1)) = {0} by decide, sum_singleton]
    rw [show arcCenter 1 0 = 0 by simp [arcCenter]]
    simpa only [zero_sub, zero_add, modeMass] using mode_interval m 0 (arcRadius n B 1) hr
  · rw [← numerators_eq_reduced hq₁, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [unclipped_interior hn hsize hq hq₁ ha]
    exact mode_interval m _ _ hr

private theorem arc_mode_fixed_n {n B Q : ℕ} (hn : 0 < n) (hsize : 2 * B * Q < n) (m : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1 ∩
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
        |t - arcCenter q a| ≤ arcRadius n B q}, mode m t) =
      ∑ q ∈ Icc 1 Q,
        (∑ a ∈ (range q).filter (fun a => a.Coprime q), mode m (arcCenter q a)) *
          modeMass m (arcRadius n B q) := by
  have hcontinuous : Continuous (mode m) := by unfold mode; fun_prop
  rw [integral_arc_union hn hsize hcontinuous]
  exact sum_congr rfl (fun q hq => arcIntegral_by_denominator hn hsize hq m)

open Filter in
private theorem eventual_geometry :
    ∃ N : ℕ, ∀ n ≥ N,
      let Q : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let B := 256 * Q * Nat.log 2 (n + 2) ^ 2
      0 < n ∧ 0 < Q ∧ 2 * B * Q < n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hasym := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (1 / 3 : ℝ)) (by norm_num)).def
      (c := Real.log 2 ^ 2 / 4096) (by positivity)
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hasym
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 2, ?_⟩
  intro n hn
  dsimp only
  let r := (n : ℝ) ^ (1 / 3 : ℝ)
  let Q : ℕ := ⌊r⌋₊
  let L : ℝ := Nat.log 2 (n + 2)
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
  have hnpos : (0 : ℝ) < n := by linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hnpos _
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hQ : (Q : ℝ) ≤ r := Nat.floor_le hr.le
  have hQpos : 0 < Q := Nat.floor_pos.mpr
    (Real.one_le_rpow (by linarith) (by norm_num))
  refine ⟨by omega, hQpos, ?_⟩
  have hL : L * Real.log 2 ≤ 2 * Real.log n := by
    calc
      L * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
        apply (le_div_iff₀ hlog2).mp
        simpa [L, Real.logb] using Real.natLog_le_logb (n + 2) 2
      _ ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((n : ℝ) - 2)])
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hsmall := hN n ((le_max_left N 2).trans hn)
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hr.le] at hsmall
  have hL' : 512 * L ^ 2 ≤ r / 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Real.log 2) ^ 2 by positivity)
    calc
      512 * L ^ 2 * Real.log 2 ^ 2 = 512 * (L * Real.log 2) ^ 2 := by ring
      _ ≤ 512 * (2 * Real.log n) ^ 2 := by gcongr
      _ = 2048 * Real.log n ^ 2 := by ring
      _ ≤ 2048 * (Real.log 2 ^ 2 / 4096 * r) := by gcongr
      _ = (r / 2) * Real.log 2 ^ 2 := by ring
  have hcube : r ^ 3 = (n : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hnpos.le]
    norm_num
  have hmain : 512 * L ^ 2 * (Q : ℝ) ^ 2 < (n : ℝ) := calc
    512 * L ^ 2 * (Q : ℝ) ^ 2 ≤ (r / 2) * r ^ 2 := by gcongr
    _ < r ^ 3 := by nlinarith [pow_pos hr 3]
    _ = n := hcube
  have hexact : (2 : ℝ) * (256 * (Q : ℝ) * L ^ 2) * (Q : ℝ) < (n : ℝ) := by
    convert hmain using 1
    ring
  dsimp only [L] at hexact
  exact_mod_cast hexact

theorem Conjectures.Cuts.Taskd2df8c7debd5f7de918d7a88 : (have x1 : ℕ → ℤ → ℂ := fun (x1 : ℕ) (x2 : ℤ) =>   have x3 : ℕ := ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑((256 : ℕ) * x3 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x4 : ℝ) * (↑x1 : ℝ));   ∑ x5 ∈ Finset.Icc (1 : ℕ) x3, (∑ x6 ∈ Finset.range x5 with x6.Coprime x5, Complex.exp ((↑x2 : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑((↑x6 : ℝ) / (↑x5 : ℝ)) : ℂ))) * (↑((2 : ℝ) * x4 x5 * Real.sinc ((2 : ℝ) * Real.pi * (↑x2 : ℝ) * x4 x5)) : ℂ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) =>   have x3 : ℕ := ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x4 : ℕ := (256 : ℕ) * x3 * Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);   {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x2 : ℝ))}; ∃ (x3 : ℕ), ∀ x4 ≥ x3, ∀ (x6 : ℤ), ∫ (x7 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x2 x4, Complex.exp ((↑x6 : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x7 : ℂ)) = x1 x4 x6) := by
  intro model arcs
  obtain ⟨N, hN⟩ := eventual_geometry
  refine ⟨N, ?_⟩
  intro n hn m
  obtain ⟨hnpos, _, hsize⟩ := hN n hn
  exact arc_mode_fixed_n hnpos hsize m
