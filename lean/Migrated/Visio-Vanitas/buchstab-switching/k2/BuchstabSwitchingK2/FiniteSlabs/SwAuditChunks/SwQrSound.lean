import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundSpacing
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `taperedRootsFast`, `evalPairFast`, `stripRootsSci18` & `qrTreeOfChunk_valid`

Completes the full soundness bridge from the pure-Init kernel checks in `SwQrAll` /
`SwQrSoundBounds` to real `PrimeL2Bounds` and `SciHi.MemUpper` witnesses across all
`6,126` entries of `chunkQrTabOf 1..18`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-! ## Section 1: Tapered Integral Comparison & `taperedRootsFast` Soundness -/

/-- Continuous real extension of `taperedWeight` on `(0, ∞)`. -/
def taperedWeightReal (cap width u : ℝ) : ℝ :=
  if Real.log u ≤ cap then 1 else max 0 ((cap + width - Real.log u) / width)

/-- Antitone integrand `w(u) / √u` for tapered `2g`-spacing comparison. -/
def taperedIntegrand (cap width u : ℝ) : ℝ :=
  taperedWeightReal cap width u / Real.sqrt u

private lemma taperedWeightReal_eq_clamp {cap width u : ℝ} (hw : 0 < width) :
    taperedWeightReal cap width u = max 0 (min 1 ((cap + width - Real.log u) / width)) := by
  unfold taperedWeightReal
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ (cap + width - Real.log u) / width := by
      rw [one_le_div hw]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · have h1 : (cap + width - Real.log u) / width ≤ 1 := by
      rw [div_le_one hw]; linarith
    rw [min_eq_right h1]

private lemma taperedWeightReal_nonneg (cap width u : ℝ) : 0 ≤ taperedWeightReal cap width u := by
  unfold taperedWeightReal
  split_ifs
  · exact zero_le_one
  · exact le_max_left 0 _

private lemma taperedIntegrand_nonneg (cap width u : ℝ) : 0 ≤ taperedIntegrand cap width u :=
  div_nonneg (taperedWeightReal_nonneg cap width u) (Real.sqrt_nonneg u)

private lemma taperedIntegrand_continuousOn {cap width : ℝ} (hw : 0 < width) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (taperedIntegrand cap width) (Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ {x : ℝ | x ≠ 0} := fun x hx => (lt_of_lt_of_le ha hx.1).ne'
  have hlog : ContinuousOn Real.log (Set.Icc a b) := Real.continuousOn_log.mono hsub
  have hw_cont : ContinuousOn (taperedWeightReal cap width) (Set.Icc a b) := by
    refine ContinuousOn.congr ?_ (fun u _ => taperedWeightReal_eq_clamp hw)
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
      ((continuousOn_const.sub hlog).div_const width)
  have hsq_cont : ContinuousOn Real.sqrt (Set.Icc a b) := Real.continuous_sqrt.continuousOn
  exact hw_cont.div hsq_cont (fun u hu => (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hu.1)).ne')

private lemma taperedIntegrand_antitone {cap width : ℝ} (hw : 0 < width)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    taperedIntegrand cap width v ≤ taperedIntegrand cap width u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hw_le : taperedWeightReal cap width v ≤ taperedWeightReal cap width u := by
    rw [taperedWeightReal_eq_clamp hw, taperedWeightReal_eq_clamp hw]
    have hlog : Real.log u ≤ Real.log v := Real.log_le_log hu huv
    exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith) hw.le))
  unfold taperedIntegrand
  calc taperedWeightReal cap width v / Real.sqrt v
      ≤ taperedWeightReal cap width u / Real.sqrt v :=
        div_le_div_of_nonneg_right hw_le (Real.sqrt_nonneg v)
    _ ≤ taperedWeightReal cap width u / Real.sqrt u :=
        div_le_div_of_nonneg_left (taperedWeightReal_nonneg cap width u)
          (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt huv)

private lemma sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

private lemma tapered_integral_flat {cap width p : ℝ}
    (hp : 0 < p) (hp_le : p ≤ Real.exp cap) :
    ∫ u in p..(Real.exp cap), taperedIntegrand cap width u =
      2 * (Real.exp (cap / 2) - Real.sqrt p) := by
  have hcongr : Set.EqOn (taperedIntegrand cap width) (fun u => 1 / Real.sqrt u)
      (Set.uIcc p (Real.exp cap)) := by
    intro u hu
    rw [Set.uIcc_of_le hp_le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hp hu.1
    have hlog : Real.log u ≤ cap := (Real.log_le_iff_le_exp hu_pos).mpr hu.2
    simp [taperedIntegrand, taperedWeightReal, hlog]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc p (Real.exp cap),
      HasDerivAt (fun x => 2 * Real.sqrt x) (1 / Real.sqrt u) u := by
    intro u hu
    rw [Set.uIcc_of_le hp_le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hp hu.1
    have h1 := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2
    convert h1 using 1
    have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsq_ne]
  have hint : IntervalIntegrable (fun u => 1 / Real.sqrt u) volume p (Real.exp cap) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hp_le]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun u hu => (Real.sqrt_pos.mpr (lt_of_lt_of_le hp hu.1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sqrt_exp_eq]
  ring

private lemma tapered_integral_ramp {cap width a : ℝ} (hw : 0 < width)
    (hca : cap ≤ a) (hal : a ≤ cap + width) :
    ∫ u in (Real.exp a)..(Real.exp (cap + width)), taperedIntegrand cap width u =
      Real.exp (a / 2) * ((2 / width) * (2 * Real.exp ((cap + width - a) / 2) - (cap + width - a + 2))) := by
  have he_le : Real.exp a ≤ Real.exp (cap + width) := Real.exp_le_exp.mpr hal
  have hcongr : Set.EqOn (taperedIntegrand cap width)
      (fun u => ((cap + width - Real.log u) / width) / Real.sqrt u)
      (Set.uIcc (Real.exp a) (Real.exp (cap + width))) := by
    intro u hu
    rw [Set.uIcc_of_le he_le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos a) hu.1
    have hlog_ge : a ≤ Real.log u := (Real.le_log_iff_exp_le hu_pos).mpr hu.1
    have hlog_le : Real.log u ≤ cap + width := (Real.log_le_iff_le_exp hu_pos).mpr hu.2
    unfold taperedIntegrand taperedWeightReal
    by_cases hlc : Real.log u ≤ cap
    · simp only [hlc, ↓reduceIte]
      have hlog_eq : Real.log u = cap := le_antisymm hlc (hca.trans hlog_ge)
      rw [hlog_eq, show cap + width - cap = width by ring, div_self hw.ne']
    · have hnn : 0 ≤ (cap + width - Real.log u) / width := div_nonneg (by linarith) hw.le
      simp only [hlc, ↓reduceIte, max_eq_right hnn]
  rw [intervalIntegral.integral_congr hcongr]
  let G : ℝ → ℝ := fun u => (2 / width) * Real.sqrt u * (cap + width - Real.log u + 2)
  have hderiv : ∀ u ∈ Set.uIcc (Real.exp a) (Real.exp (cap + width)),
      HasDerivAt G (((cap + width - Real.log u) / width) / Real.sqrt u) u := by
    intro u hu
    rw [Set.uIcc_of_le he_le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos a) hu.1
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have h1 : HasDerivAt (fun x => (2 / width) * Real.sqrt x)
        ((2 / width) * (1 / (2 * Real.sqrt u))) u :=
      (Real.hasDerivAt_sqrt hu_pos.ne').const_mul (2 / width)
    have h2 : HasDerivAt (fun x => cap + width - Real.log x + 2) (0 - u⁻¹ + 0) u :=
      ((hasDerivAt_const u (cap + width)).sub (Real.hasDerivAt_log hu_pos.ne')).add
        (hasDerivAt_const u 2)
    have hmul := h1.mul h2
    convert hmul using 1
    have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    field_simp [hw.ne', hu_pos.ne', hsq_pos.ne']
    nlinarith only [hsq2]
  have hint : IntervalIntegrable (fun u => ((cap + width - Real.log u) / width) / Real.sqrt u)
      volume (Real.exp a) (Real.exp (cap + width)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le he_le]
    have hsub : Set.Icc (Real.exp a) (Real.exp (cap + width)) ⊆ {x : ℝ | x ≠ 0} :=
      fun u hu => (lt_of_lt_of_le (Real.exp_pos a) hu.1).ne'
    exact ((continuousOn_const.sub (Real.continuousOn_log.mono hsub)).div_const width).div
      Real.continuous_sqrt.continuousOn
      (fun u hu => (Real.sqrt_pos.mpr (lt_of_lt_of_le (Real.exp_pos a) hu.1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  rw [sqrt_exp_eq, sqrt_exp_eq, Real.log_exp, Real.log_exp]
  have hexp_split : Real.exp ((cap + width) / 2) = Real.exp (a / 2) * Real.exp ((cap + width - a) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  ring

private lemma tapered_integral_from_flat {cap width p : ℝ} (hw : 0 < width)
    (hp : 0 < p) (hp_le : p ≤ Real.exp cap) :
    ∫ u in p..(Real.exp (cap + width)), taperedIntegrand cap width u =
      2 * (Real.exp (cap / 2) * ((2 / width) * (Real.exp (width / 2) - 1)) - Real.sqrt p) := by
  have he_le : Real.exp cap ≤ Real.exp (cap + width) := Real.exp_le_exp.mpr (by linarith)
  have hint1 : IntervalIntegrable (taperedIntegrand cap width) volume p (Real.exp cap) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hp_le]; exact taperedIntegrand_continuousOn hw hp
  have hint2 : IntervalIntegrable (taperedIntegrand cap width) volume (Real.exp cap) (Real.exp (cap + width)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le he_le]; exact taperedIntegrand_continuousOn hw (Real.exp_pos cap)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    tapered_integral_flat hp hp_le, tapered_integral_ramp hw le_rfl (by linarith)]
  have hsub : cap + width - cap = width := by ring
  rw [hsub]; field_simp [hw.ne']; ring

private lemma tapered_offdiag_le_integral {first cap width : ℝ} (hw : 0 < width)
    {g : ℕ} (hg : 0 < g) (hodd : Odd g) :
    let P := qrOddPrimes first (cap + width)
    let w := taperedWeight cap width
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
        w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
      (1 / (g : ℝ)) * ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) *
        ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u := by
  intro P w
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have h2gR : (0 : ℝ) < 2 * (g : ℝ) := by positivity
  -- Step 1: Symmetry split `q ≠ p` into `p < q` and `q < p`
  have hsym :
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) =
      2 * ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
          w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
    have hsplit_inner : ∀ p ∈ P,
        ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) =
        (∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ))) +
        (∑ q ∈ P.filter (fun q => q < p ∧ g ∣ (p - q)), w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ))) := by
      intro p _
      have hunion : P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) =
          P.filter (fun q => p < q ∧ g ∣ (q - p)) ∪ P.filter (fun q => q < p ∧ g ∣ (p - q)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hq, hne, hd⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q := by lia
            exact ⟨hq, hlt, habs ▸ hd⟩
          · left; have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p := by lia
            exact ⟨hq, hgt, habs ▸ hd⟩
        · rintro (⟨hq, hgt, hd⟩ | ⟨hq, hlt, hd⟩)
          · have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p := by lia
            exact ⟨hq, hgt.ne', habs.symm ▸ hd⟩
          · have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q := by lia
            exact ⟨hq, hlt.ne, habs.symm ▸ hd⟩
      have hdisj : Disjoint (P.filter (fun q => p < q ∧ g ∣ (q - p)))
          (P.filter (fun q => q < p ∧ g ∣ (p - q))) := by
        rw [Finset.disjoint_left]
        intro q h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [hunion, Finset.sum_union hdisj]
    have hswap :
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q < p ∧ g ∣ (p - q)),
            w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) =
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
            w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, hswap]; ring
  -- Step 2: Inner telescoping integral bound for each `p ∈ P`
  have hinner : ∀ p ∈ P,
      ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
          w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        (1 / (2 * (g : ℝ))) * (w p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
    have hp_odd : Odd p := qrOddPrimes_odd hp
    have hp_le : (p : ℝ) ≤ Real.exp (cap + width) := (mem_qrOddPrimes.mp hp).2.2.2
    set Qp := P.filter (fun q => p < q ∧ g ∣ (q - p))
    have hfac : ∑ q ∈ Qp, w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) =
        (w p / Real.sqrt (p : ℝ)) * ∑ q ∈ Qp, taperedIntegrand cap width (q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Real.sqrt_mul hp_pos.le]
      unfold taperedIntegrand taperedWeightReal w taperedWeight
      ring
    rw [hfac, show (1 / (2 * (g : ℝ))) * (w p / Real.sqrt (p : ℝ)) * ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u = (w p / Real.sqrt (p : ℝ)) * ((1 / (2 * (g : ℝ))) * ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (taperedWeight_nonneg cap width p) (Real.sqrt_nonneg _))
    set M : ℕ := Nat.floor ((Real.exp (cap + width) - (p : ℝ)) / (2 * (g : ℝ)))
    let x : ℕ → ℝ := fun k => (p : ℝ) + 2 * (g : ℝ) * (k : ℝ)
    have hQp_sub : Qp ⊆ (Finset.range M).image (fun k => p + 2 * g * (k + 1)) := by
      intro q hq
      obtain ⟨hqP, hlt, hd⟩ := Finset.mem_filter.mp hq
      have hq_odd : Odd q := qrOddPrimes_odd hqP
      have hq_le : (q : ℝ) ≤ Real.exp (cap + width) := (mem_qrOddPrimes.mp hqP).2.2.2
      have h2_dvd : 2 ∣ q - p := by
        rcases hp_odd with ⟨a, ha⟩; rcases hq_odd with ⟨b, hb⟩
        exact ⟨b - a, by lia⟩
      have h2g_dvd : 2 * g ∣ q - p := (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2_dvd hd
      set m := (q - p) / (2 * g)
      have hm_mul : 2 * g * m = q - p := Nat.mul_div_cancel' h2g_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h0; have : m = 0 := by lia
        rw [this, mul_zero] at hm_mul; lia
      have hm_le : m ≤ M := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ h2gR]
        have hmR : 2 * (g : ℝ) * (m : ℝ) = (q : ℝ) - (p : ℝ) := by
          have : (2 * g * m : ℕ) + p = q := by lia
          have hR : ((2 * g * m : ℕ) : ℝ) + (p : ℝ) = (q : ℝ) := by exact_mod_cast this
          push_cast at hR; linarith
        linarith
      refine Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by lia), ?_⟩
      have : m - 1 + 1 = m := by lia
      rw [this]; lia
    have hsum_le : ∑ q ∈ Qp, taperedIntegrand cap width (q : ℝ) ≤
        ∑ k ∈ Finset.range M, taperedIntegrand cap width (x (k + 1)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => taperedIntegrand cap width (q : ℝ)) hQp_sub
        (fun _ _ _ => taperedIntegrand_nonneg cap width _)
      have hinj : Set.InjOn (fun k : ℕ => p + 2 * g * (k + 1)) (Finset.range M) := by
        intro k1 _ k2 _ heq; dsimp only at heq; nlinarith only [heq, hg]
      rw [Finset.sum_image hinj] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      congr 1; dsimp [x]; push_cast; ring
    have hstep : ∀ k ∈ Finset.range M,
        (2 * (g : ℝ)) * taperedIntegrand cap width (x (k + 1)) ≤
          ∫ u in (x k)..(x (k + 1)), taperedIntegrand cap width u := by
      intro k _
      have hxk_pos : 0 < x k := by dsimp [x]; positivity
      have hx_le : x k ≤ x (k + 1) := by dsimp [x]; push_cast; linarith
      have hdiff : x (k + 1) - x k = 2 * (g : ℝ) := by dsimp [x]; push_cast; ring
      have hconst : (2 * (g : ℝ)) * taperedIntegrand cap width (x (k + 1)) =
          ∫ _u in (x k)..(x (k + 1)), taperedIntegrand cap width (x (k + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hx_le intervalIntegrable_const ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hx_le]; exact taperedIntegrand_continuousOn hw hxk_pos
      · intro u hu
        exact taperedIntegrand_antitone hw (lt_of_lt_of_le hxk_pos hu.1) hu.2
    have hsum_int :
        ∑ k ∈ Finset.range M, ∫ u in (x k)..(x (k + 1)), taperedIntegrand cap width u =
          ∫ u in (x 0)..(x M), taperedIntegrand cap width u := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun k _ => ?_
      have hxk_pos : 0 < x k := by dsimp [x]; positivity
      have hx_le : x k ≤ x (k + 1) := by dsimp [x]; push_cast; linarith
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx_le]; exact taperedIntegrand_continuousOn hw hxk_pos
    have hxM_le : x M ≤ Real.exp (cap + width) := by
      dsimp [x]
      have hfl := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (cap + width) - (p : ℝ)) h2gR.le)
      have hmul := (le_div_iff₀ h2gR).mp hfl
      linarith
    have hx0_eq : x 0 = (p : ℝ) := by dsimp [x]; simp
    have hx0_le_M : (p : ℝ) ≤ x M := by
      dsimp [x]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (g : ℝ)) (Nat.cast_nonneg M)]
    have htail_nn : 0 ≤ ∫ u in (x M)..(Real.exp (cap + width)), taperedIntegrand cap width u :=
      intervalIntegral.integral_nonneg hxM_le (fun _ _ => taperedIntegrand_nonneg cap width _)
    have hint_a : IntervalIntegrable (taperedIntegrand cap width) volume (p : ℝ) (x M) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx0_le_M]; exact taperedIntegrand_continuousOn hw hp_pos
    have hint_b : IntervalIntegrable (taperedIntegrand cap width) volume (x M) (Real.exp (cap + width)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxM_le]
      exact taperedIntegrand_continuousOn hw (lt_of_lt_of_le hp_pos hx0_le_M)
    have hmono_int : ∫ u in (p : ℝ)..(x M), taperedIntegrand cap width u ≤
        ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
      linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' h2gR]
    calc (2 * (g : ℝ)) * ∑ q ∈ Qp, taperedIntegrand cap width (q : ℝ)
        ≤ (2 * (g : ℝ)) * ∑ k ∈ Finset.range M, taperedIntegrand cap width (x (k + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le h2gR.le
      _ = ∑ k ∈ Finset.range M, (2 * (g : ℝ)) * taperedIntegrand cap width (x (k + 1)) :=
          Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.range M, ∫ u in (x k)..(x (k + 1)), taperedIntegrand cap width u :=
          Finset.sum_le_sum hstep
      _ = ∫ u in (p : ℝ)..(x M), taperedIntegrand cap width u := by rw [hsum_int, hx0_eq]
      _ ≤ ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u := hmono_int
  rw [hsym]
  calc 2 * ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
          w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ))
      ≤ 2 * ∑ p ∈ P, (1 / (2 * (g : ℝ))) * (w p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) zero_le_two
    _ = (1 / (g : ℝ)) * ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap + width)), taperedIntegrand cap width u := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring

private theorem taperedRootsFast_rampLoop_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {cap width : RatQ} (hcap_wf : cap.WF) (hw_wf : width.WF)
    (hcap32 : (32 / 10 : ℝ) ≤ cap.val) (hcap_le : cap.val ≤ 3000)
    (hw_pos : (0 : ℝ) < width.val) (hw_le : width.val ≤ 100) :
    let last := cap.add width
    let step := width.div (RatQ.ofNat 8)
    ∀ (f j : ℕ) (dAcc : ℤ) (spAcc : SwSci18) (dBase spBase : ℝ),
      f + j = 8 →
      0 ≤ dBase → dBase ≤ (dAcc : ℝ) / (SW18 : ℝ) →
      0 ≤ spBase → SwSci18.MemUpper spBase spAcc →
      let r := taperedRootsFast.rampLoop cap width last step f j dAcc spAcc
      let lo := cap.val + (j : ℝ) * (width.val / 8)
      let hi := cap.val + width.val
      dBase + ∑ p ∈ qrOddPrimes lo hi, (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ) ≤
        (r.1 : ℝ) / (SW18 : ℝ) ∧
      SwSci18.MemUpper
        (spBase + ∑ p ∈ qrOddPrimes lo hi,
          (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
            ∫ u in (p : ℝ)..(Real.exp hi), taperedIntegrand cap.val width.val u)
        r.2 := by
  intro last step
  have hlast_wf : last.WF := RatQ.add_wf _ _
  have hlast_val : last.val = cap.val + width.val := RatQ.add_val hcap_wf hw_wf
  have hstep_wf : step.WF := RatQ.div_wf _ _
  have hstep_val : step.val = width.val / 8 := by
    dsimp [step]
    rw [RatQ.div_val hw_wf (RatQ.ofNat_wf 8) (by decide), RatQ.ofNat_val]; norm_num
  have hw_num_pos : 0 < width.num := by
    unfold RatQ.val at hw_pos
    have := (div_pos_iff.mp hw_pos).resolve_right (fun hc => by
      have : (0 : ℝ) < (width.den : ℝ) := Nat.cast_pos.mpr hw_wf; linarith)
    exact_mod_cast this.1
  have h2w_wf : ((RatQ.ofNat 2).div width).WF := RatQ.div_wf _ _
  have h2w_val : ((RatQ.ofNat 2).div width).val = 2 / width.val := by
    rw [RatQ.div_val (RatQ.ofNat_wf 2) hw_wf hw_num_pos.ne', RatQ.ofNat_val]; norm_num
  intro f
  induction f with
  | zero =>
    intro j dAcc spAcc dBase spBase hfj _ hdBase _ hspBase
    have hj8 : j = 8 := by lia
    have hlo_eq : cap.val + (j : ℝ) * (width.val / 8) = cap.val + width.val := by
      rw [hj8]; push_cast; ring
    simp only [taperedRootsFast.rampLoop, hlo_eq, qrOddPrimes_empty_of_ge le_rfl,
      Finset.sum_empty, add_zero]
    exact ⟨hdBase, hspBase⟩
  | succ f ih =>
    intro j dAcc spAcc dBase spBase hfj hdBase0 hdBase hspBase0 hspBase
    unfold taperedRootsFast.rampLoop
    set left := cap.add (step.mul (RatQ.ofNat j))
    set right := left.add step
    set height := (last.sub left).div width
    set h18 := harmonicsHi18 left right
    set diff := last.sub left
    set eDiffHi := expPosHi18 diff.num.toNat (2 * diff.den)
    set subLo := (diff.add (RatQ.ofNat 2)).to18Lo
    set compScale18 :=
      if bleInt subLo (2 * eDiffHi) then
        mulHi18 (2 * eDiffHi - subLo) ((RatQ.ofNat 2).div width).to18Hi
      else 0
    set midSum := left.add right
    set eMid := expPosHiSci18 midSum.num.toNat (2 * midSum.den)
    set termFac := mulHi18 (mulHi18 h18 height.to18Hi) compScale18
    set spAdd := (SwSci18.of18 termFac).mul eMid
    set dAdd := mulHi18 h18 (height.mul height).to18Hi
    -- Basic rational values
    have hleft_wf : left.WF := RatQ.add_wf _ _
    have hright_wf : right.WF := RatQ.add_wf _ _
    have hleft_val : left.val = cap.val + (j : ℝ) * (width.val / 8) := by
      dsimp [left]
      rw [RatQ.add_val hcap_wf (RatQ.mul_wf _ _), RatQ.mul_val hstep_wf (RatQ.ofNat_wf j),
        RatQ.ofNat_val, hstep_val]; ring
    have hright_val : right.val = cap.val + ((j + 1 : ℕ) : ℝ) * (width.val / 8) := by
      dsimp [right]
      rw [RatQ.add_val hleft_wf hstep_wf, hleft_val, hstep_val]; push_cast; ring
    have hlr : left.val ≤ right.val := by rw [hleft_val, hright_val]; push_cast; linarith
    have hrl : right.val ≤ cap.val + width.val := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show j + 1 ≤ 8 by lia)
      rw [hright_val]; nlinarith only [hj1, hw_pos]
    have hcl : cap.val ≤ left.val := by
      rw [hleft_val]; linarith [mul_nonneg (Nat.cast_nonneg j) (div_nonneg hw_pos.le (by norm_num : (0 : ℝ) ≤ 8))]
    have hdiff_wf : diff.WF := RatQ.sub_wf _ _
    have hdiff_val : diff.val = cap.val + width.val - left.val := by
      dsimp [diff]; rw [RatQ.sub_val hlast_wf hleft_wf, hlast_val]
    have hdiff_nn : 0 ≤ diff.val := by rw [hdiff_val]; linarith
    have hdiff_le : diff.val ≤ width.val := by rw [hdiff_val]; linarith
    have hh_wf : height.WF := RatQ.div_wf _ _
    have hh_val : height.val = (cap.val + width.val - left.val) / width.val := by
      dsimp [height]; rw [RatQ.div_val hdiff_wf hw_wf hw_num_pos.ne', hdiff_val]
    have hh_nn : 0 ≤ height.val := by rw [hh_val]; exact div_nonneg (by linarith) hw_pos.le
    -- Harmonics bound on `(left, right]`
    have hleft_pos : left.isPos = true := RatQ.isPos_iff.mpr ⟨by
      have h : (0 : ℝ) < (left.num : ℝ) / (left.den : ℝ) := by
        have : (32 / 10 : ℝ) ≤ left.val := hcap32.trans hcl
        unfold RatQ.val at this; linarith
      have := (div_pos_iff.mp h).resolve_right (fun hc => by
        have : (0 : ℝ) < (left.den : ℝ) := Nat.cast_pos.mpr hleft_wf; linarith)
      exact_mod_cast this.1, hleft_wf⟩
    have hright_pos : right.isPos = true := RatQ.isPos_iff.mpr ⟨by
      have h : (0 : ℝ) < (right.num : ℝ) / (right.den : ℝ) := by
        have : (32 / 10 : ℝ) ≤ right.val := (hcap32.trans hcl).trans hlr
        unfold RatQ.val at this; linarith
      have := (div_pos_iff.mp h).resolve_right (fun hc => by
        have : (0 : ℝ) < (right.den : ℝ) := Nat.cast_pos.mpr hright_wf; linarith)
      exact_mod_cast this.1, hright_wf⟩
    set Mj := ∑ p ∈ qrOddPrimes left.val right.val, (1 : ℝ) / (p : ℝ)
    have hMj_nn : 0 ≤ Mj := Finset.sum_nonneg fun _ _ => by positivity
    have hMj_le : Mj ≤ (h18 : ℝ) / (SW18 : ℝ) := by
      refine (qrOddPrimes_sum_inv_le_Ioc _ _).trans
        (sum_inv_primes_Ioc_le_harmonicsHi18 hGRH hleft_pos hright_pos (hcap32.trans hcl) hlr ?_)
      have h2pow : (2000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
      nlinarith only [hcap32, hcl, hrl, hcap_le, hw_le, h2pow]
    -- Diagonal bin contribution
    set dBin := ∑ p ∈ qrOddPrimes left.val right.val,
      (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ)
    have hdBin_nn : 0 ≤ dBin := Finset.sum_nonneg fun _ _ => by positivity
    have hdBin_le : dBin ≤ (dAdd : ℝ) / (SW18 : ℝ) := by
      have h1 : dBin ≤ Mj * (height.mul height).val := by
        rw [RatQ.mul_val hh_wf hh_wf, Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hgt, hle⟩ := qrOddPrimes_log_mem hp
        have hwp := taperedWeight_le_of_ge hw_pos hcl hgt.le (hle.trans hrl)
        rw [← hh_val] at hwp
        have hsq : taperedWeight cap.val width.val p ^ 2 ≤ height.val * height.val := by
          rw [sq]; exact mul_le_mul hwp hwp (taperedWeight_nonneg _ _ _) hh_nn
        have : taperedWeight cap.val width.val p ^ 2 / (p : ℝ) ≤ (height.val * height.val) / (p : ℝ) :=
          div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)
        linarith [show (1 : ℝ) / (p : ℝ) * (height.val * height.val) = (height.val * height.val) / (p : ℝ) by ring]
      have hhh_nn : 0 ≤ (height.mul height).val := by rw [RatQ.mul_val hh_wf hh_wf]; exact mul_nonneg hh_nn hh_nn
      exact h1.trans (mulHi18_sound hMj_nn hhh_nn hMj_le (RatQ.le_to18Hi (RatQ.mul_wf _ _)))
    -- Off-diagonal bin contribution
    set spBin := ∑ p ∈ qrOddPrimes left.val right.val,
      (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
        ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u
    have hspBin_nn : 0 ≤ spBin := Finset.sum_nonneg fun p hp => by
      have hp_le : (p : ℝ) ≤ Real.exp (cap.val + width.val) :=
        (mem_qrOddPrimes.mp hp).2.2.2.trans (Real.exp_le_exp.mpr hrl)
      exact mul_nonneg (div_nonneg (taperedWeight_nonneg _ _ _) (Real.sqrt_nonneg _))
        (intervalIntegral.integral_nonneg hp_le fun _ _ => taperedIntegrand_nonneg _ _ _)
    -- `compScale18` bounds `(2 / width) * (2 * exp(diff/2) - (diff + 2))`
    have hdiff_num_nn : 0 ≤ diff.num := by
      unfold RatQ.val at hdiff_nn
      have := (div_nonneg_iff.mp hdiff_nn).resolve_right (fun hc => by
        have : (0 : ℝ) < (diff.den : ℝ) := Nat.cast_pos.mpr hdiff_wf; linarith)
      exact_mod_cast this.1
    have hdiff_210 : 16 * diff.num.toNat ≤ (2 * diff.den) * 2 ^ 10 := by
      have hv : (diff.num.toNat : ℝ) / (diff.den : ℝ) ≤ 100 := by
        rw [RatQ.toNat_num_div_den hdiff_num_nn]; linarith
      have hn : diff.num.toNat ≤ 100 * diff.den := by
        exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hdiff_wf)).mp hv
      lia
    have heDiff_bd : Real.exp (diff.val / 2) ≤ (eDiffHi : ℝ) / (SW18 : ℝ) := by
      obtain ⟨he_lo, he_hi, _⟩ := expPosHi20_exp_and_val_le (Nat.mul_pos two_pos hdiff_wf) hdiff_210
      have hsmall : 16 * diff.num.toNat ≤ (2 * diff.den) * 2 ^ 64 :=
        hdiff_210.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by lia)))
      have h1 := expPosHi18_sound (Nat.mul_pos two_pos hdiff_wf) hsmall ⟨he_hi, he_lo⟩
      have harg : (diff.num.toNat : ℝ) / ((2 * diff.den : ℕ) : ℝ) = diff.val / 2 := by
        rw [← RatQ.toNat_num_div_den hdiff_num_nn]; push_cast; ring
      rwa [harg] at h1
    have hsubLo_bd : (subLo : ℝ) / (SW18 : ℝ) ≤ diff.val + 2 := by
      have h1 := RatQ.to18Lo_le (RatQ.add_wf diff (RatQ.ofNat 2))
      rw [RatQ.add_val hdiff_wf (RatQ.ofNat_wf 2), RatQ.ofNat_val] at h1
      simpa [subLo] using h1
    set compR := (2 / width.val) * (2 * Real.exp (diff.val / 2) - (diff.val + 2))
    have h2e_ge : diff.val + 2 ≤ 2 * Real.exp (diff.val / 2) := by
      have := Real.add_one_le_exp (diff.val / 2); linarith
    have hcompR_nn : 0 ≤ compR := mul_nonneg (by positivity) (by linarith)
    have hcomp_bd : compR ≤ (compScale18 : ℝ) / (SW18 : ℝ) := by
      have hsub_le_2e : subLo ≤ 2 * eDiffHi := by
        have hR : (subLo : ℝ) / (SW18 : ℝ) ≤ ((2 * eDiffHi : ℤ) : ℝ) / (SW18 : ℝ) := by
          push_cast; rw [mul_div_assoc]; linarith
        have hR' : (subLo : ℝ) ≤ ((2 * eDiffHi : ℤ) : ℝ) :=
          (div_le_div_iff_of_pos_right SW18_real_pos).mp hR
        exact_mod_cast hR'
      dsimp only [compScale18]
      simp only [bleInt_eq, decide_eq_true hsub_le_2e, ↓reduceIte]
      have hdiff_exp : 2 * Real.exp (diff.val / 2) - (diff.val + 2) ≤
          ((2 * eDiffHi - subLo : ℤ) : ℝ) / (SW18 : ℝ) := by
        push_cast; rw [sub_div, mul_div_assoc]; linarith
      have h2w_bd : 2 / width.val ≤ (((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ) := by
        rw [← h2w_val]; exact RatQ.le_to18Hi h2w_wf
      have hm := mulHi18_sound (by linarith) (by positivity) hdiff_exp h2w_bd
      simpa [compR, mul_comm] using hm
    -- `eMid` bounds `exp ((left + right) / 2)`
    have hmid_wf : midSum.WF := RatQ.add_wf _ _
    have hmid_val : midSum.val = left.val + right.val := RatQ.add_val hleft_wf hright_wf
    have hmid_nn : midSum.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨by
      have h : (0 : ℝ) ≤ (midSum.num : ℝ) / (midSum.den : ℝ) := by
        change 0 ≤ midSum.val; rw [hmid_val]; linarith
      have := (div_nonneg_iff.mp h).resolve_right (fun hc => by
        have : (0 : ℝ) < (midSum.den : ℝ) := Nat.cast_pos.mpr hmid_wf; linarith)
      exact_mod_cast this.1, hmid_wf⟩
    have heMid_mem : SwSci18.MemUpper (Real.exp ((left.val + right.val) / 2)) eMid := by
      have hsm : 16 * midSum.num.toNat ≤ (2 * midSum.den) * 2 ^ 64 := by
        have h1 := ratQ_hsmall_of_le hmid_nn (by rw [hmid_val]; linarith)
        lia
      have h := expPosHiSci18_sound (Nat.mul_pos two_pos hmid_wf) hsm
      have harg : (midSum.num.toNat : ℝ) / ((2 * midSum.den : ℕ) : ℝ) = (left.val + right.val) / 2 := by
        rw [← hmid_val, ← RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hmid_nn)]
        push_cast; ring
      rwa [harg] at h
    -- Combine `spBin ≤ (Mj * height * compR) * exp ((left + right) / 2)`
    have hspBin_le : spBin ≤ (Mj * height.val * compR) * Real.exp ((left.val + right.val) / 2) := by
      have he_prod : Real.exp ((left.val + right.val) / 2) =
          Real.exp (right.val / 2) * Real.exp (left.val / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [spBin, Mj]
      rw [he_prod, show (∑ p ∈ qrOddPrimes left.val right.val, (1 : ℝ) / (p : ℝ)) * height.val * compR * (Real.exp (right.val / 2) * Real.exp (left.val / 2)) = ∑ p ∈ qrOddPrimes left.val right.val, (Real.exp (right.val / 2) * Real.exp (left.val / 2) * (1 / (p : ℝ)) * height.val * compR) by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
      have hp_gt : Real.exp left.val < (p : ℝ) := (mem_qrOddPrimes.mp hp).2.2.1
      have hp_le_r : (p : ℝ) ≤ Real.exp right.val := (mem_qrOddPrimes.mp hp).2.2.2
      have hp_le_last : (p : ℝ) ≤ Real.exp (cap.val + width.val) :=
        hp_le_r.trans (Real.exp_le_exp.mpr hrl)
      obtain ⟨hlog_gt, hlog_le⟩ := qrOddPrimes_log_mem hp
      have hwp : taperedWeight cap.val width.val p ≤ height.val := by
        rw [hh_val]; exact taperedWeight_le_of_ge hw_pos hcl hlog_gt.le (hlog_le.trans hrl)
      have hsq_p : Real.sqrt (p : ℝ) ≤ Real.exp (right.val / 2) := by
        rw [← sqrt_exp_eq]; exact Real.sqrt_le_sqrt hp_le_r
      have hint_le : ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u ≤
          Real.exp (left.val / 2) * compR := by
        have hint1 : IntervalIntegrable (taperedIntegrand cap.val width.val) volume (Real.exp left.val) (p : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hp_gt.le]; exact taperedIntegrand_continuousOn hw_pos (Real.exp_pos _)
        have hint2 : IntervalIntegrable (taperedIntegrand cap.val width.val) volume (p : ℝ) (Real.exp (cap.val + width.val)) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hp_le_last]; exact taperedIntegrand_continuousOn hw_pos hp_pos
        have h1_nn : 0 ≤ ∫ u in (Real.exp left.val)..(p : ℝ), taperedIntegrand cap.val width.val u :=
          intervalIntegral.integral_nonneg hp_gt.le (fun _ _ => taperedIntegrand_nonneg _ _ _)
        have htot := tapered_integral_ramp hw_pos hcl (hlr.trans hrl)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at htot
        dsimp [compR]; rw [hdiff_val]; linarith
      have hrew : taperedWeight cap.val width.val p / Real.sqrt (p : ℝ) =
          (1 / (p : ℝ)) * (Real.sqrt (p : ℝ) * taperedWeight cap.val width.val p) := by
        have hsq2 : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
        have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        field_simp [hp_pos.ne', hsq_ne]; rw [hsq2]
      rw [hrew]
      have hprod_le : Real.sqrt (p : ℝ) * taperedWeight cap.val width.val p ≤
          Real.exp (right.val / 2) * height.val :=
        mul_le_mul hsq_p hwp (taperedWeight_nonneg _ _ _) (Real.exp_pos _).le
      have hint_nn : 0 ≤ ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u :=
        intervalIntegral.integral_nonneg hp_le_last (fun _ _ => taperedIntegrand_nonneg _ _ _)
      have hmain := mul_le_mul hprod_le hint_le hint_nn (mul_nonneg (Real.exp_pos _).le hh_nn)
      have hscaled := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
      calc (1 / (p : ℝ)) * (Real.sqrt (p : ℝ) * taperedWeight cap.val width.val p) *
            ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u
          = (1 / (p : ℝ)) * ((Real.sqrt (p : ℝ) * taperedWeight cap.val width.val p) *
            ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u) := by ring
        _ ≤ (1 / (p : ℝ)) * (Real.exp (right.val / 2) * height.val * (Real.exp (left.val / 2) * compR)) := hscaled
        _ = Real.exp (right.val / 2) * Real.exp (left.val / 2) * (1 / (p : ℝ) * height.val * compR) := by ring
        _ = Real.exp (right.val / 2) * Real.exp (left.val / 2) * (1 / (p : ℝ)) * height.val * compR := by ring
    have hspAdd_mem : SwSci18.MemUpper spBin spAdd := by
      have hmh : Mj * height.val ≤ (mulHi18 h18 height.to18Hi : ℝ) / (SW18 : ℝ) :=
        mulHi18_sound hMj_nn hh_nn hMj_le (RatQ.le_to18Hi hh_wf)
      have htf : Mj * height.val * compR ≤ (termFac : ℝ) / (SW18 : ℝ) :=
        mulHi18_sound (mul_nonneg hMj_nn hh_nn) hcompR_nn hmh hcomp_bd
      have hmul := SwSci18.mul_mem (mul_nonneg (mul_nonneg hMj_nn hh_nn) hcompR_nn)
        (Real.exp_pos _).le (SwSci18.of18_mem htf) heMid_mem
      exact ⟨hmul.1, hspBin_le.trans hmul.2⟩
    -- Apply IH on `[right, last]`
    have ⟨hih_d, hih_s⟩ := ih (j + 1) (dAcc + dAdd) (spAcc.add spAdd) (dBase + dBin) (spBase + spBin)
      (by lia) (add_nonneg hdBase0 hdBin_nn) (by rw [Int.cast_add, add_div]; linarith)
      (add_nonneg hspBase0 hspBin_nn) (SwSci18.add_mem hspBase hspAdd_mem)
    obtain ⟨hsplit, hdisj⟩ := qrOddPrimes_split hlr hrl
    dsimp only
    rw [← hleft_val, hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
    rw [← hright_val] at hih_d hih_s
    exact ⟨by dsimp [dBin] at hih_d; linarith,
           ⟨hih_s.1, by dsimp [spBin] at hih_s; linarith [hih_s.2]⟩⟩

private theorem ceilDiv_mul_le {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) :
    ceilDiv n d * d ≤ n + d - 1 := by
  cases n with
  | negSucc _ => lia
  | ofNat nn =>
    cases d with
    | negSucc _ => lia
    | ofNat dd =>
      cases dd with
      | zero => lia
      | succ d' =>
        simp only [ceilDiv]
        have h := Nat.div_mul_le_self (nn + d') (d' + 1)
        change (((nn + d') / (d' + 1) : ℕ) : ℤ) * ((d' + 1 : ℕ) : ℤ) ≤ (nn : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1
        lia

private theorem nat_pow115_lt : 2 ^ 115 * 2000001 + 1 < 2 ^ 200 := by decide +kernel

private lemma pow115_mul_add_lt_pow200 :
    ((2 ^ 115 : ℕ) : ℝ) * 2000001 + 1 < ((2 ^ 200 : ℕ) : ℝ) := by
  have hnat : ((2 ^ 115 * 2000001 + 1 : ℕ) : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by
    exact_mod_cast nat_pow115_lt
  have hlhs : ((2 ^ 115 * 2000001 + 1 : ℕ) : ℝ) = ((2 ^ 115 : ℕ) : ℝ) * 2000001 + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rwa [hlhs] at hnat

private lemma two_div_width_to18Hi_le {width : RatQ} (hw_wf : width.WF)
    (hw_lo : (1 / 1000000 : ℝ) ≤ width.val) :
    (((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ) ≤ 2000001 := by
  have hw_pos : (0 : ℝ) < width.val := lt_of_lt_of_le (by norm_num) hw_lo
  have hw_num_pos : 0 < width.num := by
    unfold RatQ.val at hw_pos
    have := (div_pos_iff.mp hw_pos).resolve_right (fun hc => by
      have : (0 : ℝ) < (width.den : ℝ) := Nat.cast_pos.mpr hw_wf; linarith)
    exact_mod_cast this.1
  set q := (RatQ.ofNat 2).div width
  have hq_wf : q.WF := RatQ.div_wf _ _
  have hq_val : q.val = 2 / width.val := by
    dsimp [q]; rw [RatQ.div_val (RatQ.ofNat_wf 2) hw_wf hw_num_pos.ne', RatQ.ofNat_val]; norm_num
  have hq_nn : 0 ≤ q.num := by
    have h : (0 : ℝ) ≤ q.val := by rw [hq_val]; positivity
    unfold RatQ.val at h
    have := (div_nonneg_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hq_wf; linarith)
    exact_mod_cast this.1
  unfold RatQ.to18Hi
  simp only [beq_false_of_ne hq_wf.ne', Bool.false_eq_true, ↓reduceIte]
  have hcd := ceilDiv_mul_le (mul_nonneg hq_nn SW18_pos.le) (Int.natCast_pos.mpr hq_wf)
  have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hq_wf
  have hcdR : (ceilDiv (q.num * SW18) (q.den : ℤ) : ℝ) ≤
      (q.num : ℝ) * (SW18 : ℝ) / (q.den : ℝ) + 1 := by
    rw [← mul_le_mul_iff_left₀ hdenR, add_mul, div_mul_cancel₀ _ hdenR.ne', one_mul]
    have h' : (ceilDiv (q.num * SW18) (q.den : ℤ) : ℝ) * (q.den : ℝ) ≤
        (q.num : ℝ) * (SW18 : ℝ) + (q.den : ℝ) - 1 := by exact_mod_cast hcd
    linarith
  have h2w_le2M : 2 / width.val ≤ 2000000 := by rw [div_le_iff₀ hw_pos]; linarith
  have hval_eq : (q.num : ℝ) * (SW18 : ℝ) / (q.den : ℝ) / (SW18 : ℝ) = 2 / width.val := by
    rw [← hq_val]; unfold RatQ.val; field_simp [SW18_real_pos.ne']
  have hinv1 : (1 : ℝ) / (SW18 : ℝ) ≤ 1 := by
    rw [div_le_one SW18_real_pos, SW18_real_eq_pow]; norm_num
  calc (ceilDiv (q.num * SW18) (q.den : ℤ) : ℝ) / (SW18 : ℝ)
      ≤ ((q.num : ℝ) * (SW18 : ℝ) / (q.den : ℝ) + 1) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hcdR SW18_real_pos.le
    _ = 2 / width.val + 1 / (SW18 : ℝ) := by rw [add_div, hval_eq]
    _ ≤ 2000001 := by linarith

private def taperedEffEnd (cap width : RatQ) : RatQ :=
  let eHalfHi := expPosHi18 width.num.toNat (2 * width.den)
  let inc18 := mulHi18 (if bleInt SW18 eHalfHi then eHalfHi - SW18 else 0)
    ((RatQ.ofNat 2).div width).to18Hi
  let logIncHi := logPosHi18 inc18.toNat SW18_NAT
  cap.add ⟨2 * logIncHi, SW18_NAT⟩

private theorem tapered_effEnd_bounds {cap width : RatQ}
    (hcap_wf : cap.WF) (hw_wf : width.WF)
    (hcap_le : cap.val ≤ 3000) (hw_lo : (1 / 1000000 : ℝ) ≤ width.val)
    (hw_le : width.val ≤ 100) :
    let effEnd := taperedEffEnd cap width
    effEnd.WF ∧ cap.val ≤ effEnd.val ∧ effEnd.val ≤ 6000 ∧
    Real.exp (cap.val / 2) * ((2 / width.val) * (Real.exp (width.val / 2) - 1)) ≤
      Real.exp (effEnd.val / 2) := by
  dsimp only [taperedEffEnd]
  set eHalfHi := expPosHi18 width.num.toNat (2 * width.den)
  set inc18 := mulHi18 (if bleInt SW18 eHalfHi then eHalfHi - SW18 else 0)
    ((RatQ.ofNat 2).div width).to18Hi
  set logIncHi := logPosHi18 inc18.toNat SW18_NAT
  set effEnd := cap.add ⟨2 * logIncHi, SW18_NAT⟩
  have hw_pos : (0 : ℝ) < width.val := lt_of_lt_of_le (by norm_num) hw_lo
  have hw_num_pos : 0 < width.num := by
    unfold RatQ.val at hw_pos
    have := (div_pos_iff.mp hw_pos).resolve_right (fun hc => by
      have : (0 : ℝ) < (width.den : ℝ) := Nat.cast_pos.mpr hw_wf; linarith)
    exact_mod_cast this.1
  have hw_210 : 16 * width.num.toNat ≤ (2 * width.den) * 2 ^ 10 := by
    have hv : (width.num.toNat : ℝ) / (width.den : ℝ) ≤ 100 := by
      rw [RatQ.toNat_num_div_den hw_num_pos.le]; exact hw_le
    have hn : width.num.toNat ≤ 100 * width.den := by
      exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hw_wf)).mp hv
    lia
  have heHalf_ge : Real.exp (width.val / 2) ≤ (eHalfHi : ℝ) / (SW18 : ℝ) := by
    obtain ⟨he_lo, he_hi, _⟩ := expPosHi20_exp_and_val_le (Nat.mul_pos two_pos hw_wf) hw_210
    have hsmall : 16 * width.num.toNat ≤ (2 * width.den) * 2 ^ 64 :=
      hw_210.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by lia)))
    have h1 := expPosHi18_sound (Nat.mul_pos two_pos hw_wf) hsmall ⟨he_hi, he_lo⟩
    have harg : (width.num.toNat : ℝ) / ((2 * width.den : ℕ) : ℝ) = width.val / 2 := by
      rw [← RatQ.toNat_num_div_den hw_num_pos.le]; push_cast; ring
    rwa [harg] at h1
  have heHalf_le : (eHalfHi : ℝ) / (SW18 : ℝ) ≤ ((2 ^ 115 : ℕ) : ℝ) := by
    have h1 := expPosHi18_le_pow2 (Nat.mul_pos two_pos hw_wf) hw_210
    rwa [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow] at h1
  have he_gt1 : 1 + width.val / 2 ≤ Real.exp (width.val / 2) := by
    linarith [Real.add_one_le_exp (width.val / 2)]
  have hSW_le_eHalf : SW18 ≤ eHalfHi := by
    have hR : (SW18 : ℝ) / (SW18 : ℝ) ≤ (eHalfHi : ℝ) / (SW18 : ℝ) := by
      rw [div_self SW18_real_pos.ne']; linarith
    exact_mod_cast (div_le_div_iff_of_pos_right SW18_real_pos).mp hR
  have h2w_wf : ((RatQ.ofNat 2).div width).WF := RatQ.div_wf _ _
  have h2w_val : ((RatQ.ofNat 2).div width).val = 2 / width.val := by
    rw [RatQ.div_val (RatQ.ofNat_wf 2) hw_wf hw_num_pos.ne', RatQ.ofNat_val]; norm_num
  have hinc_ge : (2 / width.val) * (Real.exp (width.val / 2) - 1) ≤ (inc18 : ℝ) / (SW18 : ℝ) := by
    dsimp only [inc18]
    simp only [bleInt_eq, decide_eq_true hSW_le_eHalf, ↓reduceIte]
    have h1 : Real.exp (width.val / 2) - 1 ≤ ((eHalfHi - SW18 : ℤ) : ℝ) / (SW18 : ℝ) := by
      rw [Int.cast_sub, sub_div, div_self SW18_real_pos.ne']; linarith
    have h2 : 2 / width.val ≤ (((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ) := by
      rw [← h2w_val]; exact RatQ.le_to18Hi h2w_wf
    have hm := mulHi18_sound (by linarith) (by positivity) h1 h2
    simpa [mul_comm] using hm
  have hinc_ge1 : (1 : ℝ) ≤ (inc18 : ℝ) / (SW18 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 / width.val) * (Real.exp (width.val / 2) - 1) := by
      have : width.val / 2 ≤ Real.exp (width.val / 2) - 1 := by linarith
      calc (1 : ℝ) = (2 / width.val) * (width.val / 2) := by field_simp [hw_pos.ne']
        _ ≤ (2 / width.val) * (Real.exp (width.val / 2) - 1) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    exact h1.trans hinc_ge
  have hinc_ge_SW : SW18 ≤ inc18 := by
    have hR : (SW18 : ℝ) ≤ (inc18 : ℝ) := by
      have := (le_div_iff₀ SW18_real_pos).mp hinc_ge1; linarith
    exact_mod_cast hR
  have hinc_leR : (inc18 : ℝ) / (SW18 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by
    dsimp only [inc18, mulHi18]
    simp only [bleInt_eq, decide_eq_true hSW_le_eHalf, ↓reduceIte]
    have ha_nn : 0 ≤ eHalfHi - SW18 := by lia
    have hb_nn : 0 ≤ ((RatQ.ofNat 2).div width).to18Hi := by
      have h : (0 : ℝ) ≤ (((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ) :=
        le_trans (by positivity) (h2w_val ▸ RatQ.le_to18Hi h2w_wf)
      have h' : (0 : ℝ) ≤ (((RatQ.ofNat 2).div width).to18Hi : ℝ) :=
        (div_nonneg_iff.mp h).resolve_right (fun hc => by linarith [SW18_real_pos]) |>.1
      exact_mod_cast h'
    have hprod_le : ((eHalfHi - SW18 : ℤ) : ℝ) / (SW18 : ℝ) *
        ((((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ)) ≤ ((2 ^ 115 : ℕ) : ℝ) * 2000001 := by
      refine mul_le_mul ?_ (two_div_width_to18Hi_le hw_wf hw_lo)
        (div_nonneg (by exact_mod_cast hb_nn) SW18_real_pos.le) (Nat.cast_nonneg _)
      rw [Int.cast_sub, sub_div, div_self SW18_real_pos.ne']; linarith
    have hcd := ceilDiv_mul_le (mul_nonneg ha_nn hb_nn) SW18_pos
    have hcdR : (ceilDiv ((eHalfHi - SW18) * ((RatQ.ofNat 2).div width).to18Hi) SW18 : ℝ) / (SW18 : ℝ) ≤
        ((eHalfHi - SW18 : ℤ) : ℝ) / (SW18 : ℝ) *
          ((((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ)) + 1 / (SW18 : ℝ) := by
      have h' : (ceilDiv ((eHalfHi - SW18) * ((RatQ.ofNat 2).div width).to18Hi) SW18 : ℝ) * (SW18 : ℝ) ≤
          ((eHalfHi - SW18 : ℤ) : ℝ) * (((RatQ.ofNat 2).div width).to18Hi : ℝ) + (SW18 : ℝ) - 1 := by
        exact_mod_cast hcd
      rw [div_le_iff₀ SW18_real_pos]
      have hmul : (((eHalfHi - SW18 : ℤ) : ℝ) / (SW18 : ℝ) *
          ((((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ)) + 1 / (SW18 : ℝ)) * (SW18 : ℝ) =
          ((eHalfHi - SW18 : ℤ) : ℝ) * (((RatQ.ofNat 2).div width).to18Hi : ℝ) / (SW18 : ℝ) + 1 := by
        field_simp [SW18_real_pos.ne']
      rw [hmul, ← mul_le_mul_iff_left₀ SW18_real_pos, add_mul, div_mul_cancel₀ _ SW18_real_pos.ne', one_mul]
      linarith
    have hinv1 : (1 : ℝ) / (SW18 : ℝ) ≤ 1 := by
      rw [div_le_one SW18_real_pos, SW18_real_eq_pow]; norm_num
    have hbig := pow115_mul_add_lt_pow200
    linarith only [hcdR, hprod_le, hinv1, hbig]
  have hinc_nn : 0 ≤ inc18 := SW18_pos.le.trans hinc_ge_SW
  have hinc_lt_200 : inc18.toNat < SW18_NAT * 2 ^ 200 := by
    have hnat_eq : (inc18.toNat : ℝ) = (inc18 : ℝ) := by
      have : (inc18.toNat : ℤ) = inc18 := Int.toNat_of_nonneg hinc_nn
      exact_mod_cast this
    have hR : (inc18.toNat : ℝ) < (SW18_NAT : ℝ) * ((2 ^ 200 : ℕ) : ℝ) := by
      rw [hnat_eq, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq, mul_comm]
      exact (div_lt_iff₀ SW18_real_pos).mp hinc_leR
    exact_mod_cast hR
  have hlogInc_ge : Real.log ((2 / width.val) * (Real.exp (width.val / 2) - 1)) ≤
      (logIncHi : ℝ) / (SW18 : ℝ) := by
    have hsw_pos : 0 < SW18_NAT := by unfold SW18_NAT; positivity
    have hge_nat : SW18_NAT ≤ inc18.toNat := by
      have : (SW18_NAT : ℤ) ≤ (inc18.toNat : ℤ) := by
        rw [SW18_NAT_eq, Int.toNat_of_nonneg hinc_nn]; exact hinc_ge_SW
      exact_mod_cast this
    have hl := logPosHi18_sound hsw_pos hge_nat hinc_lt_200
    have hnat_eq : (inc18.toNat : ℝ) / (SW18_NAT : ℝ) = (inc18 : ℝ) / (SW18 : ℝ) := by
      have h1 : (inc18.toNat : ℤ) = inc18 := Int.toNat_of_nonneg hinc_nn
      rw [show (inc18.toNat : ℝ) = (inc18 : ℝ) by exact_mod_cast h1,
          show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    rw [hnat_eq] at hl
    have hpos_arg : 0 < (2 / width.val) * (Real.exp (width.val / 2) - 1) := by
      have : width.val / 2 ≤ Real.exp (width.val / 2) - 1 := by linarith
      exact mul_pos (by positivity) (by linarith)
    exact (Real.log_le_log hpos_arg hinc_ge).trans hl
  have h2l_wf : (⟨2 * logIncHi, SW18_NAT⟩ : RatQ).WF := by unfold RatQ.WF SW18_NAT; positivity
  have heff_val : effEnd.val = cap.val + 2 * ((logIncHi : ℝ) / (SW18 : ℝ)) := by
    dsimp [effEnd]; rw [RatQ.add_val hcap_wf h2l_wf]; unfold RatQ.val
    rw [show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]; push_cast; ring
  have hlogInc_nn : 0 ≤ logIncHi := logPosHi18_nonneg _ _
  have hlogInc_le : (logIncHi : ℝ) / (SW18 : ℝ) ≤ 1100 := by
    rw [div_le_iff₀ SW18_real_pos]
    have h1 := logPosHi18_le_const inc18.toNat SW18_NAT
    have hR : (logIncHi : ℝ) ≤ ((1100 * SW18 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at hR; linarith
  refine ⟨RatQ.add_wf _ _, ?_, ?_, ?_⟩
  · rw [heff_val]
    have : (0 : ℝ) ≤ (logIncHi : ℝ) / (SW18 : ℝ) :=
      div_nonneg (by exact_mod_cast hlogInc_nn) SW18_real_pos.le
    linarith
  · rw [heff_val]; linarith
  · have hpos_arg : 0 < (2 / width.val) * (Real.exp (width.val / 2) - 1) := by
      have : width.val / 2 ≤ Real.exp (width.val / 2) - 1 := by linarith
      exact mul_pos (by positivity) (by linarith)
    have hinc_exp : (2 / width.val) * (Real.exp (width.val / 2) - 1) ≤
        Real.exp ((logIncHi : ℝ) / (SW18 : ℝ)) := by
      rw [← Real.exp_log hpos_arg]; exact Real.exp_le_exp.mpr hlogInc_ge
    have hsplit : Real.exp (effEnd.val / 2) =
        Real.exp (cap.val / 2) * Real.exp ((logIncHi : ℝ) / (SW18 : ℝ)) := by
      rw [heff_val, ← Real.exp_add]; exact congrArg Real.exp (by ring)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hinc_exp (Real.exp_pos _).le

private lemma prod_let_eta {α β γ δ : Type*} (p : α × β) (f : α → γ) (g : β → δ) :
    (let (a, b) := p; (f a, g b)) = (f p.1, g p.2) := by
  rcases p with ⟨a, b⟩; rfl

private lemma taperedRootsFast_eq (first cap width : RatQ) :
    taperedRootsFast first cap width =
      let r := taperedRootsFast.rampLoop cap width (cap.add width) (width.div (RatQ.ofNat 8)) 8 0
        (harmonicsHi18 first cap) (spacingCoeffFast first (taperedEffEnd cap width) cap)
      (SwSci18.of18 (sqrtHi18 r.1), r.2.sqrt) := by
  unfold taperedRootsFast taperedEffEnd
  let r := taperedRootsFast.rampLoop cap width (cap.add width) (width.div (RatQ.ofNat 8)) 8 0
    (harmonicsHi18 first cap)
    (spacingCoeffFast first
      (cap.add ⟨2 * logPosHi18
        (mulHi18 (if bleInt SW18 (expPosHi18 width.num.toNat (2 * width.den))
          then expPosHi18 width.num.toNat (2 * width.den) - SW18 else 0)
          ((RatQ.ofNat 2).div width).to18Hi).toNat SW18_NAT, SW18_NAT⟩)
      cap)
  change (match r with | (diagTot, spTot) => (SwSci18.of18 (sqrtHi18 diagTot), spTot.sqrt)) =
    (SwSci18.of18 (sqrtHi18 r.1), r.2.sqrt)
  exact prod_let_eta r (fun d => SwSci18.of18 (sqrtHi18 d)) SwSci18.sqrt

private lemma taperedRootsFast_from_pair
    {first cap width : RatQ} (hw_pos : (0 : ℝ) < width.val)
    {r : ℤ × SwSci18}
    (hdiag : ∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
        (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ) ≤ (r.1 : ℝ) / (SW18 : ℝ))
    (hsp : SwSci18.MemUpper
      (∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
        (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u) r.2) :
    ∃ d o,
      PrimeL2Bounds (qrOddPrimes first.val (cap.val + width.val))
        (taperedWeight cap.val width.val) d o ∧
      SwSci18.MemUpper d (SwSci18.of18 (sqrtHi18 r.1)) ∧
      SwSci18.MemUpper o r.2.sqrt := by
  set Dtot := ∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
    (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ)
  set Stot := ∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
    (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
      ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u
  have hD_nn : 0 ≤ Dtot := Finset.sum_nonneg fun _ _ => by positivity
  have hS_nn : 0 ≤ Stot := Finset.sum_nonneg fun p hp => by
    have hp_le : (p : ℝ) ≤ Real.exp (cap.val + width.val) := (mem_qrOddPrimes.mp hp).2.2.2
    exact mul_nonneg (div_nonneg (taperedWeight_nonneg _ _ _) (Real.sqrt_nonneg _))
      (intervalIntegral.integral_nonneg hp_le fun _ _ => taperedIntegrand_nonneg _ _ _)
  refine ⟨Real.sqrt Dtot, Real.sqrt Stot, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_⟩,
    SwSci18.of18_mem (sqrtHi18_sound hdiag), SwSci18.sqrt_mem hsp⟩
  · rw [Real.sq_sqrt hD_nn]
  · intro g hg hodd
    have hsp' := tapered_offdiag_le_integral (first := first.val) (cap := cap.val) hw_pos hg hodd
    rw [Real.sq_sqrt hS_nn]
    calc _ ≤ (1 / (g : ℝ)) * Stot := hsp'
      _ = Stot / (g : ℝ) := by ring

/-- **Soundness of `taperedRootsFast`**:
    Certifies `PrimeL2Bounds (qrOddPrimes first (cap + width)) (taperedWeight cap width) d o`. -/
theorem taperedRootsFast_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {first cap width : RatQ}
    (hfirst_wf : first.WF) (hcap_wf : cap.WF) (hw_wf : width.WF)
    (hfirst32 : (32 / 10 : ℝ) ≤ first.val) (hfc : first.val ≤ cap.val)
    (hcap_le : cap.val ≤ 3000) (hw_lo : (1 / 1000000 : ℝ) ≤ width.val)
    (hw_le : width.val ≤ 100) (hspan : cap.val - first.val ≤ 1024) :
    ∃ d o,
      PrimeL2Bounds (qrOddPrimes first.val (cap.val + width.val))
        (taperedWeight cap.val width.val) d o ∧
      SwSci18.MemUpper d (taperedRootsFast first cap width).1 ∧
      SwSci18.MemUpper o (taperedRootsFast first cap width).2 := by
  have hw_pos : (0 : ℝ) < width.val := lt_of_lt_of_le (by norm_num) hw_lo
  have hfirst_pos : first.isPos = true := RatQ.isPos_iff.mpr ⟨by
    have h : (0 : ℝ) < (first.num : ℝ) / (first.den : ℝ) := by unfold RatQ.val at hfirst32; linarith
    have := (div_pos_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (first.den : ℝ) := Nat.cast_pos.mpr hfirst_wf; linarith)
    exact_mod_cast this.1, hfirst_wf⟩
  have hcap_pos : cap.isPos = true := RatQ.isPos_iff.mpr ⟨by
    have h : (0 : ℝ) < (cap.num : ℝ) / (cap.den : ℝ) := by
      have : (32 / 10 : ℝ) ≤ cap.val := hfirst32.trans hfc
      unfold RatQ.val at this; linarith
    have := (div_pos_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (cap.den : ℝ) := Nat.cast_pos.mpr hcap_wf; linarith)
    exact_mod_cast this.1, hcap_wf⟩
  obtain ⟨heff_wf, hcap_le_eff, heff_le, heff_half⟩ :=
    tapered_effEnd_bounds hcap_wf hw_wf hcap_le hw_lo hw_le
  -- 1. Flat part (`qrOddPrimes first cap`) diagonal and off-diagonal bounds
  set dFlat := ∑ p ∈ qrOddPrimes first.val cap.val,
    (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ)
  have hdFlat_nn : 0 ≤ dFlat := Finset.sum_nonneg fun _ _ => by positivity
  have hdFlat_le : dFlat ≤ (harmonicsHi18 first cap : ℝ) / (SW18 : ℝ) := by
    have heq : dFlat = ∑ p ∈ qrOddPrimes first.val cap.val, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [taperedWeight_eq_one_of_le (qrOddPrimes_log_mem hp).2, one_pow]
    rw [heq]
    refine (qrOddPrimes_sum_inv_le_Ioc _ _).trans
      (sum_inv_primes_Ioc_le_harmonicsHi18 hGRH hfirst_pos hcap_pos hfirst32 hfc ?_)
    have h2pow : (2000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
    nlinarith only [hfirst32, hcap_le, h2pow]
  set spFlat := ∑ p ∈ qrOddPrimes first.val cap.val,
    (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
      ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u
  have hspFlat_nn : 0 ≤ spFlat := Finset.sum_nonneg fun p hp => by
    have hp_le : (p : ℝ) ≤ Real.exp (cap.val + width.val) :=
      (mem_qrOddPrimes.mp hp).2.2.2.trans (Real.exp_le_exp.mpr (by linarith))
    exact mul_nonneg (div_nonneg (taperedWeight_nonneg _ _ _) (Real.sqrt_nonneg _))
      (intervalIntegral.integral_nonneg hp_le fun _ _ => taperedIntegrand_nonneg _ _ _)
  have hspFlat_le : spFlat ≤ 2 * ∑ p ∈ qrOddPrimes first.val cap.val,
      (Real.sqrt (Real.exp (taperedEffEnd cap width).val / (p : ℝ)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hp_le_cap : (p : ℝ) ≤ Real.exp cap.val := (mem_qrOddPrimes.mp hp).2.2.2
    rw [taperedWeight_eq_one_of_le (qrOddPrimes_log_mem hp).2,
      tapered_integral_from_flat hw_pos hp_pos hp_le_cap]
    have hsq_div : Real.exp ((taperedEffEnd cap width).val / 2) / Real.sqrt (p : ℝ) =
        Real.sqrt (Real.exp (taperedEffEnd cap width).val / (p : ℝ)) := by
      rw [Real.sqrt_div (Real.exp_pos _).le, sqrt_exp_eq]
    calc (1 / Real.sqrt (p : ℝ)) *
          (2 * (Real.exp (cap.val / 2) * ((2 / width.val) * (Real.exp (width.val / 2) - 1)) - Real.sqrt (p : ℝ)))
        ≤ (1 / Real.sqrt (p : ℝ)) * (2 * (Real.exp ((taperedEffEnd cap width).val / 2) - Real.sqrt (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (Real.exp ((taperedEffEnd cap width).val / 2) / Real.sqrt (p : ℝ) - 1) := by
          field_simp [hsq_pos.ne']
      _ = 2 * (Real.sqrt (Real.exp (taperedEffEnd cap width).val / (p : ℝ)) - 1) := by rw [hsq_div]
  have hsp0_mem : SwSci18.MemUpper spFlat (spacingCoeffFast first (taperedEffEnd cap width) cap) := by
    have h := spacingCoeffFast_sound hGRH hfirst_wf heff_wf hcap_wf hfirst32 hfc hcap_le_eff heff_le hspan
    exact ⟨h.1, hspFlat_le.trans h.2⟩
  -- 2. Combine flat part + 8-bin `rampLoop`
  have hloop := taperedRootsFast_rampLoop_sound hGRH hcap_wf hw_wf (hfirst32.trans hfc) hcap_le hw_pos hw_le
    8 0 (harmonicsHi18 first cap) (spacingCoeffFast first (taperedEffEnd cap width) cap)
    dFlat spFlat (by lia) hdFlat_nn hdFlat_le hspFlat_nn hsp0_mem
  obtain ⟨hdiag_tot, hsp_tot⟩ := hloop
  simp only [Nat.cast_zero, zero_mul, add_zero] at hdiag_tot hsp_tot
  obtain ⟨hsplit, hdisj⟩ := qrOddPrimes_split hfc (show cap.val ≤ cap.val + width.val by linarith)
  have hD_eq : ∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
        (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ) =
      dFlat + ∑ p ∈ qrOddPrimes cap.val (cap.val + width.val),
        (taperedWeight cap.val width.val p) ^ 2 / (p : ℝ) := by
    dsimp [dFlat]; rw [hsplit, Finset.sum_union hdisj]
  have hS_eq : ∑ p ∈ qrOddPrimes first.val (cap.val + width.val),
        (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u =
      spFlat + ∑ p ∈ qrOddPrimes cap.val (cap.val + width.val),
        (taperedWeight cap.val width.val p / Real.sqrt (p : ℝ)) *
          ∫ u in (p : ℝ)..(Real.exp (cap.val + width.val)), taperedIntegrand cap.val width.val u := by
    dsimp [spFlat]; rw [hsplit, Finset.sum_union hdisj]
  rw [← hD_eq] at hdiag_tot
  rw [← hS_eq] at hsp_tot
  rw [taperedRootsFast_eq]
  exact taperedRootsFast_from_pair hw_pos hdiag_tot hsp_tot

/-! ## Section 2: `evalPairFast`, `stripRootsSci18`, `checkQrEntryFast` & `qrTreeOfChunk_valid` -/

/-- **Soundness of `evalPairFast`** for ALL modes (`0..2`, `3`, `≥ 4`). -/
theorem evalPairFast_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {first cap width : RatQ}
    (hfirst_wf : first.WF) (hcap_wf : cap.WF) (hw_wf : width.WF)
    (hfirst32 : (32 / 10 : ℝ) ≤ first.val) (hfc : first.val ≤ cap.val)
    (hcap_le : cap.val ≤ 3000) (hw_lo : (1 / 1000000 : ℝ) ≤ width.val)
    (hw_le : width.val ≤ 100) (hspan : cap.val + width.val - first.val ≤ 1024) (mode : ℕ) :
    ∃ d o,
      PrimeL2Bounds (qrOddPrimes first.val (cap.val + width.val))
        (taperedWeight cap.val width.val) d o ∧
      SwSci18.MemUpper d (evalPairFast first cap width mode).1 ∧
      SwSci18.MemUpper o (evalPairFast first cap width mode).2 := by
  have hw_pos : (0 : ℝ) < width.val := lt_of_lt_of_le (by norm_num) hw_lo
  have hlast_wf : (cap.add width).WF := RatQ.add_wf _ _
  have hlast_val : (cap.add width).val = cap.val + width.val := RatQ.add_val hcap_wf hw_wf
  have hms : ∀ m, ∃ d o,
      PrimeL2Bounds (qrOddPrimes first.val (cap.val + width.val))
        (taperedWeight cap.val width.val) d o ∧
      SwSci18.MemUpper d (meanSquareRootsFast first (cap.add width) m).1 ∧
      SwSci18.MemUpper o (meanSquareRootsFast first (cap.add width) m).2 := by
    intro m
    obtain ⟨d, o, hbd, hd, ho⟩ := meanSquareRootsFast_sound hGRH hfirst_wf hlast_wf hfirst32
      (by rw [hlast_val]; linarith) (by rw [hlast_val]; linarith) (by rw [hlast_val]; linarith) m
    rw [hlast_val] at hbd
    exact ⟨d, o, hbd.mono_weight (fun p _ => taperedWeight_nonneg _ _ p)
      (fun p _ => taperedWeight_le_one hw_pos p), hd, ho⟩
  unfold evalPairFast
  by_cases hlt3 : mode < 3
  · simp only [hlt3, ↓reduceIte]; exact hms mode
  · simp only [hlt3, ↓reduceIte]
    by_cases heq3 : mode == 3
    · simp only [heq3, ↓reduceIte]
      exact taperedRootsFast_sound hGRH hfirst_wf hcap_wf hw_wf hfirst32 hfc hcap_le hw_lo hw_le (by linarith)
    · simp only [heq3, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨dm, om, hbd_m, hdm, hom⟩ := hms (mode - 4)
      obtain ⟨dt, ot, hbd_t, hdt, hot⟩ := taperedRootsFast_sound hGRH hfirst_wf hcap_wf hw_wf
        hfirst32 hfc hcap_le hw_lo hw_le (by linarith)
      generalize meanSquareRootsFast first (cap.add width) (mode - 4) = mp at hdm hom ⊢
      generalize taperedRootsFast first cap width = tp at hdt hot ⊢
      rcases mp with ⟨md, mo⟩; rcases tp with ⟨td, to_⟩
      dsimp only at hdm hom hdt hot ⊢
      by_cases hd_br : td.leSciHi (SciHi.normPos md.mant md.exp10) = true <;>
      by_cases ho_br : to_.leSciHi (SciHi.normPos mo.mant mo.exp10) = true <;>
      simp only [hd_br, ho_br, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨dt, ot, hbd_t, hdt, hot⟩
      · exact ⟨dt, om, ⟨hbd_t.1, hbd_m.2.1, hbd_t.2.2.1, hbd_m.2.2.2⟩, hdt, hom⟩
      · exact ⟨dm, ot, ⟨hbd_m.1, hbd_t.2.1, hbd_m.2.2.1, hbd_t.2.2.2⟩, hdm, hot⟩
      · exact ⟨dm, om, hbd_m, hdm, hom⟩

private lemma stripStep_eq_meanSquare1 (l r : RatQ) :
    (SwSci18.normPos (sqrtHi22 (harmonicsHi22 l r)) (-22),
      ((((SwSci18.normPos (harmonicsHi22 l r) (-22)).mul (expPosHiSci18 r.num.toNat r.den)).mul
        (SwSci18.of18 (if (r.sub l).isPos then SW18 - expNegLo18 (r.sub l).num.toNat (r.sub l).den else 0))).divNatCeil 2).sqrt) =
    meanSquareRootsFast l r 1 := by
  unfold meanSquareRootsFast; simp

/-- **Soundness of `stripRootsSci18`** (1-strip when `trans.isPos`, 2-strip otherwise). -/
theorem stripRootsSci18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {rLo rHi trans ramp : RatQ}
    (hrLo_wf : rLo.WF) (hrHi_wf : rHi.WF) (hramp_wf : ramp.WF)
    (hramp_nn : 0 ≤ ramp.val) (hramp_le : ramp.val ≤ 100)
    (hlo32 : (32 / 10 : ℝ) ≤ (rLo.sub ramp).val)
    (hlo_hi : rLo.val ≤ rHi.val) (hhi_le : rHi.val ≤ 3000) :
    let (e0, e1) := stripRootsSci18 rLo rHi trans ramp
    if trans.isPos then
      ∃ d o,
        PrimeL2Bounds (qrOddPrimes (rLo.val - ramp.val) rLo.val) (fun _ => 1) d o ∧
        SwSci18.MemUpper d e0 ∧ SwSci18.MemUpper o e1
    else
      ∃ d1 o1 d2 o2,
        PrimeL2Bounds (qrOddPrimes (rLo.val - ramp.val) rLo.val) (fun _ => 1) d1 o1 ∧
        PrimeL2Bounds (qrOddPrimes rHi.val (rHi.val + ramp.val)) (fun _ => 1) d2 o2 ∧
        SwSci18.MemUpper (d1 + d2) e0 ∧ SwSci18.MemUpper (o1 + o2) e1 := by
  have hsub_wf : (rLo.sub ramp).WF := RatQ.sub_wf _ _
  have hsub_val : (rLo.sub ramp).val = rLo.val - ramp.val := RatQ.sub_val hrLo_wf hramp_wf
  obtain ⟨d1, o1, hbd1, hd1, ho1⟩ := meanSquareRootsFast_sound hGRH hsub_wf hrLo_wf
    hlo32 (by rw [hsub_val]; linarith) (by linarith) (by rw [hsub_val]; linarith) 1
  rw [hsub_val] at hbd1
  rw [← stripStep_eq_meanSquare1] at hd1 ho1
  unfold stripRootsSci18
  by_cases ht : trans.isPos = true
  · simp only [ht, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    refine ⟨d1, o1, hbd1, ?_, ?_⟩
    · simpa [zero_add] using SwSci18.add_mem (SwSci18.zero_mem le_rfl) hd1
    · simpa [zero_add] using SwSci18.add_mem (SwSci18.zero_mem le_rfl) ho1
  · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    have hadd_wf : (rHi.add ramp).WF := RatQ.add_wf _ _
    have hadd_val : (rHi.add ramp).val = rHi.val + ramp.val := RatQ.add_val hrHi_wf hramp_wf
    obtain ⟨d2, o2, hbd2, hd2, ho2⟩ := meanSquareRootsFast_sound hGRH hrHi_wf hadd_wf
      (by linarith) (by rw [hadd_val]; linarith) (by rw [hadd_val]; linarith)
      (by rw [hadd_val]; linarith) 1
    rw [hadd_val] at hbd2
    rw [← stripStep_eq_meanSquare1] at hd2 ho2
    refine ⟨d1, o1, d2, o2, hbd1, hbd2, ?_, ?_⟩
    · have h1 := SwSci18.add_mem (SwSci18.zero_mem le_rfl) hd1
      rw [zero_add] at h1
      exact SwSci18.add_mem h1 hd2
    · have h1 := SwSci18.add_mem (SwSci18.zero_mem le_rfl) ho1
      rw [zero_add] at h1
      exact SwSci18.add_mem h1 ho2

private lemma ratQ_32_10_wf : (⟨32, 10⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
private lemma ratQ_32_10_val : (⟨32, 10⟩ : RatQ).val = 32 / 10 := by unfold RatQ.val; norm_num
private lemma ratQ_3000_wf : (⟨3000, 1⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
private lemma ratQ_3000_val : (⟨3000, 1⟩ : RatQ).val = 3000 := by unfold RatQ.val; norm_num
private lemma ratQ_100_wf : (⟨100, 1⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
private lemma ratQ_100_val : (⟨100, 1⟩ : RatQ).val = 100 := by unfold RatQ.val; norm_num
private lemma ratQ_1000_wf : (⟨1000, 1⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
private lemma ratQ_1000_val : (⟨1000, 1⟩ : RatQ).val = 1000 := by unfold RatQ.val; norm_num
private lemma ratQ_1e6_wf : (⟨1, 1000000⟩ : RatQ).WF := by unfold RatQ.WF; norm_num
private lemma ratQ_1e6_val : (⟨1, 1000000⟩ : RatQ).val = 1 / 1000000 := by unfold RatQ.val; norm_num

/-- **Soundness of `checkQrEntryFast`** under `qrSpecBounded`. -/
theorem checkQrEntryFast_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {sp : QrCertSpec} {mp : ℕ} {qr : QrRoots}
    (hbd : qrSpecBounded sp = true) (hok : checkQrEntryFast sp mp qr = true) :
    (∃ q0 qh,
      PrimeL2Bounds (qrOddPrimes sp.qLo.toReal sp.qHi.toReal)
        (if sp.trans.isPos && sp.qLo == sp.rLo then taperedWeight sp.rHi.toReal sp.trans.toReal
         else fun _ => 1) q0 qh ∧
      SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh) ∧
    (∃ r0 rh,
      PrimeL2Bounds
        (qrOddPrimes sp.rLo.toReal (if sp.trans.isPos then sp.rHi.toReal + sp.trans.toReal else sp.rHi.toReal))
        (if sp.trans.isPos then taperedWeight sp.rHi.toReal sp.trans.toReal else fun _ => 1) r0 rh ∧
      SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh) ∧
    (sp.checkSmooth = true →
      ∃ rs0 rs1,
        PrimeL2Bounds
          (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal)
            (if sp.trans.isPos then sp.rHi.toReal + sp.trans.toReal else sp.rHi.toReal + sp.midRamp.toReal))
          (if sp.trans.isPos then taperedWeight sp.rHi.toReal sp.trans.toReal else fun _ => 1) rs0 rs1 ∧
        SciHi.MemUpper rs0 qr.rs0 ∧ SciHi.MemUpper rs1 qr.rs1) ∧
    (sp.checkStrips = true →
      if sp.trans.isPos then
        ∃ e0 e1,
          PrimeL2Bounds (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal) sp.rLo.toReal)
            (fun _ => 1) e0 e1 ∧
          SciHi.MemUpper e0 qr.e0 ∧ SciHi.MemUpper e1 qr.e1
      else
        ∃ d1 o1 d2 o2,
          PrimeL2Bounds (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal) sp.rLo.toReal)
            (fun _ => 1) d1 o1 ∧
          PrimeL2Bounds (qrOddPrimes sp.rHi.toReal (sp.rHi.toReal + sp.midRamp.toReal))
            (fun _ => 1) d2 o2 ∧
          SciHi.MemUpper (d1 + d2) qr.e0 ∧ SciHi.MemUpper (o1 + o2) qr.e1) := by
  -- 1. Unpack geometric bounds from `qrSpecBounded sp = true`
  simp only [qrSpecBounded, Bool.and_eq_true] at hbd
  rcases hbd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqLo_pos, hqHi_pos⟩, hrLo_pos⟩, hrHi_pos⟩,
    htr_nn⟩, hmr_nn⟩, hqLo32_b⟩, hqLt_b⟩, hqHi3k_b⟩, hrLo32_b⟩, hrLe_b⟩, hrHi3k_b⟩,
    htr100_b⟩, hmr100_b⟩, htrLo_b⟩, hqEq_b⟩, hsm32_b⟩, hqSpan_b⟩, hrSpan_b⟩
  have hqLo_wf : sp.qLo.WF := RatQ.wf_of_isPos hqLo_pos
  have hqHi_wf : sp.qHi.WF := RatQ.wf_of_isPos hqHi_pos
  have hrLo_wf : sp.rLo.WF := RatQ.wf_of_isPos hrLo_pos
  have hrHi_wf : sp.rHi.WF := RatQ.wf_of_isPos hrHi_pos
  have htr_wf : sp.trans.WF := RatQ.wf_of_isNonneg htr_nn
  have hmr_wf : sp.midRamp.WF := RatQ.wf_of_isNonneg hmr_nn
  have htr_ge0 : 0 ≤ sp.trans.val := RatQ.isNonneg_val htr_nn
  have hmr_ge0 : 0 ≤ sp.midRamp.val := RatQ.isNonneg_val hmr_nn
  have hqLo32 : (32 / 10 : ℝ) ≤ sp.qLo.val := by
    simpa [ratQ_32_10_val] using (RatQ.le_iff ratQ_32_10_wf hqLo_wf).mp hqLo32_b
  have hqLt : sp.qLo.val < sp.qHi.val := (RatQ.lt_iff hqLo_wf hqHi_wf).mp hqLt_b
  have hqHi3k : sp.qHi.val ≤ 3000 := by
    simpa [ratQ_3000_val] using (RatQ.le_iff hqHi_wf ratQ_3000_wf).mp hqHi3k_b
  have hrLo32 : (32 / 10 : ℝ) ≤ sp.rLo.val := by
    simpa [ratQ_32_10_val] using (RatQ.le_iff ratQ_32_10_wf hrLo_wf).mp hrLo32_b
  have hrLe : sp.rLo.val ≤ sp.rHi.val := (RatQ.le_iff hrLo_wf hrHi_wf).mp hrLe_b
  have hrHi3k : sp.rHi.val ≤ 3000 := by
    simpa [ratQ_3000_val] using (RatQ.le_iff hrHi_wf ratQ_3000_wf).mp hrHi3k_b
  have htr100 : sp.trans.val ≤ 100 := by
    simpa [ratQ_100_val] using (RatQ.le_iff htr_wf ratQ_100_wf).mp htr100_b
  have hmr100 : sp.midRamp.val ≤ 100 := by
    simpa [ratQ_100_val] using (RatQ.le_iff hmr_wf ratQ_100_wf).mp hmr100_b
  have hqSpan : sp.qHi.val - sp.qLo.val ≤ 1000 := by
    have h := (RatQ.le_iff (RatQ.sub_wf _ _) ratQ_1000_wf).mp hqSpan_b
    rwa [RatQ.sub_val hqHi_wf hqLo_wf, ratQ_1000_val] at h
  have hrSpan : (sp.rHi.val + max sp.trans.val sp.midRamp.val) - (sp.rLo.val - sp.midRamp.val) ≤ 1000 := by
    have h := (RatQ.le_iff (RatQ.sub_wf _ _) ratQ_1000_wf).mp hrSpan_b
    rwa [RatQ.sub_val (RatQ.add_wf _ _) (RatQ.sub_wf _ _),
      RatQ.add_val hrHi_wf (RatQ.max_wf _ _ htr_wf hmr_wf),
      RatQ.max_val htr_wf hmr_wf, RatQ.sub_val hrLo_wf hmr_wf, ratQ_1000_val] at h
  -- 2. Unpack `checkQrEntryFast sp mp qr = true`
  unfold checkQrEntryFast at hok
  simp only [hqLo32_b, hqLt_b, hrLo32_b, hrLe_b, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hokQ, hokR⟩, hsmooth_ok⟩, hstrips_ok⟩
  rcases hokQ with ⟨⟨⟨hq_br_ok, _⟩, hq0_le⟩, hqh_le⟩
  rcases hokR with ⟨⟨⟨_, _⟩, hr0_le⟩, hrh_le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part Q
  · by_cases hqt : (sp.trans.isPos && sp.qLo == sp.rLo) = true
    · simp only [hqt, ↓reduceIte]
      have ⟨htr_pos, hqr_eq⟩ := Bool.and_eq_true _ _ |>.mp hqt
      have hqLo_eq_rLo : sp.qLo = sp.rLo := eq_of_beq hqr_eq
      have htr_lo : (1 / 1000000 : ℝ) ≤ sp.trans.val := by
        simp only [htr_pos, ↓reduceIte] at htrLo_b
        simpa [ratQ_1e6_val] using (RatQ.le_iff ratQ_1e6_wf htr_wf).mp htrLo_b
      have hqHi_eq : sp.qHi.val = sp.rHi.val + sp.trans.val := by
        simp only [htr_pos, hqr_eq, and_self, ↓reduceIte, Bool.and_eq_true] at hqEq_b
        have h1 := (RatQ.le_iff hqHi_wf (RatQ.add_wf _ _)).mp hqEq_b.1
        have h2 := (RatQ.le_iff (RatQ.add_wf _ _) hqHi_wf).mp hqEq_b.2
        rw [RatQ.add_val hrHi_wf htr_wf] at h1 h2; linarith
      by_cases hqm : mp % 8 ≥ 3
      · simp only [hqm, htr_pos, hqr_eq, and_self, ↓reduceIte] at hq0_le hqh_le
        obtain ⟨d, o, hbd_p, hd, ho⟩ := evalPairFast_sound hGRH hqLo_wf hrHi_wf htr_wf
          hqLo32 (by rw [hqLo_eq_rLo]; exact hrLe) hrHi3k htr_lo htr100
          (by rw [← hqHi_eq]; linarith) (mp % 8)
        rw [← hqHi_eq] at hbd_p
        exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hq0_le, SwSci18.memUpper_to_sciHi ho hqh_le⟩
      · simp only [hqm, ↓reduceIte] at hq0_le hqh_le
        obtain ⟨d, o, hbd_p, hd, ho⟩ := meanSquareRootsFast_sound hGRH hqLo_wf hqHi_wf
          hqLo32 hqLt.le (by linarith) (by linarith) (mp % 8)
        have htr_posR : 0 < sp.trans.val := lt_of_lt_of_le (by norm_num) htr_lo
        exact ⟨d, o, hbd_p.mono_weight (fun p _ => taperedWeight_nonneg _ _ p)
            (fun p _ => taperedWeight_le_one htr_posR p),
          SwSci18.memUpper_to_sciHi hd hq0_le, SwSci18.memUpper_to_sciHi ho hqh_le⟩
    · simp only [Bool.eq_false_iff.mpr hqt, Bool.false_eq_true, ↓reduceIte]
      have hqm : ¬ (mp % 8 ≥ 3) := by
        intro hge; simp only [hge, Bool.eq_false_iff.mpr hqt, ↓reduceIte] at hq_br_ok
        exact Bool.false_ne_true hq_br_ok
      simp only [hqm, ↓reduceIte] at hq0_le hqh_le
      obtain ⟨d, o, hbd_p, hd, ho⟩ := meanSquareRootsFast_sound hGRH hqLo_wf hqHi_wf
        hqLo32 hqLt.le (by linarith) (by linarith) (mp % 8)
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hq0_le, SwSci18.memUpper_to_sciHi ho hqh_le⟩
  -- Part R
  · by_cases htr_pos : sp.trans.isPos = true
    · simp only [htr_pos, ↓reduceIte] at hr0_le hrh_le htrLo_b ⊢
      have htr_lo : (1 / 1000000 : ℝ) ≤ sp.trans.val := by
        simpa [ratQ_1e6_val] using (RatQ.le_iff ratQ_1e6_wf htr_wf).mp htrLo_b
      have hspan_r : sp.rHi.val + sp.trans.val - sp.rLo.val ≤ 1024 := by
        have hmax := le_max_left sp.trans.val sp.midRamp.val
        linarith
      obtain ⟨d, o, hbd_p, hd, ho⟩ := evalPairFast_sound hGRH hrLo_wf hrHi_wf htr_wf
        hrLo32 hrLe hrHi3k htr_lo htr100 hspan_r ((mp / 8) % 8)
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hr0_le, SwSci18.memUpper_to_sciHi ho hrh_le⟩
    · simp only [Bool.eq_false_iff.mpr htr_pos, Bool.false_eq_true, ↓reduceIte] at hr0_le hrh_le ⊢
      have hspan_r : sp.rHi.val - sp.rLo.val ≤ 1024 := by
        have hmax := le_max_left sp.trans.val sp.midRamp.val
        linarith
      obtain ⟨d, o, hbd_p, hd, ho⟩ := meanSquareRootsFast_sound hGRH hrLo_wf hrHi_wf
        hrLo32 hrLe (by linarith) hspan_r ((mp / 8) % 8)
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hr0_le, SwSci18.memUpper_to_sciHi ho hrh_le⟩
  -- Part RS (smooth)
  · intro hsm
    simp only [hsm, Bool.not_true, Bool.false_eq_true, Bool.true_or, ↓reduceIte,
      Bool.and_eq_true] at hsmooth_ok hsm32_b
    rcases hsmooth_ok with ⟨⟨⟨_, _⟩, hrs0_le⟩, hrs1_le⟩
    have hfirstS_wf : (sp.rLo.sub sp.midRamp).WF := RatQ.sub_wf _ _
    have hfirstS_val : (sp.rLo.sub sp.midRamp).val = sp.rLo.val - sp.midRamp.val :=
      RatQ.sub_val hrLo_wf hmr_wf
    have hfirstS32 : (32 / 10 : ℝ) ≤ (sp.rLo.sub sp.midRamp).val := by
      simpa [ratQ_32_10_val] using (RatQ.le_iff ratQ_32_10_wf hfirstS_wf).mp hsm32_b
    by_cases htr_pos : sp.trans.isPos = true
    · simp only [htr_pos, ↓reduceIte] at hrs0_le hrs1_le htrLo_b ⊢
      have htr_lo : (1 / 1000000 : ℝ) ≤ sp.trans.val := by
        simpa [ratQ_1e6_val] using (RatQ.le_iff ratQ_1e6_wf htr_wf).mp htrLo_b
      have hspan_rs : sp.rHi.val + sp.trans.val - (sp.rLo.sub sp.midRamp).val ≤ 1024 := by
        rw [hfirstS_val]; have := le_max_left sp.trans.val sp.midRamp.val; linarith
      obtain ⟨d, o, hbd_p, hd, ho⟩ := evalPairFast_sound hGRH hfirstS_wf hrHi_wf htr_wf
        hfirstS32 (by rw [hfirstS_val]; linarith) hrHi3k htr_lo htr100 hspan_rs (mp / 64)
      rw [hfirstS_val] at hbd_p
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hrs0_le, SwSci18.memUpper_to_sciHi ho hrs1_le⟩
    · simp only [Bool.eq_false_iff.mpr htr_pos, Bool.false_eq_true, ↓reduceIte] at hrs0_le hrs1_le ⊢
      have hlastS_wf : (sp.rHi.add sp.midRamp).WF := RatQ.add_wf _ _
      have hlastS_val : (sp.rHi.add sp.midRamp).val = sp.rHi.val + sp.midRamp.val :=
        RatQ.add_val hrHi_wf hmr_wf
      have hspan_rs : (sp.rHi.add sp.midRamp).val - (sp.rLo.sub sp.midRamp).val ≤ 1024 := by
        rw [hfirstS_val, hlastS_val]; have := le_max_right sp.trans.val sp.midRamp.val; linarith
      obtain ⟨d, o, hbd_p, hd, ho⟩ := meanSquareRootsFast_sound hGRH hfirstS_wf hlastS_wf
        hfirstS32 (by rw [hfirstS_val, hlastS_val]; linarith) (by rw [hlastS_val]; linarith)
        hspan_rs (mp / 64)
      rw [hfirstS_val, hlastS_val] at hbd_p
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd hrs0_le, SwSci18.memUpper_to_sciHi ho hrs1_le⟩
  -- Part Strips
  · intro hst
    simp only [hst, Bool.not_true, Bool.false_eq_true, Bool.or_true, ↓reduceIte,
      Bool.and_eq_true] at hstrips_ok hsm32_b
    have hfirstS32 : (32 / 10 : ℝ) ≤ (sp.rLo.sub sp.midRamp).val := by
      simpa [ratQ_32_10_val] using (RatQ.le_iff ratQ_32_10_wf (RatQ.sub_wf _ _)).mp hsm32_b
    have hstr := stripRootsSci18_sound hGRH hrLo_wf hrHi_wf hmr_wf
      hmr_ge0 hmr100 hfirstS32 hrLe hrHi3k (trans := sp.trans)
    rcases hstrips_ok with ⟨he0_le, he1_le⟩
    generalize stripRootsSci18 sp.rLo sp.rHi sp.trans sp.midRamp = ep at hstr he0_le he1_le
    rcases ep with ⟨e0, e1⟩
    dsimp only at hstr he0_le he1_le
    by_cases htr_pos : sp.trans.isPos = true
    · simp only [htr_pos, ↓reduceIte] at hstr ⊢
      obtain ⟨d, o, hbd_p, hd, ho⟩ := hstr
      exact ⟨d, o, hbd_p, SwSci18.memUpper_to_sciHi hd he0_le, SwSci18.memUpper_to_sciHi ho he1_le⟩
    · simp only [Bool.eq_false_iff.mpr htr_pos, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
      obtain ⟨d1, o1, d2, o2, hbd1, hbd2, hd, ho⟩ := hstr
      exact ⟨d1, o1, d2, o2, hbd1, hbd2,
        SwSci18.memUpper_to_sciHi hd he0_le, SwSci18.memUpper_to_sciHi ho he1_le⟩

/-- **Master `QrTab` Soundness Export (`qrTreeOfChunk_valid`)**:
    Certifies every entry of `chunkQrTabOf k` (`1 ≤ k ≤ 18`) under GRH. -/
theorem qrTreeOfChunk_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {k idx : ℕ} {sp : QrCertSpec} {mp : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 18)
    (hget : (qrTreeOfChunk k).get idx = some (sp, mp)) :
    ∃ qr, (chunkQrTabOf k).get idx = some qr ∧
      (∃ q0 qh,
        PrimeL2Bounds (qrOddPrimes sp.qLo.toReal sp.qHi.toReal)
          (if sp.trans.isPos && sp.qLo == sp.rLo then taperedWeight sp.rHi.toReal sp.trans.toReal
           else fun _ => 1) q0 qh ∧
        SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh) ∧
      (∃ r0 rh,
        PrimeL2Bounds
          (qrOddPrimes sp.rLo.toReal (if sp.trans.isPos then sp.rHi.toReal + sp.trans.toReal else sp.rHi.toReal))
          (if sp.trans.isPos then taperedWeight sp.rHi.toReal sp.trans.toReal else fun _ => 1) r0 rh ∧
        SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh) ∧
      (sp.checkSmooth = true →
        ∃ rs0 rs1,
          PrimeL2Bounds
            (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal)
              (if sp.trans.isPos then sp.rHi.toReal + sp.trans.toReal else sp.rHi.toReal + sp.midRamp.toReal))
            (if sp.trans.isPos then taperedWeight sp.rHi.toReal sp.trans.toReal else fun _ => 1) rs0 rs1 ∧
          SciHi.MemUpper rs0 qr.rs0 ∧ SciHi.MemUpper rs1 qr.rs1) ∧
      (sp.checkStrips = true →
        if sp.trans.isPos then
          ∃ e0 e1,
            PrimeL2Bounds (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal) sp.rLo.toReal)
              (fun _ => 1) e0 e1 ∧
            SciHi.MemUpper e0 qr.e0 ∧ SciHi.MemUpper e1 qr.e1
        else
          ∃ d1 o1 d2 o2,
            PrimeL2Bounds (qrOddPrimes (sp.rLo.toReal - sp.midRamp.toReal) sp.rLo.toReal)
              (fun _ => 1) d1 o1 ∧
            PrimeL2Bounds (qrOddPrimes sp.rHi.toReal (sp.rHi.toReal + sp.midRamp.toReal))
              (fun _ => 1) d2 o2 ∧
            SciHi.MemUpper (d1 + d2) qr.e0 ∧ SciHi.MemUpper (o1 + o2) qr.e1) := by
  obtain ⟨qr, hqr, hbd, hok⟩ := qrTreeOfChunk_get_ok_bounded hk1 hk2 hget
  exact ⟨qr, hqr, checkQrEntryFast_sound hGRH hbd hok⟩

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
