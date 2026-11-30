import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace Conjectures.Cuts.Taskd0d068c7_aux

open Finset Filter MeasureTheory
open scoped BigOperators Topology

/-! ### Section 1: Almost-all Goldbach lower bound -/

section GoldbachLower

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.BulkCircle
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

private def goldReps (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))

private noncomputable def lowHoles (x : ℕ) : Finset ℕ :=
  (target x).filter (fun n => rep x n ≤ (length x : ℝ) / 576)

private lemma fourier_mode_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private lemma integral_sq_phase_eq (w : ℕ → ℝ) (n Y : ℕ) :
    (∫ t in (0 : ℝ)..1,
        (∑ k ∈ Finset.range (Y + 1), (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 *
          phase (-(n : ℝ) * t)) =
      ((∑ k ∈ Finset.range (Y + 1), ∑ j ∈ Finset.range (Y + 1),
          if k + j = n then w k * w j else 0 : ℝ) : ℂ) := by
  let I := Finset.range (Y + 1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by
    dsimp [term, phase]
    fun_prop
  have hpoint (t : ℝ) :
      (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(n : ℝ) * t) =
        ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  change (∫ t in (0 : ℝ)..1,
      (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(n : ℝ) * t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode_int]
  by_cases heq : k + j = n
  · have hzeq : (k : ℤ) + j - n = 0 := by omega
    simp only [heq, hzeq, ↓reduceIte, mul_one, Complex.ofReal_mul]
  · have hzne : (k : ℤ) + j - n ≠ 0 := by omega
    simp only [heq, hzne, ↓reduceIte, mul_zero, Complex.ofReal_zero]

private lemma masked_pairs_le_rep {L D x n : ℕ}
    (win : ∀ k : ℕ, L < k → k ≤ L + D + 1 → k ∈ band x) :
    (∑ k ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (x + 1),
        if k + j = n then ww L D k * ww L D j else 0) ≤ rep x n := by
  have hinner (k : ℕ) :
      (∑ j ∈ Finset.range (x + 1), if k + j = n then ww L D k * ww L D j else 0) ≤
        if k ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n) then
          primeWeight k * primeWeight (n - k)
        else 0 := by
    by_cases hk : L < k ∧ k ≤ L + D + 1
    · by_cases hkn : k ≤ n ∧ L < n - k ∧ n - k ≤ L + D + 1
      · have hmem : k ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n) :=
          mem_filter.mpr ⟨win k hk.1 hk.2, win (n - k) hkn.2.1 hkn.2.2, hkn.1⟩
        rw [ite_eq_left hmem]
        have hnk_lt : n - k ∈ Finset.range (x + 1) :=
          (mem_filter.mp (win (n - k) hkn.2.1 hkn.2.2)).1
        rw [Finset.sum_eq_single (n - k)]
        · have heq : k + (n - k) = n := by omega
          rw [ite_eq_left heq, ww, ite_eq_left hk, ww, ite_eq_left ⟨hkn.2.1, hkn.2.2⟩]
        · intro j _ hjne
          rw [ite_eq_right (by omega)]
        · intro hnot
          exact False.elim (hnot hnk_lt)
      · have hzero : ∀ j ∈ Finset.range (x + 1),
            (if k + j = n then ww L D k * ww L D j else 0) = 0 := by
          intro j _
          split_ifs with heq
          · have hj : j = n - k := by omega
            have hnotj : ¬ (L < j ∧ j ≤ L + D + 1) := by
              intro h
              exact hkn ⟨by omega, hj ▸ h.1, hj ▸ h.2⟩
            simp [ww, hnotj]
          · rfl
        rw [Finset.sum_eq_zero hzero]
        split_ifs
        · exact mul_nonneg (pw_nonneg _) (pw_nonneg _)
        · exact le_rfl
    · have hzero : ∀ j ∈ Finset.range (x + 1),
          (if k + j = n then ww L D k * ww L D j else 0) = 0 := by
        intro j _
        split_ifs
        · simp [ww, hk]
        · rfl
      rw [Finset.sum_eq_zero hzero]
      split_ifs
      · exact mul_nonneg (pw_nonneg _) (pw_nonneg _)
      · exact le_rfl
  calc
    (∑ k ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (x + 1),
        if k + j = n then ww L D k * ww L D j else 0)
      ≤ ∑ k ∈ Finset.range (x + 1),
          if k ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n) then
            primeWeight k * primeWeight (n - k)
          else 0 := Finset.sum_le_sum fun k _ => hinner k
    _ = ∑ k ∈ (Finset.range (x + 1)).filter
          (fun k => k ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n)),
          primeWeight k * primeWeight (n - k) := by
        rw [Finset.sum_filter]
    _ = rep x n := by
        unfold rep
        congr 1
        ext k
        simp only [mem_filter, band]
        tauto

private lemma low_masked_count {x L D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L + D + 1 ≤ x) (hD_eq : D = length x)
    (win : ∀ k : ℕ, L < k → k ≤ L + D + 1 → k ∈ band x)
    (hA : MeasurableSet A) (hT : 0 ≤ T)
    (hmajor : ∀ n ∈ (Ico (M - H) M) ∩ lowHoles x,
      (D : ℝ) / 288 ≤ (∫ t in (0 : ℝ)..1, A.indicator (integrand L D n) t).re)
    (hminor : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A → ‖S L D t‖ ≤ T) :
    (((Ico (M - H) M) ∩ lowHoles x).card : ℝ) * ((D : ℝ) / 576) ^ 2 ≤
      T ^ 2 * (((x : ℝ) + 1) * (Real.log x) ^ 2) := by
  let Tset := (Ico (M - H) M) ∩ lowHoles x
  let minor (n : ℕ) := ∫ t in (0 : ℝ)..1, Aᶜ.indicator (integrand L D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n ∈ Tset) : ((D : ℝ) / 576) ^ 2 ≤ ‖minor n‖ ^ 2 := by
    have hnlow : rep x n ≤ (D : ℝ) / 576 := by
      rw [hD_eq]
      exact (mem_filter.mp (mem_inter.mp hn).2).2
    have hfull : (∫ t in (0 : ℝ)..1, integrand L D n t) =
        ((∑ k ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (x + 1),
            if k + j = n then ww L D k * ww L D j else 0 : ℝ) : ℂ) := by
      unfold integrand
      simp_rw [as_mask _ _ _ hux]
      exact integral_sq_phase_eq (ww L D) n x
    have hcont : Continuous (integrand L D n) := by
      unfold integrand S primeSum phase
      fun_prop
    have hsplit := (WindowBessel.ExceptionalCoefficients.indicator_integral_split hA
      (hcont.intervalIntegrable 0 1)).trans hfull
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re, Complex.ofReal_re] at hRe
    change (∫ t in (0 : ℝ)..1, A.indicator (integrand L D n) t).re + (minor n).re = _ at hRe
    have hle := masked_pairs_le_rep win (n := n)
    have hmaj := hmajor n hn
    have hnorm := (abs_le.mp (Complex.abs_re_le_norm (minor n))).1
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmaj, hRe, hle, hnlow, hnorm]
  have hmoment : (∑ n ∈ range M, ‖minor n‖ ^ 2) ≤ T ^ 2 * ∑ k ∈ range (x + 1), (ww L D k) ^ 2 := by
    unfold minor integrand
    simp_rw [as_mask _ _ _ hux] at hminor ⊢
    exact WindowBessel.minorFourthMoment x M (ww L D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D : ℝ) / 576) ^ 2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖ ^ 2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))

private lemma low_window_geometry {e x M : ℕ} (hx : 100 ≤ x) (hsmall : 100 * block e x ≤ x)
    (hJ : ((Ico (M - block e x) M) ∩ lowHoles x).Nonempty) :
    0 < start x M ∧ start x M + length x + 1 ≤ x ∧ x ≤ 4 * start x M ∧
    (∀ k : ℕ, start x M < k → k ≤ start x M + length x + 1 → k ∈ band x) ∧
    ∀ n ∈ (Ico (M - block e x) M) ∩ lowHoles x, ∃ m : ℕ, n = m + 2 * (start x M + 1) ∧
      m ≤ length x ∧ length x - m ≤ block e x + 1 := by
  obtain ⟨v, hv⟩ := hJ
  obtain ⟨hi, hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start, length] at *
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro k h1 h2
    simp only [band, mem_filter, mem_range]
    omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n - 2 * ((M - x / 32 + 1) / 2 - 1 + 1), ?_, ?_, ?_⟩ <;> omega

private lemma low_count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1 ≤ x) (hl : 0 < l)
    (hy : 0 ≤ y) (hd : x ≤ 64 * d)
    (h : y * (d / 576) ^ 2 ≤ (c * x / l ^ (e + 10)) ^ 2 * ((x + 1) * l ^ 2)) :
    y ≤ (2 * 36864 ^ 2 * c ^ 2) * x / l ^ (2 * e + 18) := by
  have hp : y * (x / 36864) ^ 2 ≤ (c * x / l ^ (e + 10)) ^ 2 * ((x + 1) * l ^ 2) :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : x / 36864 ≤ d / 576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x + 1 ≤ 2 * x)
    (by positivity : 0 ≤ (36864 : ℝ) ^ 2 * c ^ 2)
  have hL : (l ^ (e + 10)) ^ 2 = l ^ (2 * e + 18) * l ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0 : ℝ) < l ^ 2 := by positivity
  have h6 : y * l ^ (2 * e + 18) ≤ 36864 ^ 2 * c ^ 2 * (x + 1) := by
    have h5 : y * l ^ (2 * e + 18) * l ^ 2 ≤ 36864 ^ 2 * c ^ 2 * (x + 1) * l ^ 2 := by
      calc y * l ^ (2 * e + 18) * l ^ 2 = y * (l ^ (2 * e + 18) * l ^ 2) := by ring
        _ ≤ 36864 ^ 2 * c ^ 2 * (x + 1) * l ^ 2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

private noncomputable def lowBoundC (e : ℕ) : ℝ := 2 * 36864 ^ 2 * ((2 : ℝ) ^ (e + 11)) ^ 2

private lemma low_fixed_block (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      (((Ico (M - block e x) M) ∩ lowHoles x).card : ℝ) ≤
        lowBoundC e * x / (Real.log x) ^ (2 * e + 18) := by
  filter_upwards [eventually_grid e, eventually_major (2 * e + 36) (by omega), minor_window e,
    eventually_ge_atTop (100 : ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M - block e x) M) ∩ lowHoles x
  by_cases hT : T.Nonempty
  · obtain ⟨hH, hHx, hsmall, hnum, hxD, hsep, hshort⟩ := grid_bounds e x hgrid
    let L := start x M
    let D := length x
    let Q := cut e x
    obtain ⟨hl, hux, hxL, win, freq⟩ := low_window_geometry hx100 hsmall hT
    have hD : 0 < D := by omega
    have hDL : D ≤ L := by dsimp [D, length, L] at *; omega
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n ∈ T) :
        (D : ℝ) / 288 ≤ (∫ t in (0 : ℝ)..1, A.indicator (integrand L D n) t).re := by
      obtain ⟨m, heq, hmd, hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D : ℝ) ≤ (block e x : ℝ) + 1 + m := by
        exact_mod_cast (show D ≤ block e x + 1 + m by omega)
      apply hmaj L D n m hxD hl hux heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D : ℝ) - m ≤ block e x + 1)
        (by positivity)).trans hshort
    have hm := low_masked_count (A := A) hux rfl win (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0 ≤ (2 : ℝ) ^ (e + 11) * x / (Real.log x) ^ (e + 10)) hmajor
      (hmin L D hxL hD hDL hux)
    exact low_count_algebra e x D _ _ _ hxR hlog (Nat.cast_nonneg _) (by exact_mod_cast hxD) hm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card : ℝ) ≤ _
    rw [he]
    simp only [card_empty, Nat.cast_zero]
    have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    refine div_nonneg (mul_nonneg (by unfold lowBoundC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

private lemma low_band_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((lowHoles x).card : ℝ) * (Real.log x) ^ e ≤ C * x := by
  refine ⟨3000000 * 4 ^ (e + 18) * lowBoundC e, by unfold lowBoundC; positivity, ?_⟩
  filter_upwards [low_fixed_block e, eventually_grid e, eventually_ge_atTop (100 : ℕ)] with x hm hg hx100
  obtain ⟨hH, hHx, _, hnum, _, _, _⟩ := grid_bounds e x hg
  have hI : (Ico x (2 * x)).filter (fun n => n ∈ lowHoles x) = lowHoles x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn
      have hg' := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hn⟩
  have short (M : ℕ) :
      (Ico (M - block e x) M).filter (fun n => n ∈ lowHoles x) =
        (Ico (M - block e x) M) ∩ lowHoles x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n ∈ lowHoles x) hH hHx
    (lowBoundC e * x / (Real.log x) ^ (2 * e + 18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hfactor : ((x / block e x + 1 : ℕ) : ℝ) ≤ (3000000 * 4 ^ (e + 18)) * (Real.log x) ^ (e + 18) := by
    have hnum' : ((x / block e x + 1 : ℕ) : ℝ) ≤ 3000000 * (root e x : ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e + 18) (by omega : 2 ≤ x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x) ^ (2 * e + 18) = (Real.log x) ^ e * (Real.log x) ^ (e + 18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((lowHoles x).card : ℝ) * (Real.log x) ^ e * (Real.log x) ^ (e + 18) ≤
      (3000000 * 4 ^ (e + 18) * lowBoundC e) * x * (Real.log x) ^ (e + 18) := by
    calc ((lowHoles x).card : ℝ) * (Real.log x) ^ e * (Real.log x) ^ (e + 18)
        = ((lowHoles x).card : ℝ) * (Real.log x) ^ (2 * e + 18) := by rw [hsplit]; ring
      _ ≤ (((x / block e x + 1 : ℕ) : ℝ) * (lowBoundC e * x / (Real.log x) ^ (2 * e + 18))) *
            (Real.log x) ^ (2 * e + 18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x / block e x + 1 : ℕ) : ℝ) * (lowBoundC e * x) := by
          have hne : (Real.log x) ^ (2 * e + 18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000 * 4 ^ (e + 18)) * (Real.log x) ^ (e + 18)) * (lowBoundC e * x) :=
          mul_le_mul_of_nonneg_right hfactor (by unfold lowBoundC; positivity)
      _ = (3000000 * 4 ^ (e + 18) * lowBoundC e) * x * (Real.log x) ^ (e + 18) := by ring
  exact le_of_mul_le_mul_right key (pow_pos hlog _)

private lemma rep_le_goldReps_mul_log_sq {x n X : ℕ} (hnX : n ≤ X) (hX : 1 ≤ X) :
    rep x n ≤ ((goldReps n).card : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  unfold rep
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hsub : (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n) ⊆
      (Finset.range (n + 1)) := by
    intro p hp
    exact mem_range.mpr (by have := (mem_filter.mp hp).2.2; omega)
  calc
    (∑ p ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n),
        primeWeight p * primeWeight (n - p))
      ≤ ∑ p ∈ (band x).filter (fun p => n - p ∈ band x ∧ p ≤ n),
          if p ∈ goldReps n then (Real.log (X : ℝ)) ^ 2 else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpn : p ≤ n := (mem_filter.mp hp).2.2
        by_cases hpr : Nat.Prime p ∧ Nat.Prime (n - p)
        · have hmem : p ∈ goldReps n :=
            mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
          rw [ite_eq_left hmem, primeWeight, ite_eq_left hpr.1, primeWeight, ite_eq_left hpr.2, sq]
          have h1 : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hpr.1.pos) (by exact_mod_cast hpn.trans hnX)
          have h2 : Real.log ((n - p : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hpr.2.pos)
              (by exact_mod_cast (Nat.sub_le n p).trans hnX)
          exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hpr.2.one_le)) hlogX
        · have hnot : p ∉ goldReps n := by
            intro hm
            exact hpr (mem_filter.mp hm).2
          rw [ite_eq_right hnot]
          by_cases hp1 : Nat.Prime p
          · have hp2 : ¬ Nat.Prime (n - p) := fun h2 => hpr ⟨hp1, h2⟩
            simp [primeWeight, hp2]
          · simp [primeWeight, hp1]
    _ = ∑ p ∈ ((band x).filter (fun p => n - p ∈ band x ∧ p ≤ n)).filter (fun p => p ∈ goldReps n),
          (Real.log (X : ℝ)) ^ 2 := by
        rw [← Finset.sum_filter]
    _ ≤ ∑ _p ∈ goldReps n, (Real.log (X : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
          (fun _ _ _ => sq_nonneg _)
    _ = ((goldReps n).card : ℝ) * (Real.log (X : ℝ)) ^ 2 := by simp

private noncomputable def goldExc (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 2) X).filter (fun n => Even n ∧
    ((goldReps n).card : ℝ) * (Real.log (X : ℝ)) ^ 2 < (X : ℝ) / 100000)

private lemma almost_all_goldbach_lower (A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      ((goldExc X).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 12 := by
  obtain ⟨C, hC, hband⟩ := low_band_bound (A + 1)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hband
  have hlog_tend : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := hlog_tend.eventually_ge_atTop (max 4 (120 * 2 ^ (A + 1) * C))
  filter_upwards [eventually_ge_atTop (max 2000 (4 * N0 + 100)), hlim] with X hX hlogBig
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX
  have hXN0 : 4 * N0 + 100 ≤ X := (le_max_right _ _).trans hX
  let x1 := 4 * X / 5 + 1
  let x2 := 7 * X / 10
  let x3 := 61 * X / 100
  let x4 := 53 * X / 100
  let x5 := 46 * X / 100
  have hsub : goldExc X ⊆ lowHoles x1 ∪ (lowHoles x2 ∪ (lowHoles x3 ∪ (lowHoles x4 ∪ lowHoles x5))) := by
    intro n hn
    obtain ⟨hnI, heven, hsmall⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
    have hmem_of (x : ℕ) (hx_ge : 40 * X ≤ 100 * x) (ht : n ∈ target x) : n ∈ lowHoles x := by
      refine mem_filter.mpr ⟨ht, ?_⟩
      have hrep := rep_le_goldReps_mul_log_sq (x := x) hnhi (by omega)
      have hlen : (X : ℝ) / 100000 ≤ (length x : ℝ) / 576 := by
        have hnat : 576 * X ≤ 100000 * length x := by
          dsimp [length]
          omega
        have hnatR : (576 : ℝ) * (X : ℝ) ≤ (100000 : ℝ) * (length x : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    by_cases h1 : 13 * x1 ≤ 12 * n
    · exact mem_union_left _ (hmem_of x1 (by dsimp [x1]; omega)
        (mem_filter.mpr ⟨mem_range.mpr (by dsimp [x1]; omega), heven, h1, by dsimp [x1]; omega⟩))
    · refine mem_union_right _ ?_
      by_cases h2 : 13 * x2 ≤ 12 * n
      · exact mem_union_left _ (hmem_of x2 (by dsimp [x2]; omega)
          (mem_filter.mpr ⟨mem_range.mpr (by dsimp [x2]; omega), heven, h2, by dsimp [x1, x2]; omega⟩))
      · refine mem_union_right _ ?_
        by_cases h3 : 13 * x3 ≤ 12 * n
        · exact mem_union_left _ (hmem_of x3 (by dsimp [x3]; omega)
            (mem_filter.mpr ⟨mem_range.mpr (by dsimp [x3]; omega), heven, h3, by dsimp [x2, x3]; omega⟩))
        · refine mem_union_right _ ?_
          by_cases h4 : 13 * x4 ≤ 12 * n
          · exact mem_union_left _ (hmem_of x4 (by dsimp [x4]; omega)
              (mem_filter.mpr ⟨mem_range.mpr (by dsimp [x4]; omega), heven, h4, by dsimp [x3, x4]; omega⟩))
          · exact mem_union_right _ (hmem_of x5 (by dsimp [x5]; omega)
              (mem_filter.mpr ⟨mem_range.mpr (by dsimp [x5]; omega), heven,
                by dsimp [x5]; omega, by dsimp [x4, x5]; omega⟩))
  have hlogX4 : 4 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogBig
  have hlogXbig : 120 * 2 ^ (A + 1) * C ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogBig
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hscale (x : ℕ) (hlo : X ≤ 3 * x) (hhi : x ≤ X) :
      ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 60 := by
    have hxN0 : N0 ≤ x := by omega
    have hbx := hN0 x hxN0
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hlog_cmp : Real.log (X : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      have hXle : (X : ℝ) ≤ (3 : ℝ) * (x : ℝ) := by exact_mod_cast hlo
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
        have hlt : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt
      have h1 : Real.log (X : ℝ) ≤ Real.log ((3 : ℝ) * (x : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hXle
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      linarith
    have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
    have hpow : (Real.log (X : ℝ)) ^ (A + 1) ≤ 2 ^ (A + 1) * (Real.log (x : ℝ)) ^ (A + 1) := by
      have := pow_le_pow_left₀ hlogXpos.le hlog_cmp (A + 1)
      simpa [mul_pow] using this
    have h1 : ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤
        2 ^ (A + 1) * C * (X : ℝ) := by
      calc ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)
          ≤ ((lowHoles x).card : ℝ) * (2 ^ (A + 1) * (Real.log (x : ℝ)) ^ (A + 1)) :=
            mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = 2 ^ (A + 1) * (((lowHoles x).card : ℝ) * (Real.log (x : ℝ)) ^ (A + 1)) := by ring
        _ ≤ 2 ^ (A + 1) * (C * (x : ℝ)) :=
            mul_le_mul_of_nonneg_left hbx (by positivity)
        _ ≤ 2 ^ (A + 1) * (C * (X : ℝ)) := by
            have hle : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhi
            have : C * (x : ℝ) ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_left hle hC.le
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 ^ (A + 1) * C * (X : ℝ) := by ring
    have hstep : ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) ≤
        ((X : ℝ) / 60) * Real.log (X : ℝ) := by
      have hmul : 2 ^ (A + 1) * C * (X : ℝ) ≤ ((X : ℝ) / 60) * Real.log (X : ℝ) := by
        have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
        have h1' := mul_le_mul_of_nonneg_right hlogXbig hXnn
        rw [mul_comm (Real.log (X : ℝ)) (X : ℝ)] at h1'
        have hassoc : 120 * 2 ^ (A + 1) * C * (X : ℝ) = 120 * (2 ^ (A + 1) * C * (X : ℝ)) := by ring
        rw [hassoc] at h1'
        have hpos_term : 0 ≤ 2 ^ (A + 1) * C * (X : ℝ) := by positivity
        rw [div_mul_eq_mul_div]
        linarith
      calc ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ)
          = ((lowHoles x).card : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (A + 1) * C * (X : ℝ) := h1
        _ ≤ ((X : ℝ) / 60) * Real.log (X : ℝ) := hmul
    exact le_of_mul_le_mul_right hstep hlogXpos
  have hcard_le : ((goldExc X).card : ℝ) ≤
      ((lowHoles x1).card : ℝ) + ((lowHoles x2).card : ℝ) +
      ((lowHoles x3).card : ℝ) + ((lowHoles x4).card : ℝ) + ((lowHoles x5).card : ℝ) := by
    have hnat : (goldExc X).card ≤
        (lowHoles x1).card + (lowHoles x2).card + (lowHoles x3).card +
        (lowHoles x4).card + (lowHoles x5).card := by
      calc (goldExc X).card
          ≤ (lowHoles x1 ∪ (lowHoles x2 ∪ (lowHoles x3 ∪ (lowHoles x4 ∪ lowHoles x5)))).card :=
            Finset.card_le_card hsub
        _ ≤ (lowHoles x1).card + (lowHoles x2 ∪ (lowHoles x3 ∪ (lowHoles x4 ∪ lowHoles x5))).card :=
            Finset.card_union_le _ _
        _ ≤ (lowHoles x1).card + ((lowHoles x2).card + (lowHoles x3 ∪ (lowHoles x4 ∪ lowHoles x5)).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ (lowHoles x1).card + ((lowHoles x2).card + ((lowHoles x3).card + (lowHoles x4 ∪ lowHoles x5).card)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ ≤ (lowHoles x1).card + ((lowHoles x2).card + ((lowHoles x3).card + ((lowHoles x4).card + (lowHoles x5).card))) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _) _
        _ = _ := by omega
    exact_mod_cast hnat
  have hs1 := hscale x1 (by dsimp [x1]; omega) (by dsimp [x1]; omega)
  have hs2 := hscale x2 (by dsimp [x2]; omega) (by dsimp [x2]; omega)
  have hs3 := hscale x3 (by dsimp [x3]; omega) (by dsimp [x3]; omega)
  have hs4 := hscale x4 (by dsimp [x4]; omega) (by dsimp [x4]; omega)
  have hs5 := hscale x5 (by dsimp [x5]; omega) (by dsimp [x5]; omega)
  have hmul := mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hlogXpos.le A)
  linarith

end GoldbachLower

/-! ### Section 2: PNT and Mertens interval and Euler product bounds -/

section MertensBounds

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps

private lemma theta_err_polylog :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ t : ℝ, x0 ≤ t →
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
          C * t / (Real.log t) ^ 2 := by
  obtain ⟨M, hM, x1, hx1, hSW⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  have hlog2 : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (2 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    eventually_log_rpow_le_rpow 2 (by norm_num)
  have hlog3 : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (3 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    eventually_log_rpow_le_rpow 3 (by norm_num)
  have hpow : ∀ᶠ t : ℝ in atTop, (4 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 4
  have hlog_ge : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ Real.log t :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp (hlog2.and (hlog3.and (hpow.and hlog_ge)))
  refine ⟨M + 1, by linarith, max 4 (max x1 x2), le_max_left _ _, ?_⟩
  intro t ht
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht
  have htx1 : x1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htx2 : x2 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  obtain ⟨hl2, hl3, hp4, hlg1⟩ := hx2 t htx2
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := by linarith
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    change (1 : DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  have h1le : ((1 : ℕ) : ℝ) ≤ (Real.log t) ^ (1 : ℝ) := by
    simpa using hlg1
  have hsw := hSW t htx1 1 (by decide) h1le (1 : DirichletCharacter ℂ 1) hprim
  have hpre : primeCharacterPrefix t (1 : DirichletCharacter ℂ 1) =
      ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    unfold primeCharacterPrefix
    have hIcc : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ :=
      (Finset.Icc_succ_left_eq_Ioc 0 ⌊t⌋₊).symm
    rw [hIcc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have hone : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit ((n : ZMod 1)) := by
        rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]
        exact isUnit_one
      exact MulChar.one_apply hu
    rw [hone, one_mul]
  have herr : primeCharacterError t (1 : DirichletCharacter ℂ 1) =
      (((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t : ℝ) : ℂ) := by
    unfold primeCharacterError
    rw [hpre, ite_eq_left rfl]
    push_cast
    rfl
  rw [herr, Complex.norm_real, Real.norm_eq_abs] at hsw
  have hsw' : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| ≤
      M * t / (Real.log t) ^ 2 := by
    refine hsw.trans_eq ?_
    rw [Real.rpow_neg hlogpos.le, show (Real.log t) ^ (2 : ℝ) = (Real.log t) ^ 2 by
      exact_mod_cast Real.rpow_natCast (Real.log t) 2, div_eq_mul_inv, mul_assoc]
  have hpt := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
  dsimp only at hpt
  have hlog4_le : Real.log 4 ≤ 2 := by
    have hlt : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt
  have hpt_small : Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤
      t / (Real.log t) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogpos 2)]
    have h1 : Real.log 4 * Real.sqrt t * (Real.log t) ^ 2 ≤ t / 2 := by
      have hsq : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
      rw [hsq]
      have hl2' : (Real.log t) ^ 2 ≤ t ^ (1 / 4 : ℝ) := by
        simpa [Real.rpow_natCast] using hl2
      have hmul : Real.log 4 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 ≤
          2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := by
        have hstep1 : Real.log 4 * t ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog4_le (Real.rpow_nonneg htpos.le _)
        exact mul_le_mul hstep1 hl2' (sq_nonneg _) (by positivity)
      have hcomb : 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 ≤ t := by
        have h4 : 4 * t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg htpos.le _)
        have hsum1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add htpos]; norm_num
        have hsum2 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by
          rw [← Real.rpow_add htpos]; norm_num
        rw [hsum2] at h4
        linarith [show 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 = 4 * t ^ (3 / 4 : ℝ) by
          rw [← hsum1]; ring]
      linarith
    have h2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t * (Real.log t) ^ 2 ≤ t / 2 := by
      have hl3' : (Real.log t) ^ 3 ≤ t ^ (1 / 4 : ℝ) := by
        simpa [Real.rpow_natCast] using hl3
      have hcube : Real.log t * (Real.log t) ^ 2 = (Real.log t) ^ 3 := by ring
      have hle1 : 2 * t ^ (1 / 3 : ℝ) * Real.log t * (Real.log t) ^ 2 ≤
          2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := by
        rw [mul_assoc (2 * t ^ (1 / 3 : ℝ)), hcube]
        have h13 : t ^ (1 / 3 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h13 (by norm_num)) hl3'
          (pow_nonneg hlogpos.le 3) (by positivity)
      have hcomb : 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 ≤ t := by
        have h4 : 4 * t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg htpos.le _)
        have hsum1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add htpos]; norm_num
        have hsum2 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by
          rw [← Real.rpow_add htpos]; norm_num
        rw [hsum2] at h4
        linarith [show 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 = 4 * t ^ (3 / 4 : ℝ) by
          rw [← hsum1]; ring]
      linarith
    linarith
  have hsub : |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| +
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))| := by
    have heq : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t =
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t) -
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))) := by ring
    rw [heq]
    exact abs_sub _ _
  have habs_pt : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))| ≤ t / (Real.log t) ^ 2 := by
    rw [abs_of_nonneg hpt.1]
    exact hpt.2.trans hpt_small
  have hsum_add : M * t / (Real.log t) ^ 2 + t / (Real.log t) ^ 2 =
      (M + 1) * t / (Real.log t) ^ 2 := by ring
  linarith

private lemma mertens_Ioc_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ a b : ℝ, x0 ≤ a → a ≤ b →
        |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C / (Real.log a) ^ 2 := by
  obtain ⟨Cθ, hCθ, x0, hx0, hθ⟩ := theta_err_polylog
  refine ⟨3 * Cθ, by positivity, x0, hx0, ?_⟩
  intro a b ha hab
  let E : ℝ → ℝ := fun t => Cθ * t / (Real.log t) ^ 2
  have hContE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    have ht4 : 4 ≤ t := hx0.trans (ha.trans ht.1)
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact (ContinuousAt.div (continuousAt_const.mul continuousAt_id)
      ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlog0)).continuousWithinAt
  have hbridge := Conjectures.Goldbach.MertensAbelBridge a b E (by linarith) hab hContE
    (fun t ht => hθ t (ha.trans ht.1))
  have ha4 : 4 ≤ a := hx0.trans ha
  have hb4 : 4 ≤ b := ha4.trans hab
  have hlog_ge_one (t : ℝ) (ht : 4 ≤ t) : 1 ≤ Real.log t := by
    have hlt : Real.exp 1 ≤ 4 := by
      have h := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hlt.trans ht)
  have hloga : 1 ≤ Real.log a := hlog_ge_one a ha4
  have hlogb : 1 ≤ Real.log b := hlog_ge_one b hb4
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hEnd1 : E b / (b * Real.log b) ≤ Cθ / (Real.log a) ^ 2 := by
    dsimp [E]
    have hbpos : 0 < b := by linarith
    have h1 : Cθ * b / (Real.log b) ^ 2 / (b * Real.log b) = Cθ / (Real.log b) ^ 3 := by
      field_simp [hbpos.ne', (show Real.log b ≠ 0 by linarith)]
    rw [h1]
    have hpow : (Real.log a) ^ 2 ≤ (Real.log b) ^ 3 := by
      have h2 : (Real.log a) ^ 2 ≤ (Real.log b) ^ 2 := pow_le_pow_left₀ (by linarith) hlogab 2
      have h3 : (Real.log b) ^ 2 ≤ (Real.log b) ^ 3 := by
        nlinarith
      exact h2.trans h3
    exact div_le_div_of_nonneg_left hCθ.le (by positivity) hpow
  have hEnd2 : E a / (a * Real.log a) ≤ Cθ / (Real.log a) ^ 2 := by
    dsimp [E]
    have hapos : 0 < a := by linarith
    have h1 : Cθ * a / (Real.log a) ^ 2 / (a * Real.log a) = Cθ / (Real.log a) ^ 3 := by
      field_simp [hapos.ne', (show Real.log a ≠ 0 by linarith)]
    rw [h1]
    have hpow : (Real.log a) ^ 2 ≤ (Real.log a) ^ 3 := by nlinarith
    exact div_le_div_of_nonneg_left hCθ.le (by positivity) hpow
  have hInt : (∫ t in a..b, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤
      Cθ / (Real.log a) ^ 2 := by
    let F : ℝ → ℝ := fun t => - Cθ / (Real.log t) ^ 2
    let f' : ℝ → ℝ := fun t => 2 * Cθ / (t * (Real.log t) ^ 3)
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlt : 1 ≤ Real.log t := hlog_ge_one t ht4
      have hln : Real.log t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log t * t⁻¹) t := by
        simpa [pow_one] using (Real.hasDerivAt_log ht0).fun_pow 2
      have hd2 := (hasDerivAt_const t (-Cθ)).div hd1 (pow_ne_zero 2 hln)
      refine hd2.congr_deriv ?_
      dsimp [f']
      field_simp [ht0, hln]
      ring
    have hCont1 : ContinuousOn (fun t => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        (Set.Icc a b) := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hln)
      have hE' := hContE t ht
      have hnum : ContinuousWithinAt (fun x => E x * (Real.log x + 1)) (Set.Icc a b) t :=
        hE'.mul ((Real.continuousAt_log ht0).add continuousAt_const).continuousWithinAt
      have hd : ContinuousWithinAt (fun x => x ^ 2 * (Real.log x) ^ 2) (Set.Icc a b) t :=
        ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt
      exact hnum.div hd hden
    have hCont2 : ContinuousOn f' (Set.Icc a b) := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 3))
        (mul_ne_zero ht0 (pow_ne_zero 3 hln))).continuousWithinAt
    have hle_pt : ∀ t ∈ Set.Icc a b,
        E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ f' t := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have htpos : 0 < t := by linarith
      have hlt : 1 ≤ Real.log t := hlog_ge_one t ht4
      have hln : 0 < Real.log t := by linarith
      dsimp [E, f']
      have hsimp : Cθ * t / (Real.log t) ^ 2 * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
          Cθ * (Real.log t + 1) / (t * (Real.log t) ^ 4) := by
        field_simp [htpos.ne', hln.ne']
      rw [hsimp]
      have h2 : 2 * Cθ / (t * (Real.log t) ^ 3) = Cθ * (2 * Real.log t) / (t * (Real.log t) ^ 4) := by
        field_simp [htpos.ne', hln.ne']
      rw [h2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hCθ.le) (by positivity)
    have hmono := intervalIntegral.integral_mono_on hab
      (hCont1.intervalIntegrable_of_Icc (μ := volume) hab)
      (hCont2.intervalIntegrable_of_Icc (μ := volume) hab) hle_pt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hCont2.intervalIntegrable_of_Icc (μ := volume) hab)
    rw [hftc] at hmono
    dsimp [F] at hmono
    have hneg_nonpos : -Cθ / (Real.log b) ^ 2 ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hrew : -Cθ / (Real.log b) ^ 2 - -Cθ / (Real.log a) ^ 2 =
        Cθ / (Real.log a) ^ 2 + (-Cθ / (Real.log b) ^ 2) := by ring
    linarith [hmono, hrew, hneg_nonpos]
  have hsum3 : Cθ / (Real.log a) ^ 2 + Cθ / (Real.log a) ^ 2 + Cθ / (Real.log a) ^ 2 =
      3 * Cθ / (Real.log a) ^ 2 := by ring
  linarith

private lemma sum_inv_sq_tail (m : ℕ) (hm : 2 ≤ m) (S : Finset ℕ)
    (hS : ∀ k ∈ S, m ≤ k) :
    (∑ k ∈ S, (1 : ℝ) / (k : ℝ) ^ 2) ≤ (2 : ℝ) / (m : ℝ) := by
  by_cases hE : S = ∅
  · subst hE
    simp only [Finset.sum_empty]
    positivity
  · let M := S.sup id
    have hsub : S ⊆ Finset.Icc m M := by
      intro k hk
      exact mem_Icc.mpr ⟨hS k hk, Finset.le_sup (f := id) hk⟩
    have htele : ∀ n : ℕ, m ≤ n →
        (∑ k ∈ Finset.Icc m n, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : 1 ≤ m := by omega
          exact Nat.cast_sub this
        rw [hcast]
        have hsub' : (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) =
            (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
          field_simp [hm0.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
          ring
        rw [hsub']
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      | succ k hk ih =>
        have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
            (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have hsub' : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1) =
              (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hk0.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
            ring
          rw [hsub']
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have hMge : m ≤ M := by
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      exact (hS k hk).trans (Finset.le_sup (f := id) hk)
    calc
      (∑ k ∈ S, (1 : ℝ) / (k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Icc m M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := htele M hMge
      _ ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith
      _ ≤ (2 : ℝ) / (m : ℝ) := by
          have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
          have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          rw [div_le_div_iff₀ hm1 hm0]
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
          rw [hcast]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith

private lemma mertens_Ico_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ a b : ℝ, x0 ≤ a → a ≤ b →
        (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
          (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log b / Real.log a) + C / (Real.log a) ^ 2 + 1 / a := by
  obtain ⟨C, hC, x0, hx0, hM⟩ := mertens_Ioc_bound
  refine ⟨C, hC, x0, hx0, ?_⟩
  intro a b ha hab
  have ha4 : 4 ≤ a := hx0.trans ha
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hsub : (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) ⊆
      insert ⌊a⌋₊ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
    intro p hp
    obtain ⟨_, hpr, hpa, hpb⟩ := mem_filter.mp hp
    have hfa : ⌊a⌋₊ ≤ p := Nat.floor_le_of_le hpa
    have hfb : p ≤ ⌊b⌋₊ := Nat.le_floor hpb.le
    by_cases heq : p = ⌊a⌋₊
    · subst heq; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hfb⟩, hpr⟩)
  have hsplit : (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1 / a := by
    by_cases hmem : ⌊a⌋₊ ∈ (Finset.range (⌊b⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    · have ha_le : a ≤ (⌊a⌋₊ : ℝ) := (mem_filter.mp hmem).2.2.1
      have hapos : 0 < a := by linarith
      have hinv : (1 : ℝ) / (⌊a⌋₊ : ℝ) ≤ 1 / a :=
        one_div_le_one_div_of_le hapos ha_le
      have hnot : ⌊a⌋₊ ∉ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        simp [mem_filter, mem_Ioc]
      calc
        _ ≤ ∑ p ∈ insert ⌊a⌋₊ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (1 : ℝ) / (⌊a⌋₊ : ℝ) + ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_insert hnot
        _ ≤ _ := by linarith
    · have hsub2 : (Finset.range (⌊b⌋₊ + 1)).filter
          (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) ⊆
          (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        intro p hp
        have h1 := hsub hp
        rcases mem_insert.mp h1 with rfl | h2
        · exact False.elim (hmem hp)
        · exact h2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hsub2 (fun _ _ _ => by positivity)
      have ha_nn : (0 : ℝ) ≤ 1 / a := by positivity
      linarith
  have hm := (abs_le.mp (hM a b ha hab)).2
  rw [Real.log_div hlogb.ne' hloga.ne']
  linarith

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hf0 i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    have h2 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (mem_insert_of_mem hi))
    have h3 : f a ≤ g a := hfg a (mem_insert_self _ _)
    have h4 : 0 ≤ g a := (hf0 a (mem_insert_self _ _)).trans h3
    exact mul_le_mul h3 h1 h2 h4

private lemma one_sub_ge_exp_neg_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-(u + u ^ 2)) ≤ 1 - u := by
  have hx : 0 ≤ u + u ^ 2 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  have hexp : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hmul : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
      have hid : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
          (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by ring
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
      have hnn : 0 ≤ (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by
        exact mul_nonneg (by positivity) (by linarith)
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

private lemma mertens_euler_prod_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ z0 : ℝ, 10 ≤ z0 ∧
      ∀ z : ℝ, z0 ≤ z →
        c / (Real.log z) ^ 2 ≤
          ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z),
            (1 - (2 : ℝ) / ((p : ℝ) - 2)) := by
  obtain ⟨C, hC, x0, hx0, hM⟩ := mertens_Ioc_bound
  let x1 : ℝ := max 10 x0
  have hx1_10 : 10 ≤ x1 := le_max_left _ _
  have hx1_x0 : x0 ≤ x1 := le_max_right _ _
  have hlogx1 : 0 < Real.log x1 := Real.log_pos (by linarith)
  let K : ℝ := 2 * (∑ p ∈ (Finset.Icc 7 ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
    2 * C / (Real.log x1) ^ 2 + 48
  refine ⟨(1 / 3 : ℝ) * (Real.log x1) ^ 2 * Real.exp (-K), by positivity, x1 + 1, by linarith, ?_⟩
  intro z hz
  have hz_ge : x1 ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  let S := (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z)
  let S7 := S.filter (fun p => 7 ≤ p)
  have h5_mem : 5 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, by decide, le_rfl, ?_⟩
    · have h5z : (5 : ℝ) ≤ z := by linarith
      have : 5 ≤ ⌊z⌋₊ := Nat.le_floor h5z
      omega
    · norm_num; linarith
  have hS_eq : S = insert 5 S7 := by
    ext p
    simp only [S, S7, mem_insert, mem_filter]
    constructor
    · intro hp
      by_cases h7 : 7 ≤ p
      · exact Or.inr ⟨hp, h7⟩
      · have hpr := hp.2.1
        have h5 := hp.2.2.1
        have hp5 : p = 5 := by
          have : p = 5 ∨ p = 6 := by omega
          rcases this with rfl | rfl
          · rfl
          · exfalso; exact (by decide : ¬ Nat.Prime 6) hpr
        exact Or.inl hp5
    · rintro (rfl | ⟨hp, _⟩)
      · exact mem_filter.mp h5_mem
      · exact hp
  have h5_not : 5 ∉ S7 := by simp [S7]
  have hterm_ge : ∀ p ∈ S7, Real.exp (-((2 : ℝ) / (p : ℝ) + 24 / (p : ℝ) ^ 2)) ≤
      1 - (2 : ℝ) / ((p : ℝ) - 2) := by
    intro p hp
    have hp7 : 7 ≤ p := (mem_filter.mp hp).2
    have hpr : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    let u : ℝ := (2 : ℝ) / ((p : ℝ) - 2)
    have hu0 : 0 ≤ u := div_nonneg (by norm_num) hp2.le
    have hu1 : u ≤ 1 / 2 := by
      dsimp [u]
      rw [div_le_div_iff₀ hp2 (by norm_num)]
      linarith
    have hquad : u + u ^ 2 ≤ (2 : ℝ) / (p : ℝ) + 24 / (p : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) / ((p : ℝ) - 2) - 2 / (p : ℝ) ≤ 8 / (p : ℝ) ^ 2 := by
        have hid : (2 : ℝ) / ((p : ℝ) - 2) - 2 / (p : ℝ) = 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
          field_simp [hp0.ne', hp2.ne']
          ring
        rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : ((2 : ℝ) / ((p : ℝ) - 2)) ^ 2 ≤ 16 / (p : ℝ) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h816 : (8 : ℝ) / (p : ℝ) ^ 2 + 16 / (p : ℝ) ^ 2 = 24 / (p : ℝ) ^ 2 := by ring
      dsimp [u]
      linarith [h1, h2, h816]
    exact (Real.exp_le_exp.mpr (neg_le_neg hquad)).trans (one_sub_ge_exp_neg_quad hu0 hu1)
  have hprod_S7 : Real.exp (-(∑ p ∈ S7, ((2 : ℝ) / (p : ℝ) + 24 / (p : ℝ) ^ 2))) ≤
      ∏ p ∈ S7, (1 - (2 : ℝ) / ((p : ℝ) - 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod_nonneg (fun p _ => (Real.exp_pos _).le) hterm_ge
  have hsum_inv_p : (∑ p ∈ S7, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Icc 7 ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (Real.log (Real.log z) - Real.log (Real.log x1)) + C / (Real.log x1) ^ 2 := by
    have hsub7 : S7 ⊆ (Finset.Icc 7 ⌊x1⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊x1⌋₊ ⌊z⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hS', hp7⟩ := mem_filter.mp hp
      obtain ⟨_, hpr, _, hpz⟩ := mem_filter.mp hS'
      have hp_le : p ≤ ⌊z⌋₊ := Nat.le_floor hpz.le
      by_cases hpx : p ≤ ⌊x1⌋₊
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp7, hpx⟩, hpr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hp_le⟩, hpr⟩)
    have hdisj : Disjoint ((Finset.Icc 7 ⌊x1⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊x1⌋₊ ⌊z⌋₊).filter Nat.Prime) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have a1 := (mem_Icc.mp (mem_filter.mp h1).1).2
      have a2 := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub7 (fun _ _ _ => by positivity)
    rw [Finset.sum_union hdisj] at h1
    have h2 := (abs_le.mp (hM x1 z hx1_x0 hz_ge)).2
    linarith
  have hsum_sq : (∑ p ∈ S7, (24 : ℝ) / (p : ℝ) ^ 2) ≤ 48 := by
    have h1 : (∑ p ∈ S7, (24 : ℝ) / (p : ℝ) ^ 2) = 24 * ∑ p ∈ S7, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1]
    have htail := sum_inv_sq_tail 7 (by decide) S7 (fun p hp => (mem_filter.mp hp).2)
    have h2 : (2 : ℝ) / (7 : ℝ) ≤ 2 := by norm_num
    linarith
  have hsum_tot : (∑ p ∈ S7, ((2 : ℝ) / (p : ℝ) + 24 / (p : ℝ) ^ 2)) ≤
      K + 2 * (Real.log (Real.log z) - Real.log (Real.log x1)) := by
    rw [Finset.sum_add_distrib]
    have h2 : (∑ p ∈ S7, (2 : ℝ) / (p : ℝ)) = 2 * ∑ p ∈ S7, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h2]
    have hmul2 : 2 * (∑ p ∈ S7, (1 : ℝ) / (p : ℝ)) ≤
        2 * (∑ p ∈ (Finset.Icc 7 ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        2 * (Real.log (Real.log z) - Real.log (Real.log x1)) +
        2 * C / (Real.log x1) ^ 2 := by
      have hdiv : 2 * (C / (Real.log x1) ^ 2) = 2 * C / (Real.log x1) ^ 2 := by ring
      linarith [hsum_inv_p, hdiv]
    dsimp [K]
    linarith [hmul2, hsum_sq]
  have hexp_eval : Real.exp (-(K + 2 * (Real.log (Real.log z) - Real.log (Real.log x1)))) =
      (Real.log x1) ^ 2 * Real.exp (-K) / (Real.log z) ^ 2 := by
    have hrewrite : -(K + 2 * (Real.log (Real.log z) - Real.log (Real.log x1))) =
        (-K) + (2 * Real.log (Real.log x1)) - (2 * Real.log (Real.log z)) := by ring
    rw [hrewrite, Real.exp_sub, Real.exp_add,
      show 2 * Real.log (Real.log x1) = ((2 : ℕ) : ℝ) * Real.log (Real.log x1) by norm_num,
      show 2 * Real.log (Real.log z) = ((2 : ℕ) : ℝ) * Real.log (Real.log z) by norm_num,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hlogx1, Real.exp_log hlogz]
    ring
  change (1 / 3 : ℝ) * (Real.log x1) ^ 2 * Real.exp (-K) / (Real.log z) ^ 2 ≤
    ∏ p ∈ S, (1 - (2 : ℝ) / ((p : ℝ) - 2))
  rw [hS_eq, Finset.prod_insert h5_not]
  have h5val : (1 : ℝ) - (2 : ℝ) / (((5 : ℕ) : ℝ) - 2) = 1 / 3 := by norm_num
  rw [h5val]
  have hlow := (Real.exp_le_exp.mpr (neg_le_neg hsum_tot)).trans hprod_S7
  rw [hexp_eval] at hlow
  calc
    (1 / 3 : ℝ) * (Real.log x1) ^ 2 * Real.exp (-K) / (Real.log z) ^ 2
      = (1 / 3 : ℝ) * ((Real.log x1) ^ 2 * Real.exp (-K) / (Real.log z) ^ 2) := by ring
    _ ≤ (1 / 3 : ℝ) * ∏ p ∈ S7, (1 - (2 : ℝ) / ((p : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hlow (by norm_num)

end MertensBounds

/-! ### Section 3: Local residue counts, CRT multiplicativity, and Legendre character sum -/

section LocalResidues

private def Uset (n d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => r.Coprime d ∧ (n + d - r).Coprime d)

private def Qset (n d : ℕ) : Finset ℕ :=
  (Uset n d).filter (fun r => d ∣ 2 * r * (n + d - r) + 1)

private noncomputable def gn (n d : ℕ) : ℝ :=
  ((Qset n d).card : ℝ) / ((Uset n d).card : ℝ)

private lemma modEq_add_sub_of_lt {n a r b : ℕ} (hr : r < b) (hab : a ∣ b) :
    n + b - r ≡ n + a - HMod.hMod r a [MOD a] := by
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have hb0 : b = 0 := zero_dvd_iff.mp hab
    omega
  have hrmod : HMod.hMod r a < a := Nat.mod_lt r ha_pos
  have h1 : (n + b - r) + r = n + b := by omega
  have h2 : (n + a - HMod.hMod r a) + HMod.hMod r a = n + a := by omega
  have h3 : n + b ≡ n + a [MOD a] := by
    have hb0 : b ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr hab
    have ha0 : a ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl a)
    exact (hb0.add_left n).trans (ha0.add_left n).symm
  have h4 : (n + b - r) + r ≡ (n + a - HMod.hMod r a) + r [MOD a] := by
    rw [h1]
    have hrm : HMod.hMod r a ≡ r [MOD a] := Nat.mod_modEq r a
    have hstep := hrm.add_left (n + a - HMod.hMod r a)
    rw [h2] at hstep
    exact h3.trans hstep
  exact Nat.ModEq.add_right_cancel' r h4

private lemma coprime_of_modEq {x y a : ℕ} (h : x ≡ y [MOD a]) :
    x.Coprime a ↔ y.Coprime a := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd x a = Nat.gcd (HMod.hMod x a) a := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have h2 : Nat.gcd y a = Nat.gcd (HMod.hMod y a) a := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [h1, h2, show HMod.hMod x a = HMod.hMod y a from h]

private lemma mem_Uset_mul_iff {n a b r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (_hab : a.Coprime b) (hr : r < a * b) :
    r ∈ Uset n (a * b) ↔ HMod.hMod r a ∈ Uset n a ∧ HMod.hMod r b ∈ Uset n b := by
  have hmodA := modEq_add_sub_of_lt (n := n) hr (dvd_mul_right a b)
  have hmodB := modEq_add_sub_of_lt (n := n) hr (dvd_mul_left b a)
  have hrmA : r ≡ HMod.hMod r a [MOD a] := (Nat.mod_modEq r a).symm
  have hrmB : r ≡ HMod.hMod r b [MOD b] := (Nat.mod_modEq r b).symm
  have hltA : HMod.hMod r a < a := Nat.mod_lt r ha
  have hltB : HMod.hMod r b < b := Nat.mod_lt r hb
  simp only [Uset, mem_filter, mem_range, hr, hltA, hltB, true_and]
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    coprime_of_modEq hrmA, coprime_of_modEq hrmB,
    coprime_of_modEq hmodA, coprime_of_modEq hmodB]
  tauto

private lemma mem_Qset_mul_iff {n a b r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hr : r < a * b) :
    r ∈ Qset n (a * b) ↔ HMod.hMod r a ∈ Qset n a ∧ HMod.hMod r b ∈ Qset n b := by
  have hmodA := modEq_add_sub_of_lt (n := n) hr (dvd_mul_right a b)
  have hmodB := modEq_add_sub_of_lt (n := n) hr (dvd_mul_left b a)
  have hrmA : r ≡ HMod.hMod r a [MOD a] := (Nat.mod_modEq r a).symm
  have hrmB : r ≡ HMod.hMod r b [MOD b] := (Nat.mod_modEq r b).symm
  have hdvdA : a ∣ 2 * r * (n + a * b - r) + 1 ↔
      a ∣ 2 * HMod.hMod r a * (n + a - HMod.hMod r a) + 1 := by
    have heq : 2 * r * (n + a * b - r) + 1 ≡
        2 * HMod.hMod r a * (n + a - HMod.hMod r a) + 1 [MOD a] :=
      ((hrmA.mul_left 2).mul hmodA).add_right 1
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩
  have hdvdB : b ∣ 2 * r * (n + a * b - r) + 1 ↔
      b ∣ 2 * HMod.hMod r b * (n + b - HMod.hMod r b) + 1 := by
    have heq : 2 * r * (n + a * b - r) + 1 ≡
        2 * HMod.hMod r b * (n + b - HMod.hMod r b) + 1 [MOD b] :=
      ((hrmB.mul_left 2).mul hmodB).add_right 1
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩
  simp only [Qset, mem_filter]
  rw [mem_Uset_mul_iff ha hb hab hr]
  constructor
  · rintro ⟨⟨huA, huB⟩, hdvd⟩
    exact ⟨⟨huA, hdvdA.mp ((dvd_mul_right a b).trans hdvd)⟩,
      ⟨huB, hdvdB.mp ((dvd_mul_left b a).trans hdvd)⟩⟩
  · rintro ⟨⟨huA, hdA⟩, ⟨huB, hdB⟩⟩
    exact ⟨⟨huA, huB⟩, hab.mul_dvd_of_dvd_of_dvd (hdvdA.mpr hdA) (hdvdB.mpr hdB)⟩

private lemma crt_card_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (Pab Pa Pb : Finset ℕ)
    (hPab : ∀ r ∈ Pab, r < a * b) (hPa : ∀ x ∈ Pa, x < a) (hPb : ∀ y ∈ Pb, y < b)
    (hiff : ∀ r, r < a * b → (r ∈ Pab ↔ HMod.hMod r a ∈ Pa ∧ HMod.hMod r b ∈ Pb)) :
    Pab.card = Pa.card * Pb.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun r _ => (HMod.hMod r a, HMod.hMod r b))
  · intro r hr
    have hlt := hPab r hr
    exact Finset.mem_product.mpr ((hiff r hlt).mp hr)
  · intro r1 hr1 r2 hr2 heq
    have hlt1 := hPab r1 hr1
    have hlt2 := hPab r2 hr2
    have h1 : r1 ≡ r2 [MOD a] := (Prod.mk.inj heq).1
    have h2 : r1 ≡ r2 [MOD b] := (Prod.mk.inj heq).2
    have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩
    unfold Nat.ModEq at hmul
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmul
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hlt1 := hPa p.1 hp1
    have hlt2 := hPb p.2 hp2
    let c := Nat.chineseRemainder hab p.1 p.2
    have hclt : c.1 < a * b := Nat.chineseRemainder_lt_mul hab p.1 p.2 ha.ne' hb.ne'
    have hca : HMod.hMod c.1 a = p.1 := by
      have h : HMod.hMod c.1 a = HMod.hMod p.1 a := c.2.1
      rw [h, Nat.mod_eq_of_lt hlt1]
    have hcb : HMod.hMod c.1 b = p.2 := by
      have h : HMod.hMod c.1 b = HMod.hMod p.2 b := c.2.2
      rw [h, Nat.mod_eq_of_lt hlt2]
    refine ⟨c.1, (hiff c.1 hclt).mpr ⟨?_, ?_⟩, Prod.ext hca hcb⟩
    · rw [hca]; exact hp1
    · rw [hcb]; exact hp2

private lemma Uset_card_mul (n : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (Uset n (a * b)).card = (Uset n a).card * (Uset n b).card :=
  crt_card_mul ha hb hab (Uset n (a * b)) (Uset n a) (Uset n b)
    (fun _ hr => mem_range.mp (mem_filter.mp hr).1)
    (fun _ hr => mem_range.mp (mem_filter.mp hr).1)
    (fun _ hr => mem_range.mp (mem_filter.mp hr).1)
    (fun _ hr => mem_Uset_mul_iff ha hb hab hr)

private lemma Qset_card_mul (n : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (Qset n (a * b)).card = (Qset n a).card * (Qset n b).card :=
  crt_card_mul ha hb hab (Qset n (a * b)) (Qset n a) (Qset n b)
    (fun _ hr => mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
    (fun _ hr => mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
    (fun _ hr => mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
    (fun _ hr => mem_Qset_mul_iff ha hb hab hr)

private lemma gn_one (n : ℕ) : gn n 1 = 1 := by
  have hU : Uset n 1 = {0} := by
    ext r
    simp only [Uset, mem_filter, mem_range, mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; exact ⟨by decide, Nat.coprime_one_right _, Nat.coprime_one_right _⟩
  have hQ : Qset n 1 = {0} := by
    ext r
    simp only [Qset, hU, mem_filter, mem_singleton, one_dvd, and_true]
  simp [gn, hU, hQ]

private lemma gn_mul (n : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    gn n (a * b) = gn n a * gn n b := by
  unfold gn
  rw [Qset_card_mul n ha hb hab, Uset_card_mul n ha hb hab]
  push_cast
  ring

private lemma gn_prod_primes (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    gn n (∏ p ∈ s, p) = ∏ p ∈ s, gn n p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [gn_one]
  | insert p s hps ih =>
    have hp : Nat.Prime p := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s, q := Finset.prod_pos (fun q hq => (hs' q hq).pos)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp (hs' q hq)).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, gn_mul n hp.pos hpos hcop, ih hs']

private lemma gn_two (n : ℕ) : gn n 2 = 0 := by
  have hQ : Qset n 2 = ∅ := by
    ext r
    simp only [Qset, mem_filter, notMem_empty, iff_false, not_and]
    intro _ hdvd
    have heq : 2 * r * (n + 2 - r) + 1 = 2 * (r * (n + 2 - r)) + 1 := by ring
    rw [heq] at hdvd
    omega
  simp [gn, hQ]

private lemma gn_three {n : ℕ} (h3 : 3 ∣ n) : gn n 3 = 0 := by
  have hQ : Qset n 3 = ∅ := by
    ext r
    simp only [Qset, Uset, mem_filter, mem_range, notMem_empty, iff_false, not_and]
    intro hr hdvd
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨k, rfl⟩ := h3
    rcases hr3 with rfl | rfl | rfl
    · exact absurd hr.2.1 (by decide)
    · omega
    · omega
  simp [gn, hQ]

private lemma Uset_prime_card (n p : ℕ) (hp : Nat.Prime p) :
    (Uset n p).card = if p ∣ n then p - 1 else p - 2 := by
  have hbad : (Finset.range p).filter (fun r => p ∣ r ∨ p ∣ (n + p - r)) =
      if p ∣ n then {0} else {0, HMod.hMod n p} := by
    have hmod_lt : HMod.hMod n p < p := Nat.mod_lt n hp.pos
    split_ifs with hpn
    · ext r
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr, h | h⟩
        · exact Nat.eq_zero_of_dvd_of_lt h hr
        · have hd : p ∣ n + p := dvd_add hpn (dvd_refl p)
          have hsub : p ∣ r := by
            have := (Nat.dvd_add_right h).mp (by rwa [Nat.sub_add_cancel (by omega : r ≤ n + p)])
            exact this
          exact Nat.eq_zero_of_dvd_of_lt hsub hr
      · rintro rfl
        exact ⟨hp.pos, Or.inl (dvd_zero p)⟩
    · ext r
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hr, h | h⟩
        · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hr)
        · right
          have heq : (n + p - r) + r = n + p := by omega
          have h1 : r ≡ n + p [MOD p] := by
            have h0 : n + p - r ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
            have h2 := h0.add_right r
            rw [zero_add, heq] at h2
            exact h2.symm
          have h2 : n + p ≡ n [MOD p] := by
            simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_left n
          have h3 := h1.trans h2
          unfold Nat.ModEq at h3
          rwa [Nat.mod_eq_of_lt hr] at h3
      · rintro (rfl | rfl)
        · exact ⟨hp.pos, Or.inl (dvd_zero p)⟩
        · refine ⟨hmod_lt, Or.inr ?_⟩
          have hsub : n + p - HMod.hMod n p = p * (n / p + 1) := by
            have hdiv := Nat.div_add_mod n p
            have hmul : p * (n / p + 1) = p * (n / p) + p := by ring
            omega
          rw [hsub]
          exact dvd_mul_right p _
  have hcomp : (Uset n p).card +
      ((Finset.range p).filter (fun r => p ∣ r ∨ p ∣ (n + p - r))).card = p := by
    have hdisj : Disjoint (Uset n p)
        ((Finset.range p).filter (fun r => p ∣ r ∨ p ∣ (n + p - r))) := by
      refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
      obtain ⟨_, hc1, hc2⟩ := mem_filter.mp h1
      obtain ⟨_, hd1 | hd2⟩ := mem_filter.mp h2
      · exact (hp.coprime_iff_not_dvd.mp hc1.symm) hd1
      · exact (hp.coprime_iff_not_dvd.mp hc2.symm) hd2
    have hunion : Uset n p ∪ (Finset.range p).filter (fun r => p ∣ r ∨ p ∣ (n + p - r)) =
        Finset.range p := by
      ext r
      simp only [Uset, mem_union, mem_filter, mem_range]
      constructor
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      · intro hr
        by_cases h1 : p ∣ r
        · exact Or.inr ⟨hr, Or.inl h1⟩
        · by_cases h2 : p ∣ (n + p - r)
          · exact Or.inr ⟨hr, Or.inr h2⟩
          · exact Or.inl ⟨hr, (hp.coprime_iff_not_dvd.mpr h1).symm,
              (hp.coprime_iff_not_dvd.mpr h2).symm⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  rw [hbad] at hcomp
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn] at hcomp ⊢
    simp only [Finset.card_singleton] at hcomp
    omega
  · rw [ite_eq_right hpn] at hcomp ⊢
    have hne : (0 : ℕ) ≠ HMod.hMod n p := fun h => hpn (Nat.dvd_of_mod_eq_zero h.symm)
    rw [Finset.card_pair hne] at hcomp
    have hp2 := hp.two_le
    omega

private lemma card_sq_eq_one_add_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    (((Finset.univ : Finset (ZMod p)).filter (fun t => t ^ 2 = (a : ZMod p))).card : ℤ) =
      1 + legendreSym p a := by
  have hp : p.Prime := Fact.out
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    have h2 := hp.two_le
    omega
  by_cases ha0 : (a : ZMod p) = 0
  · have hset : (Finset.univ : Finset (ZMod p)).filter (fun t => t ^ 2 = (a : ZMod p)) = {0} := by
      ext t
      simp [ha0]
    have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    rw [hset, Finset.card_singleton, hleg]
    norm_num
  · by_cases hsq : IsSquare (a : ZMod p)
    · obtain ⟨r, hr⟩ := hsq
      have hr2 : r ^ 2 = (a : ZMod p) := by rw [sq]; exact hr.symm
      have hr0 : r ≠ 0 := by
        intro h
        rw [h, zero_pow (by decide : 2 ≠ 0)] at hr2
        exact ha0 hr2.symm
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by
          have : r + r = 0 := by
            calc r + r = r + (-r) := by nth_rw 2 [h]
              _ = 0 := add_neg_cancel r
          simpa [two_mul] using this
        exact (mul_ne_zero htwo_ne hr0) h2r
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun t => t ^ 2 = (a : ZMod p)) = {r, -r} := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [← hr2]
        constructor
        · intro h
          have hfac : (t - r) * (t + r) = 0 := by linear_combination h
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl) <;> ring
      have hleg : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).mpr ⟨r, hr⟩
      rw [hset, Finset.card_pair hne, hleg]
      norm_num
    · have hset : (Finset.univ : Finset (ZMod p)).filter (fun t => t ^ 2 = (a : ZMod p)) = ∅ := by
        ext t
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h
        exact hsq ⟨t, by rw [← sq]; exact h.symm⟩
      have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      rw [hset, Finset.card_empty, hleg]
      norm_num

private lemma Qset_prime_card (n p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((Qset n p).card : ℤ) = 1 + legendreSym p ((n : ℤ) ^ 2 + 2) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  rw [← card_sq_eq_one_add_legendre p hp2 ((n : ℤ) ^ 2 + 2)]
  congr 1
  refine Finset.card_bij (fun (r : ℕ) (_ : r ∈ Qset n p) => (2 : ZMod p) * (r : ZMod p) - (n : ZMod p)) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hu, hdvd⟩ := mem_filter.mp hr
    have hrp : r < p := mem_range.mp (mem_filter.mp hu).1
    have h0 : ((2 * r * (n + p - r) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hsub : ((n + p - r : ℕ) : ZMod p) = (n : ZMod p) - (r : ZMod p) := by
      have hle : r ≤ n + p := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hsub] at h0
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    push_cast
    linear_combination -2 * h0
  · intro r1 hr1 r2 hr2 heq
    have h1 : r1 < p := mem_range.mp (mem_filter.mp (mem_filter.mp hr1).1).1
    have h2 : r2 < p := mem_range.mp (mem_filter.mp (mem_filter.mp hr2).1).1
    have hmul : (2 : ZMod p) * ((r1 : ZMod p) - (r2 : ZMod p)) = 0 := by
      linear_combination heq
    have hsub : (r1 : ZMod p) = (r2 : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htwo_ne)
    have hval := congrArg ZMod.val hsub
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  · intro t ht
    have ht2 : t ^ 2 = (n : ZMod p) ^ 2 + 2 := by
      have h := (mem_filter.mp ht).2
      push_cast at h
      exact h
    let rZ : ZMod p := (t + (n : ZMod p)) * (2 : ZMod p)⁻¹
    refine ⟨rZ.val, ?_, ?_⟩
    · have hrlt : rZ.val < p := ZMod.val_lt rZ
      have hrcast : (rZ.val : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
      have h2r : (2 : ZMod p) * rZ = t + (n : ZMod p) := by
        dsimp [rZ]
        rw [mul_comm (2 : ZMod p), mul_assoc, inv_mul_cancel₀ htwo_ne, mul_one]
      have hpoly : (2 : ZMod p) * rZ * ((n : ZMod p) - rZ) + 1 = 0 := by
        have hmul : (-2 : ZMod p) * ((2 : ZMod p) * rZ * ((n : ZMod p) - rZ) + 1) = 0 := by
          have hid : (-2 : ZMod p) * ((2 : ZMod p) * rZ * ((n : ZMod p) - rZ) + 1) =
              ((2 : ZMod p) * rZ - (n : ZMod p)) ^ 2 - ((n : ZMod p) ^ 2 + 2) := by ring
          rw [hid, h2r, add_sub_cancel_right, ht2, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr htwo_ne)
      have hsub : ((n + p - rZ.val : ℕ) : ZMod p) = (n : ZMod p) - rZ := by
        rw [Nat.cast_sub (by omega : rZ.val ≤ n + p), Nat.cast_add, ZMod.natCast_self, add_zero, hrcast]
      have hzero : ((2 * rZ.val * (n + p - rZ.val) + 1 : ℕ) : ZMod p) = 0 := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hrcast, hsub]
        exact hpoly
      have hdvd : p ∣ 2 * rZ.val * (n + p - rZ.val) + 1 :=
        (ZMod.natCast_eq_zero_iff _ p).mp hzero
      have hne0 : rZ ≠ 0 := by
        intro h
        rw [h, mul_zero, zero_mul, zero_add] at hpoly
        exact one_ne_zero hpoly
      have hneN : (n : ZMod p) - rZ ≠ 0 := by
        intro h
        rw [h, mul_zero, zero_add] at hpoly
        exact one_ne_zero hpoly
      have hcop1 : rZ.val.Coprime p := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hd
        have hz := (ZMod.natCast_eq_zero_iff rZ.val p).mpr hd
        rw [hrcast] at hz
        exact hne0 hz
      have hcop2 : (n + p - rZ.val).Coprime p := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hd
        have hz := (ZMod.natCast_eq_zero_iff (n + p - rZ.val) p).mpr hd
        rw [hsub] at hz
        exact hneN hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrlt, hcop1, hcop2⟩, hdvd⟩
    · have hrcast : (rZ.val : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
      rw [hrcast]
      dsimp [rZ]
      rw [mul_comm (2 : ZMod p), mul_assoc, inv_mul_cancel₀ htwo_ne, mul_one, add_sub_cancel_right]

private lemma sum_legendre_sq_add_two (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 2 + 2)) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun z => z.2 ^ 2 - z.1 ^ 2 = 2)
  have hcard1 : (S.card : ℤ) = (p : ℤ) + ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 2 + 2) := by
    have hfib : S.card = ∑ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = x ^ 2 + 2)).card := by
      have hbi : S = (Finset.univ : Finset (ZMod p)).biUnion
          (fun x => ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = x ^ 2 + 2)).image
            (fun y => (x, y))) := by
        ext ⟨x, y⟩
        simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨x, y, by linear_combination h, rfl, rfl⟩
        · rintro ⟨x', y', hy, rfl, rfl⟩
          linear_combination hy
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro x1 _ x2 _ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hz1
        obtain ⟨_, _, h2⟩ := mem_image.mp hz2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hfib, Nat.cast_sum]
    have hterm (x : ZMod p) :
        (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = x ^ 2 + 2)).card : ℤ) =
          1 + legendreSym p ((x.val : ℤ) ^ 2 + 2) := by
      have hc : ((((x.val : ℤ) ^ 2 + 2) : ℤ) : ZMod p) = x ^ 2 + 2 := by
        simp
      rw [← hc]
      exact card_sq_eq_one_add_legendre p hp2 ((x.val : ℤ) ^ 2 + 2)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  have hcard2 : S.card = p - 1 := by
    have hbij : S.card = ((Finset.univ : Finset (ZMod p)).filter (fun u => u ≠ 0)).card := by
      apply Finset.card_bij (fun z _ => z.2 - z.1)
      · intro z hz
        have h := (mem_filter.mp hz).2
        refine mem_filter.mpr ⟨mem_univ _, fun h0 => ?_⟩
        have hfac : (z.2 - z.1) * (z.2 + z.1) = 2 := by linear_combination h
        rw [h0, zero_mul] at hfac
        exact htwo_ne hfac.symm
      · intro z1 hz1 z2 hz2 heq
        have h1 : (z1.2 - z1.1) * (z1.2 + z1.1) = 2 := by linear_combination (mem_filter.mp hz1).2
        have h2 : (z2.2 - z2.1) * (z2.2 + z2.1) = 2 := by linear_combination (mem_filter.mp hz2).2
        have hu0 : z1.2 - z1.1 ≠ 0 := by
          intro h0; rw [h0, zero_mul] at h1; exact htwo_ne h1.symm
        have hadd : z1.2 + z1.1 = z2.2 + z2.1 := by
          rw [heq] at h1
          have hmul : (z2.2 - z2.1) * ((z1.2 + z1.1) - (z2.2 + z2.1)) = 0 := by
            linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (heq ▸ hu0))
        have hx : (2 : ZMod p) * (z1.1 - z2.1) = 0 := by linear_combination hadd - heq
        have hy : (2 : ZMod p) * (z1.2 - z2.2) = 0 := by linear_combination hadd + heq
        exact Prod.ext
          (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left htwo_ne))
          (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left htwo_ne))
      · intro u hu
        have hu0 : u ≠ 0 := (mem_filter.mp hu).2
        let v : ZMod p := 2 * u⁻¹
        let x : ZMod p := (v - u) * (2 : ZMod p)⁻¹
        let y : ZMod p := (v + u) * (2 : ZMod p)⁻¹
        have hdiff : y - x = u := by
          dsimp [x, y]
          have h1 : (v + u) * (2 : ZMod p)⁻¹ - (v - u) * (2 : ZMod p)⁻¹ =
              u * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          rw [h1, mul_inv_cancel₀ htwo_ne, mul_one]
        have hsum : y + x = v := by
          dsimp [x, y]
          have h1 : (v + u) * (2 : ZMod p)⁻¹ + (v - u) * (2 : ZMod p)⁻¹ =
              v * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          rw [h1, mul_inv_cancel₀ htwo_ne, mul_one]
        refine ⟨(x, y), mem_filter.mpr ⟨mem_univ _, ?_⟩, hdiff⟩
        have hfac : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
        rw [hfac, hdiff, hsum]
        dsimp [v]
        rw [mul_comm (2 : ZMod p), ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [hbij]
    have hfilt : (Finset.univ : Finset (ZMod p)).filter (fun u => u ≠ 0) =
        Finset.univ.erase (0 : ZMod p) := by
      ext u; simp
    rw [hfilt, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  have hcast : (S.card : ℤ) = (p : ℤ) - 1 := by
    rw [hcard2, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  linarith

end LocalResidues

/-! ### Section 4: Second-moment bound for quadratic character sums over prime blocks -/

section QuadMoment

private noncomputable def legChi (p n : ℕ) : ℝ :=
  if h : Nat.Prime p then
    haveI : Fact p.Prime := ⟨h⟩
    (legendreSym p ((n : ℤ) ^ 2 + 2) : ℝ)
  else 0

private lemma abs_legChi_le_one (p n : ℕ) : |legChi p n| ≤ 1 := by
  unfold legChi
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    by_cases ha0 : ((((n : ℤ) ^ 2 + 2 : ℤ)) : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p _).mpr ha0]; norm_num
    · by_cases hsq : IsSquare ((((n : ℤ) ^ 2 + 2 : ℤ)) : ZMod p)
      · rw [(legendreSym.eq_one_iff p ha0).mpr hsq]; norm_num
      · rw [(legendreSym.eq_neg_one_iff p).mpr hsq]; norm_num
  · norm_num

private lemma gn_prime_bounds (n p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    0 ≤ gn n p ∧
    gn n p ≤ (2 : ℝ) / ((p : ℝ) - 2) ∧
    gn n p ≤ (1 : ℝ) / (p : ℝ) + legChi p n / (p : ℝ) + 8 / (p : ℝ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hU := Uset_prime_card n p hp
  have hQ := Qset_prime_card n p hp5
  have hleg_eq : legChi p n = (legendreSym p ((n : ℤ) ^ 2 + 2) : ℝ) := dite_eq_left hp
  have hQ_real : ((Qset n p).card : ℝ) = 1 + legChi p n := by
    rw [hleg_eq]
    exact_mod_cast hQ
  have hQ_nn : (0 : ℝ) ≤ 1 + legChi p n := by rw [← hQ_real]; exact Nat.cast_nonneg _
  have hQ_le2 : 1 + legChi p n ≤ 2 := by
    have h1 := (abs_le.mp (abs_legChi_le_one p n)).2
    linarith
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hp2_nat : 2 ≤ p := by omega
  have hU_ge : (p : ℝ) - 2 ≤ ((Uset n p).card : ℝ) := by
    rw [hU]
    split_ifs
    · have : p - 2 ≤ p - 1 := by omega
      have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub hp2_nat
      rw [← hcast]
      exact_mod_cast this
    · exact le_of_eq (Nat.cast_sub hp2_nat).symm
  have hU_le : ((Uset n p).card : ℝ) ≤ (p : ℝ) := by
    rw [hU]
    split_ifs
    · exact_mod_cast Nat.sub_le p 1
    · exact_mod_cast Nat.sub_le p 2
  have hU_pos : (0 : ℝ) < ((Uset n p).card : ℝ) := lt_of_lt_of_le hp2 hU_ge
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  · unfold gn
    rw [hQ_real]
    exact (div_le_div_of_nonneg_left hQ_nn hp2 hU_ge).trans
      (div_le_div_of_nonneg_right hQ_le2 hp2.le)
  · unfold gn
    rw [hQ_real]
    have hdiff : (1 + legChi p n) / ((Uset n p).card : ℝ) - (1 + legChi p n) / (p : ℝ) ≤
        8 / (p : ℝ) ^ 2 := by
      have hid : (1 + legChi p n) / ((Uset n p).card : ℝ) - (1 + legChi p n) / (p : ℝ) =
          (1 + legChi p n) * ((p : ℝ) - ((Uset n p).card : ℝ)) /
            (((Uset n p).card : ℝ) * (p : ℝ)) := by
        field_simp [hU_pos.ne', hp0.ne']
      rw [hid]
      have hnum : (1 + legChi p n) * ((p : ℝ) - ((Uset n p).card : ℝ)) ≤ 4 := by
        have h1 : (p : ℝ) - ((Uset n p).card : ℝ) ≤ 2 := by linarith
        have h2 : 0 ≤ (p : ℝ) - ((Uset n p).card : ℝ) := by linarith
        nlinarith
      have hden : (p : ℝ) ^ 2 / 2 ≤ ((Uset n p).card : ℝ) * (p : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (mul_pos hU_pos hp0) (pow_pos hp0 2)]
      nlinarith
    have hsplit : (1 + legChi p n) / (p : ℝ) = 1 / (p : ℝ) + legChi p n / (p : ℝ) := by ring
    linarith

private lemma legChi_modEq (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {n m : ℕ} (h : n ≡ m [MOD p]) :
    legChi p n = legChi p m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [legChi, dite_eq_left hp, legChi, dite_eq_left hp]
  congr 1
  have h1 := card_sq_eq_one_add_legendre p (by omega) ((n : ℤ) ^ 2 + 2)
  have h2 := card_sq_eq_one_add_legendre p (by omega) ((m : ℤ) ^ 2 + 2)
  have hcast : ((((n : ℤ) ^ 2 + 2 : ℤ)) : ZMod p) = ((((m : ℤ) ^ 2 + 2 : ℤ)) : ZMod p) := by
    have hnm : (n : ZMod p) = (m : ZMod p) := (ZMod.natCast_eq_natCast_iff n m p).mpr h
    push_cast
    rw [hnm]
  rw [hcast] at h1
  linarith

private lemma sum_legChi_six_mul_range (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.range p, legChi p (6 * k)) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · exact (by decide : ¬ (5 ∣ 6)) hd
    · exact (by decide : ¬ Nat.Prime 6) hp
  have hsum : (∑ k ∈ Finset.range p, legChi p (6 * k)) =
      ∑ x : ZMod p, (legendreSym p ((x.val : ℤ) ^ 2 + 2) : ℝ) := by
    refine Finset.sum_bij (fun k _ => (6 : ZMod p) * (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k _
      exact mem_univ _
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 < p := mem_range.mp hk1
      have h2 : k2 < p := mem_range.mp hk2
      have hsub : (6 : ZMod p) * ((k1 : ZMod p) - (k2 : ZMod p)) = 0 := by linear_combination heq
      have hkeq : (k1 : ZMod p) = (k2 : ZMod p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h6_ne)
      have hval := congrArg ZMod.val hkeq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    · intro x _
      let kZ : ZMod p := x * (6 : ZMod p)⁻¹
      refine ⟨kZ.val, mem_range.mpr (ZMod.val_lt kZ), ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp [kZ]
      rw [mul_comm (6 : ZMod p), mul_assoc, inv_mul_cancel₀ h6_ne, mul_one]
    · intro k _
      have hmod : 6 * k ≡ ((6 : ZMod p) * (k : ZMod p)).val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      have heq := legChi_modEq p hp hp5 hmod
      rw [heq, legChi, dite_eq_left hp]
  rw [hsum, ← Int.cast_sum, sum_legendre_sq_add_two p hp5]
  norm_num

private lemma sum_legChi_mul_range (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hne : p ≠ q) :
    (∑ k ∈ Finset.range (p * q), legChi p (6 * k) * legChi q (6 * k)) = 1 := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hbij : (∑ k ∈ Finset.range (p * q), legChi p (6 * k) * legChi q (6 * k)) =
      ∑ ab ∈ Finset.range p ×ˢ Finset.range q, legChi p (6 * ab.1) * legChi q (6 * ab.2) := by
    refine Finset.sum_bij (fun k _ => (HMod.hMod k p, HMod.hMod k q)) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt k hp.pos),
        mem_range.mpr (Nat.mod_lt k hq.pos)⟩
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 < p * q := mem_range.mp hk1
      have h2 : k2 < p * q := mem_range.mp hk2
      have hm1 : k1 ≡ k2 [MOD p] := (Prod.mk.inj heq).1
      have hm2 : k1 ≡ k2 [MOD q] := (Prod.mk.inj heq).2
      have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      unfold Nat.ModEq at hmul
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmul
    · intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hlt1 : ab.1 < p := mem_range.mp ha
      have hlt2 : ab.2 < q := mem_range.mp hb
      let c := Nat.chineseRemainder hcop ab.1 ab.2
      have hclt : c.1 < p * q := Nat.chineseRemainder_lt_mul hcop ab.1 ab.2 hp.pos.ne' hq.pos.ne'
      have hca : HMod.hMod c.1 p = ab.1 := by
        have h : HMod.hMod c.1 p = HMod.hMod ab.1 p := c.2.1
        rw [h, Nat.mod_eq_of_lt hlt1]
      have hcb : HMod.hMod c.1 q = ab.2 := by
        have h : HMod.hMod c.1 q = HMod.hMod ab.2 q := c.2.2
        rw [h, Nat.mod_eq_of_lt hlt2]
      exact ⟨c.1, mem_range.mpr hclt, Prod.ext hca hcb⟩
    · intro k _
      have hm1 : 6 * k ≡ 6 * HMod.hMod k p [MOD p] := (Nat.mod_modEq k p).symm.mul_left 6
      have hm2 : 6 * k ≡ 6 * HMod.hMod k q [MOD q] := (Nat.mod_modEq k q).symm.mul_left 6
      rw [legChi_modEq p hp hp5 hm1, legChi_modEq q hq hq5 hm2]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum,
    sum_legChi_six_mul_range p hp hp5, sum_legChi_six_mul_range q hq hq5]
  norm_num

private lemma sum_periodic_shift (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ)
    (hper : ∀ k, f (k + m) = f k) (a : ℕ) :
    (∑ r ∈ Finset.range m, f (a + r)) = ∑ r ∈ Finset.range m, f r := by
  have hmod : ∀ n, f n = f (HMod.hMod n m) := by
    intro n
    have hdiv : m * (n / m) + HMod.hMod n m = n := Nat.div_add_mod n m
    have hstep : ∀ q x, f (x + q * m) = f x := by
      intro q
      induction q with
      | zero => intro x; simp
      | succ q ih =>
        intro x
        rw [show x + (q + 1) * m = (x + q * m) + m by ring, hper, ih]
    have hcomm : HMod.hMod n m + (n / m) * m = n := by linarith
    nth_rw 1 [← hcomm]
    exact hstep (n / m) (HMod.hMod n m)
  refine Finset.sum_bij (fun r _ => HMod.hMod (a + r) m) ?_ ?_ ?_ ?_
  · intro r _
    exact mem_range.mpr (Nat.mod_lt _ hm)
  · intro r1 hr1 r2 hr2 heq
    have h1 : r1 < m := mem_range.mp hr1
    have h2 : r2 < m := mem_range.mp hr2
    have hmodEq : a + r1 ≡ a + r2 [MOD m] := heq
    have hcancel := Nat.ModEq.add_left_cancel' a hmodEq
    unfold Nat.ModEq at hcancel
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcancel
  · intro y hy
    have hym : y < m := mem_range.mp hy
    let r := HMod.hMod (y + m - HMod.hMod a m) m
    have hrm : r < m := Nat.mod_lt _ hm
    refine ⟨r, mem_range.mpr hrm, ?_⟩
    have ham : HMod.hMod a m < m := Nat.mod_lt a hm
    have heq1 : a + r ≡ HMod.hMod a m + (y + m - HMod.hMod a m) [MOD m] :=
      (Nat.mod_modEq a m).symm.add (Nat.mod_modEq _ m)
    have hsum : HMod.hMod a m + (y + m - HMod.hMod a m) = y + m := by omega
    rw [hsum] at heq1
    have heq2 : y + m ≡ y [MOD m] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).add_left y
    have heq3 := heq1.trans heq2
    unfold Nat.ModEq at heq3
    rwa [Nat.mod_eq_of_lt hym] at heq3
  · intro r _
    exact hmod (a + r)

private lemma abs_sum_periodic_range (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ)
    (hper : ∀ k, f (k + m) = f k) (hb : ∀ k, |f k| ≤ 1) (a L : ℕ) :
    |∑ k ∈ Finset.range L, f (a + k)| ≤
      ((L : ℝ) / (m : ℝ)) * |∑ r ∈ Finset.range m, f r| + (m : ℝ) := by
  let S := ∑ r ∈ Finset.range m, f r
  have hmain : ∀ L a, |∑ k ∈ Finset.range L, f (a + k)| ≤
      ((L / m : ℕ) : ℝ) * |S| + ((HMod.hMod L m : ℕ) : ℝ) := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro a
      by_cases hLm : L < m
      · have hq : L / m = 0 := Nat.div_eq_of_lt hLm
        have hr : HMod.hMod L m = L := Nat.mod_eq_of_lt hLm
        rw [hq, hr, Nat.cast_zero, zero_mul, zero_add]
        calc
          |∑ k ∈ Finset.range L, f (a + k)|
            ≤ ∑ k ∈ Finset.range L, |f (a + k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun k _ => hb (a + k)
          _ = (L : ℝ) := by simp
      · push Not at hLm
        have hlt : L - m < L := by omega
        have hsplit : (∑ k ∈ Finset.range L, f (a + k)) =
            (∑ k ∈ Finset.range m, f (a + k)) +
            (∑ k ∈ Finset.range (L - m), f ((a + m) + k)) := by
          have hL : L = m + (L - m) := by omega
          nth_rw 1 [hL]
          rw [Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [add_assoc]
        rw [hsplit, sum_periodic_shift m hm f hper a]
        have h1 := abs_add_le S (∑ k ∈ Finset.range (L - m), f ((a + m) + k))
        have h2 := ih (L - m) hlt (a + m)
        have hq : L / m = (L - m) / m + 1 := by
          have := Nat.div_eq_sub_div hm hLm
          omega
        have hr : HMod.hMod L m = HMod.hMod (L - m) m := by
          have := Nat.mod_eq_sub_mod hLm
          exact this
        rw [hq, hr]
        push_cast
        linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqle : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm0]
    exact_mod_cast Nat.div_mul_le_self L m
  have hrle : ((HMod.hMod L m : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.mod_lt L hm).le
  have h1 := hmain L a
  have h2 := mul_le_mul_of_nonneg_right hqle (abs_nonneg S)
  linarith

private lemma quad_second_moment (X : ℕ) (hX : 1 ≤ X) (B : Finset ℕ) (w0 : ℝ) (hw0 : 5 ≤ w0)
    (hB : ∀ p ∈ B, Nat.Prime p ∧ w0 ≤ (p : ℝ) ∧ (p : ℝ) < (X : ℝ) ^ (1 / 24 : ℝ)) :
    (∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n),
        (∑ p ∈ B, legChi p n / (p : ℝ)) ^ 2) ≤
      2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ) := by
  let Nset := (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n)
  let a0 : ℕ := X / 12 + 1
  let L : ℕ := X / 6 - X / 12
  have hN_bij : ∀ g : ℕ → ℝ, (∑ n ∈ Nset, g n) = ∑ k ∈ Finset.range L, g (6 * (a0 + k)) := by
    intro g
    refine Finset.sum_bij (fun n _ => n / 6 - a0) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hI, h6⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
      exact mem_range.mpr (by dsimp [a0, L]; omega)
    · intro n1 hn1 n2 hn2 heq
      obtain ⟨hI1, h61⟩ := mem_filter.mp hn1
      obtain ⟨hI2, h62⟩ := mem_filter.mp hn2
      obtain ⟨hlo1, _⟩ := mem_Ioc.mp hI1
      obtain ⟨hlo2, _⟩ := mem_Ioc.mp hI2
      dsimp [a0] at heq
      omega
    · intro k hk
      have hkL : k < L := mem_range.mp hk
      refine ⟨6 * (a0 + k), mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [a0, L] at *; omega,
        by dsimp [a0, L] at *; omega⟩, dvd_mul_right 6 _⟩, ?_⟩
      dsimp [a0]
      omega
    · intro n hn
      obtain ⟨hI, h6⟩ := mem_filter.mp hn
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hI
      congr 1
      dsimp [a0]
      omega
  have hL_le : (L : ℝ) ≤ (X : ℝ) / 6 := by
    have hnat : 6 * L ≤ X := by dsimp [L]; omega
    have hR : (6 : ℝ) * (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat
    linarith
  have hexpand : (∑ n ∈ Nset, (∑ p ∈ B, legChi p n / (p : ℝ)) ^ 2) =
      ∑ p ∈ B, ∑ q ∈ B, (1 / ((p : ℝ) * (q : ℝ))) *
        (∑ n ∈ Nset, legChi p n * legChi q n) := by
    have hsq (n : ℕ) : (∑ p ∈ B, legChi p n / (p : ℝ)) ^ 2 =
        ∑ p ∈ B, ∑ q ∈ B, (1 / ((p : ℝ) * (q : ℝ))) * (legChi p n * legChi q n) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have hpair (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ B) :
      (1 / ((p : ℝ) * (q : ℝ))) * (∑ n ∈ Nset, legChi p n * legChi q n) ≤
        if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2)
        else (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1 := by
    have hp_info := hB p hp
    have hq_info := hB q hq
    have hp5 : 5 ≤ p := by exact_mod_cast (hw0.trans hp_info.2.1)
    have hq5 : 5 ≤ q := by exact_mod_cast (hw0.trans hq_info.2.1)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    split_ifs with heq
    · subst heq
      have hsum_le : (∑ n ∈ Nset, legChi p n * legChi p n) ≤ (L : ℝ) := by
        rw [hN_bij]
        calc
          (∑ k ∈ Finset.range L, legChi p (6 * (a0 + k)) * legChi p (6 * (a0 + k)))
            ≤ ∑ _k ∈ Finset.range L, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have habs := abs_legChi_le_one p (6 * (a0 + k))
              nlinarith [abs_le.mp habs]
          _ = (L : ℝ) := by simp
      calc
        (1 / ((p : ℝ) * (p : ℝ))) * (∑ n ∈ Nset, legChi p n * legChi p n)
          ≤ (1 / ((p : ℝ) * (p : ℝ))) * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (1 / ((p : ℝ) * (p : ℝ))) * ((X : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) := by ring
    · rw [hN_bij]
      let f : ℕ → ℝ := fun k => legChi p (6 * k) * legChi q (6 * k)
      have hper : ∀ k, f (k + p * q) = f k := by
        intro k
        dsimp [f]
        have hm1 : 6 * (k + p * q) ≡ 6 * k [MOD p] := by
          have : 6 * (k + p * q) = 6 * k + p * (6 * q) := by ring
          rw [this]
          simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p (6 * q))).add_left (6 * k)
        have hm2 : 6 * (k + p * q) ≡ 6 * k [MOD q] := by
          have : 6 * (k + p * q) = 6 * k + q * (6 * p) := by ring
          rw [this]
          simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q (6 * p))).add_left (6 * k)
        rw [legChi_modEq p hp_info.1 hp5 hm1, legChi_modEq q hq_info.1 hq5 hm2]
      have hb : ∀ k, |f k| ≤ 1 := by
        intro k
        dsimp [f]
        rw [abs_mul]
        have h1 := abs_legChi_le_one p (6 * k)
        have h2 := abs_legChi_le_one q (6 * k)
        nlinarith [abs_nonneg (legChi p (6 * k)), abs_nonneg (legChi q (6 * k))]
      have hbound := abs_sum_periodic_range (p * q) (Nat.mul_pos hp_info.1.pos hq_info.1.pos)
        f hper hb a0 L
      have hsum_pq : (∑ r ∈ Finset.range (p * q), f r) = 1 :=
        sum_legChi_mul_range p q hp_info.1 hq_info.1 hp5 hq5 heq
      rw [hsum_pq, abs_one, mul_one] at hbound
      have hle_per : (∑ k ∈ Finset.range L, f (a0 + k)) ≤
          (X : ℝ) / (6 * ((p : ℝ) * (q : ℝ))) + (p : ℝ) * (q : ℝ) := by
        have h1 := (le_abs_self _).trans hbound
        have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) := by push_cast; rfl
        rw [hcast] at h1
        have h2 : (L : ℝ) / ((p : ℝ) * (q : ℝ)) ≤ (X : ℝ) / (6 * ((p : ℝ) * (q : ℝ))) := by
          rw [show (X : ℝ) / (6 * ((p : ℝ) * (q : ℝ))) = ((X : ℝ) / 6) / ((p : ℝ) * (q : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hL_le (by positivity)
        linarith
      calc
        (1 / ((p : ℝ) * (q : ℝ))) * (∑ k ∈ Finset.range L, f (a0 + k))
          ≤ (1 / ((p : ℝ) * (q : ℝ))) *
              ((X : ℝ) / (6 * ((p : ℝ) * (q : ℝ))) + (p : ℝ) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_per (by positivity)
        _ = (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1 := by
            field_simp [hp_pos.ne', hq_pos.ne']
  have hsum_le : (∑ p ∈ B, ∑ q ∈ B, (1 / ((p : ℝ) * (q : ℝ))) *
        (∑ n ∈ Nset, legChi p n * legChi q n)) ≤
      (X : ℝ) / 6 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) +
      (X : ℝ) / 6 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (B.card : ℝ) ^ 2 := by
    have h1 := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
    have h2 : (∑ p ∈ B, ∑ q ∈ B,
          if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2)
          else (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1) ≤
        ∑ p ∈ B, ∑ q ∈ B,
          ((if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) else 0) +
           ((X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1)) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      split_ifs
      · have : 0 ≤ (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1 := by positivity
        linarith
      · linarith
    refine h1.trans (h2.trans_eq ?_)
    have hsplit_out : (∑ p ∈ B, ∑ q ∈ B,
          ((if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) else 0) +
           ((X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1))) =
        (∑ p ∈ B, ∑ q ∈ B, if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) else 0) +
        (∑ p ∈ B, ∑ q ∈ B, ((X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib
    rw [hsplit_out]
    have hdiag : (∑ p ∈ B, ∑ q ∈ B, if p = q then (X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) else 0) =
        (X : ℝ) / 6 * ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_ite_eq B p]
      simp [hp]
    have hoff : (∑ p ∈ B, ∑ q ∈ B, ((X : ℝ) / 6 * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + 1)) =
        (X : ℝ) / 6 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (B.card : ℝ) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      · simp [sq]
    rw [hdiag, hoff]
    ring
  have hS_inv : (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 4 / w0 := by
    let m : ℕ := ⌊w0⌋₊
    have hm2 : 2 ≤ m := by
      have : 5 ≤ m := Nat.le_floor hw0
      omega
    have hm_le : ∀ p ∈ B, m ≤ p := fun p hp => Nat.floor_le_of_le (hB p hp).2.1
    have htail := sum_inv_sq_tail m hm2 B hm_le
    have hw_le : w0 ≤ 2 * (m : ℝ) := by
      have hlt : w0 < (m : ℝ) + 1 := Nat.lt_floor_add_one w0
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by exact Nat.le_floor hw0)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcmp : (2 : ℝ) / (m : ℝ) ≤ 4 / w0 := by
      rw [div_le_div_iff₀ hm_pos (by linarith)]
      linarith
    exact htail.trans hcmp
  have hS_nn : 0 ≤ ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS_sq : (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ 4 / w0 := by
    have hle1 : (4 : ℝ) / w0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hB_card : (B.card : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 12 : ℝ) := by
    have hsub : B ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 24 : ℝ)⌋₊ := by
      intro p hp
      have hinfo := hB p hp
      exact mem_Icc.mpr ⟨hinfo.1.one_le, Nat.le_floor hinfo.2.2.le⟩
    have hc : (B.card : ℝ) ≤ (X : ℝ) ^ (1 / 24 : ℝ) := by
      have h1 : B.card ≤ ⌊(X : ℝ) ^ (1 / 24 : ℝ)⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    calc
      (B.card : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 24 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      _ = (X : ℝ) ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
        norm_num
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have h1 : (X : ℝ) / 6 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ≤ (X : ℝ) / 6 * (4 / w0) :=
    mul_le_mul_of_nonneg_left hS_inv (by positivity)
  have h2 : (X : ℝ) / 6 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) / 6 * (4 / w0) :=
    mul_le_mul_of_nonneg_left hS_sq (by positivity)
  have h3 : (X : ℝ) / 6 * (4 / w0) + (X : ℝ) / 6 * (4 / w0) ≤ 2 * (X : ℝ) / w0 := by
    have heq : (X : ℝ) / 6 * (4 / w0) + (X : ℝ) / 6 * (4 / w0) = (4 / 3 : ℝ) * ((X : ℝ) / w0) := by
      ring
    have heq2 : 2 * (X : ℝ) / w0 = 2 * ((X : ℝ) / w0) := by ring
    rw [heq, heq2]
    have hnn : 0 ≤ (X : ℝ) / w0 := div_nonneg hXnn (by linarith)
    linarith
  linarith

end QuadMoment

/-! ### Section 5: Pure Bonferroni, Cumulative Brun with Telescoping Tilt, and Combining Identity -/

section SieveWeights

open scoped Classical

private noncomputable def elemSym (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ s.powersetCard m, ∏ p ∈ u, g p

private noncomputable def truncSum (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * elemSym s g j

private lemma elemSym_zero (s : Finset ℕ) (g : ℕ → ℝ) : elemSym s g 0 = 1 := by
  simp [elemSym]

private lemma elemSym_empty_succ (g : ℕ → ℝ) (m : ℕ) : elemSym ∅ g (m + 1) = 0 := by
  have h : (∅ : Finset ℕ).powersetCard (m + 1) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  simp [elemSym, h]

private lemma elemSym_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (m : ℕ) :
    elemSym (insert a s) g (m + 1) = elemSym s g (m + 1) + g a * elemSym s g m := by
  unfold elemSym
  rw [Finset.powersetCard_succ_insert ha]
  have hdis : Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    exact ha ((Finset.mem_powersetCard.mp hu).1 (mem_insert_self a v))
  rw [Finset.sum_union hdis, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hau]
  · intro u hu v hv huv
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    have hav : a ∉ v := fun h => ha ((Finset.mem_powersetCard.mp hv).1 h)
    have he := congrArg (fun t : Finset ℕ => t.erase a) huv
    simpa [Finset.erase_insert hau, Finset.erase_insert hav] using he

private lemma truncSum_zero (s : Finset ℕ) (g : ℕ → ℝ) : truncSum s g 0 = 1 := by
  simp [truncSum, elemSym_zero]

private lemma truncSum_empty (g : ℕ → ℝ) (m : ℕ) : truncSum ∅ g m = 1 := by
  induction m with
  | zero => exact truncSum_zero ∅ g
  | succ m ih =>
    simp only [truncSum, Finset.sum_range_succ, elemSym_empty_succ, mul_zero, add_zero] at ih ⊢
    exact ih

private lemma truncSum_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (m : ℕ) :
    truncSum (insert a s) g (m + 1) = truncSum s g (m + 1) - g a * truncSum s g m := by
  have hsucc (t : Finset ℕ) (j : ℕ) :
      truncSum t g (j + 1) = truncSum t g j + (-1 : ℝ) ^ (j + 1) * elemSym t g (j + 1) := by
    simp [truncSum, Finset.sum_range_succ]
  induction m with
  | zero =>
    rw [hsucc, hsucc, elemSym_insert ha]
    simp only [truncSum_zero, elemSym_zero, zero_add, pow_one, neg_one_mul, mul_one]
    ring
  | succ m ih =>
    rw [hsucc (insert a s), ih, elemSym_insert ha g (m + 1), hsucc s (m + 1), hsucc s m,
      pow_succ, pow_succ]
    ring

private lemma elemSym_nonneg (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p) (m : ℕ) :
    0 ≤ elemSym s g m :=
  Finset.sum_nonneg fun _ hu =>
    Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hu).1 hp)

private lemma prod_one_sub_mem_unit (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ (∏ p ∈ s, (1 - g p)) ∧ (∏ p ∈ s, (1 - g p)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    have hp := ih hgs
    rw [Finset.prod_insert ha]
    refine ⟨mul_nonneg (by linarith) hp.1, ?_⟩
    nlinarith

private lemma one_sub_prod_le_elemSym_one (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) :
    1 - (∏ p ∈ s, (1 - g p)) ≤ elemSym s g 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemSym_empty_succ]
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    have hp := prod_one_sub_mem_unit s g hgs
    have hh := ih hgs
    rw [Finset.prod_insert ha, elemSym_insert ha]
    simp only [elemSym_zero, mul_one]
    nlinarith

private lemma bonferroni_ineq (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p)) ∧
      (-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p)) ≤ elemSym s g (m + 1) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [truncSum_empty, Finset.prod_empty, sub_self, mul_zero, elemSym_empty_succ]
    exact ⟨le_rfl, le_rfl⟩
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    cases m with
    | zero =>
      rw [truncSum_zero, pow_zero, one_mul]
      have hp := prod_one_sub_mem_unit (insert a s) g hg
      exact ⟨by linarith, one_sub_prod_le_elemSym_one (insert a s) g hg⟩
    | succ m =>
      rw [truncSum_insert ha, Finset.prod_insert ha, elemSym_insert ha]
      have h1 := ih hgs (m + 1)
      have h2 := ih hgs m
      have hid : (-1 : ℝ) ^ (m + 1) *
          (truncSum s g (m + 1) - g a * truncSum s g m - (1 - g a) * ∏ p ∈ s, (1 - g p)) =
          (-1 : ℝ) ^ (m + 1) * (truncSum s g (m + 1) - ∏ p ∈ s, (1 - g p)) +
          g a * ((-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p))) := by
        rw [pow_succ]
        ring
      rw [hid]
      constructor
      · exact add_nonneg h1.1 (mul_nonneg hga.1 h2.1)
      · exact add_le_add h1.2 (mul_le_mul_of_nonneg_left h2.2 hga.1)

private lemma truncSum_eq_powerset_filter (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) :
    truncSum s g m =
      ∑ u ∈ s.powerset.filter (fun u => u.card ≤ m), (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p := by
  have hbi : s.powerset.filter (fun u => u.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun j => s.powersetCard j) := by
    ext u
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hu, hle⟩
      exact ⟨u.card, by omega, hu, rfl⟩
    · rintro ⟨j, hj, hu, rfl⟩
      exact ⟨hu, by omega⟩
  rw [hbi, Finset.sum_biUnion]
  · unfold truncSum elemSym
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_powersetCard.mp hu).2]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have c1 := (Finset.mem_powersetCard.mp hu1).2
    have c2 := (Finset.mem_powersetCard.mp hu2).2
    exact hij (c1.symm.trans c2)

private lemma elemSym_le_pow_div_fact (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p) (k : ℕ) :
    elemSym s g k ≤ (∑ p ∈ s, g p) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    simp [elemSym_zero]
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) ≤ (∑ p ∈ s, g p) * elemSym s g k := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) =
          ∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q := by
        unfold elemSym
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hu).2]
      have hswap : (∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q) =
          ∑ p ∈ s, g p * ∑ t ∈ (s.erase p).powersetCard k, ∏ q ∈ t, g q := by
        have h1 : (∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q) =
            ∑ u ∈ s.powersetCard (k + 1), ∑ p ∈ s, if p ∈ u then ∏ q ∈ u, g q else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext p
          simp only [mem_filter]
          exact ⟨fun hp => ⟨(Finset.mem_powersetCard.mp hu).1 hp, hp⟩, fun h => h.2⟩
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => u.erase p) ?_ ?_ ?_ ?_
        · intro u hu
          obtain ⟨hu_pc, hpu⟩ := mem_filter.mp hu
          obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu_pc
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hus, ?_⟩
          rw [Finset.card_erase_of_mem hpu, huc]
          omega
        · intro u1 hu1 u2 hu2 heq
          have hp1 := (mem_filter.mp hu1).2
          have hp2 := (mem_filter.mp hu2).2
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
        · intro t ht
          obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
          have hpt : p ∉ t := fun h => (Finset.mem_erase.mp (hts h)).1 rfl
          refine ⟨insert p t, mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            mem_insert_self p t⟩, Finset.erase_insert hpt⟩
          · intro q hq
            rcases mem_insert.mp hq with rfl | hqt
            · exact hp
            · exact Finset.mem_of_mem_erase (hts hqt)
          · rw [Finset.card_insert_of_notMem hpt, htc]
        · intro u hu
          have hpu := (mem_filter.mp hu).2
          rw [Finset.mul_prod_erase u g hpu]
      rw [hlhs, hswap, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hg p hp)
      have hsub : (s.erase p).powersetCard k ⊆ s.powersetCard k :=
        Finset.powersetCard_mono (Finset.erase_subset p s)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun u hu _ => Finset.prod_nonneg fun q hq => hg q ((Finset.mem_powersetCard.mp hu).1 hq))
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, ← div_div, le_div_iff₀' hkpos]
    have hsum_nn : 0 ≤ ∑ p ∈ s, g p := Finset.sum_nonneg hg
    have hmul := mul_le_mul_of_nonneg_left ih hsum_nn
    calc
      ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) ≤ (∑ p ∈ s, g p) * elemSym s g k := hstep
      _ ≤ (∑ p ∈ s, g p) * ((∑ p ∈ s, g p) ^ k / (k.factorial : ℝ)) := hmul
      _ = (∑ p ∈ s, g p) ^ (k + 1) / (k.factorial : ℝ) := by rw [pow_succ']; ring

/-! #### Cumulative Brun sieve on R ordered prime blocks -/

private def blockUnion (B : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion B

private def chiBrun (R : ℕ) (B : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ R → (s ∩ blockUnion B k).card ≤ 2 * k - 1

private def isBrunBd (R : ℕ) (B : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∃ hne : s.Nonempty, ¬ chiBrun R B s ∧ chiBrun R B (s.erase (s.min' hne))

private lemma blockUnion_mono (B : ℕ → Finset ℕ) {k1 k2 : ℕ} (hk : k1 ≤ k2) :
    blockUnion B k1 ⊆ blockUnion B k2 := by
  intro p hp
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨j, mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hk), hpj⟩

private lemma blockUnion_succ (B : ℕ → Finset ℕ) (k : ℕ) :
    blockUnion B (k + 1) = blockUnion B k ∪ B k := by
  unfold blockUnion
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

private lemma blockUnion_disjoint_block {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {k : ℕ} (hk : k < R) :
    Disjoint (blockUnion B k) (B k) := by
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp1
  have hlt := hord j k (mem_range.mp hj) hk p hpj p hp2
  exact lt_irrefl p hlt

private lemma blockUnion_upward_closed {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {k : ℕ} (_hkR : k ≤ R) {p q : ℕ} (hp : p ∈ blockUnion B R) (hq : q ∈ blockUnion B k)
    (hqp : q ≤ p) : p ∈ blockUnion B k := by
  obtain ⟨j1, hj1, hp1⟩ := mem_biUnion.mp hp
  obtain ⟨j2, hj2, hq2⟩ := mem_biUnion.mp hq
  have hj1R : j1 < R := mem_range.mp hj1
  have hj2k : j2 < k := mem_range.mp hj2
  by_contra hnot
  have hj_lt : j2 < j1 := by
    by_contra hle
    push Not at hle
    exact hnot (mem_biUnion.mpr ⟨j1, mem_range.mpr (lt_of_le_of_lt hle hj2k), hp1⟩)
  have hlt := hord j2 j1 hj_lt hj1R q hq2 p hp1
  omega

private lemma chiBrun_subset {R : ℕ} {B : ℕ → Finset ℕ} {t s : Finset ℕ}
    (hts : t ⊆ s) (hs : chiBrun R B s) : chiBrun R B t := by
  intro k hk1 hkR
  exact (Finset.card_le_card (Finset.inter_subset_inter_right hts)).trans (hs k hk1 hkR)

private lemma chiBrun_insert_min_even {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {s : Finset ℕ} {q : ℕ} (hsR : s ⊆ blockUnion B R)
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q < p) (hs : chiBrun R B s) (heven : Even s.card) :
    chiBrun R B (insert q s) := by
  intro k hk1 hkR
  by_cases h2k : 2 * k ≤ s.card
  · have hlt : (s ∩ blockUnion B k).card < s.card := lt_of_le_of_lt (hs k hk1 hkR) (by omega)
    have hne : (s \ (s ∩ blockUnion B k)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : s ⊆ s ∩ blockUnion B k := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp⟩ := hne
    have hps : p ∈ s := (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ blockUnion B k := fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hps, h⟩)
    have hqnot : q ∉ blockUnion B k := fun hq =>
      hpnot (blockUnion_upward_closed hord hkR (hsR hps) hq (hqmin p hps).le)
    have hinter : insert q s ∩ blockUnion B k = s ∩ blockUnion B k := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxk⟩
        · exact False.elim (hqnot hxk)
        · exact ⟨hx, hxk⟩
      · rintro ⟨hx, hxk⟩
        exact ⟨Or.inr hx, hxk⟩
    rw [hinter]
    exact hs k hk1 hkR
  · obtain ⟨m, hm⟩ := heven
    have hle : (insert q s ∩ blockUnion B k).card ≤ (insert q s).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_insert_of_notMem hqs] at hle
    omega

private lemma isBrunBd_spec {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {s : Finset ℕ} (hsR : s ⊆ blockUnion B R) (hbd : isBrunBd R B s) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ R ∧ s.card = 2 * m ∧ s ⊆ blockUnion B m ∧
      (∀ k, 1 ≤ k → k < m → (s ∩ blockUnion B k).card ≤ 2 * k - 1) := by
  obtain ⟨hne, hnot, herase⟩ := hbd
  let q := s.min' hne
  let t := s.erase q
  have hqs : q ∈ s := Finset.min'_mem s hne
  have hqt : q ∉ t := Finset.notMem_erase q s
  have hins : insert q t = s := Finset.insert_erase hqs
  have hqmin : ∀ p ∈ t, q < p := by
    intro p hp
    have hps : p ∈ s := Finset.mem_of_mem_erase hp
    have hne' : p ≠ q := (Finset.mem_erase.mp hp).1
    exact lt_of_le_of_ne (Finset.min'_le s p hps) hne'.symm
  have htR : t ⊆ blockUnion B R := (Finset.erase_subset q s).trans hsR
  have hodd : ¬ Even t.card := by
    intro heven
    have hchi := chiBrun_insert_min_even hord htR hqt hqmin herase heven
    rw [hins] at hchi
    exact hnot hchi
  have hcard_s : s.card = t.card + 1 := by
    rw [← hins, Finset.card_insert_of_notMem hqt]
  have heven_s : Even s.card := by
    rw [hcard_s, Nat.even_add_one]
    exact hodd
  obtain ⟨m, hm⟩ := heven_s
  have hm1 : 1 ≤ m := by
    have : 0 < s.card := Finset.card_pos.mpr hne
    omega
  have hcard_eq : s.card = 2 * m := by omega
  have hsmall_k : ∀ k, 1 ≤ k → k < m → (s ∩ blockUnion B k).card ≤ 2 * k - 1 := by
    intro k hk1 hkm
    by_cases hkR : k ≤ R
    · have h2k : 2 * k ≤ t.card := by omega
      have hlt : (t ∩ blockUnion B k).card < t.card :=
        lt_of_le_of_lt (herase k hk1 hkR) (by omega)
      have hne' : (t \ (t ∩ blockUnion B k)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : t ⊆ t ∩ blockUnion B k := Finset.sdiff_eq_empty_iff_subset.mp hempty
        have := Finset.card_le_card hsub
        omega
      obtain ⟨p, hp⟩ := hne'
      have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
      have hpnot : p ∉ blockUnion B k :=
        fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hpt, h⟩)
      have hqnot : q ∉ blockUnion B k := fun hq =>
        hpnot (blockUnion_upward_closed hord hkR (htR hpt) hq (hqmin p hpt).le)
      have hinter : s ∩ blockUnion B k = t ∩ blockUnion B k := by
        rw [← hins]
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxk⟩
          · exact False.elim (hqnot hxk)
          · exact ⟨hx, hxk⟩
        · rintro ⟨hx, hxk⟩
          exact ⟨Or.inr hx, hxk⟩
      rw [hinter]
      exact herase k hk1 hkR
    · have hkgt : R < k := by omega
      have hcard_le : (s ∩ blockUnion B k).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
      -- Actually if m > R, then for all k ≤ R, k < m so s would satisfy chiBrun, contradiction!
      exfalso
      apply hnot
      intro j hj1 hjR
      have h2j : 2 * j ≤ t.card := by omega
      have hlt : (t ∩ blockUnion B j).card < t.card :=
        lt_of_le_of_lt (herase j hj1 hjR) (by omega)
      have hne' : (t \ (t ∩ blockUnion B j)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : t ⊆ t ∩ blockUnion B j := Finset.sdiff_eq_empty_iff_subset.mp hempty
        have := Finset.card_le_card hsub
        omega
      obtain ⟨p, hp⟩ := hne'
      have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
      have hpnot : p ∉ blockUnion B j :=
        fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hpt, h⟩)
      have hqnot : q ∉ blockUnion B j := fun hq =>
        hpnot (blockUnion_upward_closed hord hjR (htR hpt) hq (hqmin p hpt).le)
      have hinter : s ∩ blockUnion B j = t ∩ blockUnion B j := by
        rw [← hins]
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxj⟩
          · exact False.elim (hqnot hxj)
          · exact ⟨hx, hxj⟩
        · rintro ⟨hx, hxj⟩
          exact ⟨Or.inr hx, hxj⟩
      rw [hinter]
      exact herase j hj1 hjR
  have hmR : m ≤ R := by
    by_contra hgt
    push Not at hgt
    apply hnot
    intro k hk1 hkR
    exact hsmall_k k hk1 (lt_of_le_of_lt hkR hgt)
  have hfail_m : 2 * m ≤ (s ∩ blockUnion B m).card := by
    by_contra hle
    push Not at hle
    apply hnot
    intro k hk1 hkR
    by_cases hkm : k < m
    · exact hsmall_k k hk1 hkm
    · by_cases hkeq : k = m
      · subst hkeq; omega
      · have hle_card : (s ∩ blockUnion B k).card ≤ s.card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
  have hsub_m : s ⊆ blockUnion B m := by
    have heq : s ∩ blockUnion B m = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro p hp
    exact (mem_inter.mp (heq.symm ▸ hp)).2
  exact ⟨m, hm1, hmR, hcard_eq, hsub_m, hsmall_k⟩

private lemma cumulativeBrun_identity {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (S : Finset ℕ) (hSR : S ⊆ blockUnion B R) :
    (∑ s ∈ S.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) =
      (∏ p ∈ S, (1 - g p)) -
      ∑ s ∈ S.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ S.filter (fun p => ∀ x ∈ s, p < x), (1 - g p) := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
    have hbd0 : ¬ isBrunBd R B ∅ := by rintro ⟨hne, _⟩; exact Finset.not_nonempty_empty hne
    simp [Finset.filter_singleton, hchi0, hbd0]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let q := S.min' hne
    let S' := S.erase q
    have hqS : q ∈ S := Finset.min'_mem S hne
    have hqS' : q ∉ S' := Finset.notMem_erase q S
    have hS_eq : insert q S' = S := Finset.insert_erase hqS
    have hcard' : S'.card = n := by
      have h1 : (S.erase q).card = S.card - 1 := Finset.card_erase_of_mem hqS
      dsimp [S']
      omega
    have hS'R : S' ⊆ blockUnion B R := (Finset.erase_subset q S).trans hSR
    have hqmin : ∀ p ∈ S', q < p := by
      intro p hp
      have hpS := Finset.mem_of_mem_erase hp
      have hne' := (Finset.mem_erase.mp hp).1
      exact lt_of_le_of_ne (Finset.min'_le S p hpS) hne'.symm
    have hIH := ih S' hS'R hcard'
    rw [← hS_eq]
    have hLHS_split :
        (∑ s ∈ (insert q S').powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) =
        (1 - g q) * (∑ s ∈ S'.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) -
        ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
          ∏ p ∈ insert q s, g p := by
      rw [Finset.sum_filter, Finset.sum_powerset_insert hqS', ← Finset.sum_add_distrib]
      have hterm (s : Finset ℕ) (hs : s ∈ S'.powerset) :
          ((if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) +
           (if chiBrun R B (insert q s) then (-1 : ℝ) ^ (insert q s).card * ∏ p ∈ insert q s, g p else 0)) =
          (1 - g q) * (if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) -
          (if chiBrun R B s ∧ ¬ chiBrun R B (insert q s) then ∏ p ∈ insert q s, g p else 0) := by
        have hsS' : s ⊆ S' := mem_powerset.mp hs
        have hqs : q ∉ s := fun h => hqS' (hsS' h)
        by_cases hcs : chiBrun R B s
        · by_cases hcq : chiBrun R B (insert q s)
          · simp only [hcs, hcq, not_true_eq_false, and_false, ↓reduceIte, sub_zero,
              Finset.card_insert_of_notMem hqs, Finset.prod_insert hqs, pow_succ]
            ring
          · have hodd : ¬ Even s.card := by
              intro heven
              exact hcq (chiBrun_insert_min_even hord (hsS'.trans hS'R) hqs
                (fun p hp => hqmin p (hsS' hp)) hcs heven)
            have hpow : (-1 : ℝ) ^ s.card = -1 := by
              rw [Nat.not_even_iff_odd] at hodd
              exact hodd.neg_one_pow
            simp only [hcs, hcq, not_false_eq_true, and_self, ↓reduceIte, add_zero,
              Finset.prod_insert hqs, hpow]
            ring
        · have hcq : ¬ chiBrun R B (insert q s) :=
            fun h => hcs (chiBrun_subset (Finset.subset_insert q s) h)
          simp [hcs, hcq]
      calc
        (∑ s ∈ S'.powerset,
            ((if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) +
             (if chiBrun R B (insert q s) then
                (-1 : ℝ) ^ (insert q s).card * ∏ p ∈ insert q s, g p else 0)))
          = ∑ s ∈ S'.powerset,
              ((1 - g q) * (if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) -
               (if chiBrun R B s ∧ ¬ chiBrun R B (insert q s) then ∏ p ∈ insert q s, g p else 0)) :=
            Finset.sum_congr rfl hterm
        _ = (1 - g q) * (∑ s ∈ S'.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) -
            ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
              ∏ p ∈ insert q s, g p := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hLHS_split, hIH, Finset.prod_insert hqS']
    have hRHS_bd :
        (∑ s ∈ (insert q S').powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * ∏ p ∈ (insert q S').filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) =
        (1 - g q) * (∑ s ∈ S'.powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * ∏ p ∈ S'.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) +
        ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
          ∏ p ∈ insert q s, g p := by
      have hpart : (insert q S').powerset.filter (fun s => isBrunBd R B s) =
          (S'.powerset.filter (fun s => isBrunBd R B s)) ∪
          ((S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s))).image
            (insert q)) := by
        ext s
        simp only [mem_filter, mem_powerset, mem_union, mem_image]
        constructor
        · rintro ⟨hs, hbd⟩
          by_cases hqs : q ∈ s
          · right
            refine ⟨s.erase q, ⟨?_, ?_, ?_⟩, Finset.insert_erase hqs⟩
            · intro p hp
              have hpS := hs (Finset.mem_of_mem_erase hp)
              exact (mem_insert.mp hpS).resolve_left (Finset.mem_erase.mp hp).1
            · obtain ⟨hne', _, her⟩ := hbd
              have hmin_eq : s.min' hne' = q := by
                apply le_antisymm (Finset.min'_le s q hqs)
                refine Finset.le_min' s hne' q (fun p hp => ?_)
                rcases mem_insert.mp (hs hp) with rfl | hp'
                · exact le_rfl
                · exact (hqmin p hp').le
              rwa [hmin_eq] at her
            · rw [Finset.insert_erase hqs]
              exact hbd.choose_spec.1
          · left
            refine ⟨fun p hp => (mem_insert.mp (hs hp)).resolve_left (fun h => hqs (h ▸ hp)), hbd⟩
        · rintro (⟨hs, hbd⟩ | ⟨t, ⟨ht, hct, hncq⟩, rfl⟩)
          · exact ⟨hs.trans (Finset.subset_insert q S'), hbd⟩
          · refine ⟨Finset.insert_subset_insert q ht, ?_⟩
            have hne' : (insert q t).Nonempty := Finset.insert_nonempty q t
            have hqt : q ∉ t := fun h => hqS' (ht h)
            have hmin_eq : (insert q t).min' hne' = q := by
              apply le_antisymm (Finset.min'_le _ q (mem_insert_self q t))
              refine Finset.le_min' _ hne' q (fun p hp => ?_)
              rcases mem_insert.mp hp with rfl | hp'
              · exact le_rfl
              · exact (hqmin p (ht hp')).le
            refine ⟨hne', hncq, ?_⟩
            rw [hmin_eq, Finset.erase_insert hqt]
            exact hct
      have hdisj : Disjoint (S'.powerset.filter (fun s => isBrunBd R B s))
          ((S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s))).image
            (insert q)) := by
        refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
        obtain ⟨t, _, rfl⟩ := mem_image.mp hs2
        have hsub : insert q t ⊆ S' := mem_powerset.mp (mem_filter.mp hs1).1
        exact hqS' (hsub (mem_insert_self q t))
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsS' : s ⊆ S' := mem_powerset.mp (mem_filter.mp hs).1
        have hbd := (mem_filter.mp hs).2
        have hqlt : ∀ x ∈ s, q < x := fun x hx => hqmin x (hsS' hx)
        have hfilt : (insert q S').filter (fun p => ∀ x ∈ s, p < x) =
            insert q (S'.filter (fun p => ∀ x ∈ s, p < x)) := by
          ext p
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hp, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hp, hlt⟩
          · rintro (rfl | ⟨hp, hlt⟩)
            · exact ⟨Or.inl rfl, hqlt⟩
            · exact ⟨Or.inr hp, hlt⟩
        have hqnot : q ∉ S'.filter (fun p => ∀ x ∈ s, p < x) :=
          fun h => hqS' (mem_filter.mp h).1
        rw [hfilt, Finset.prod_insert hqnot]
        ring
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hfilt_empty : (insert q S').filter (fun p => ∀ x ∈ insert q t, p < x) = ∅ := by
            ext p
            simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
            intro hp hlt
            have hpq : p < q := hlt q (Or.inl rfl)
            rcases hp with rfl | hp'
            · exact lt_irrefl q hpq
            · exact absurd (hqmin p hp') (not_lt.mpr hpq.le)
          rw [hfilt_empty, Finset.prod_empty, mul_one]
        · intro t1 ht1 t2 ht2 heq
          have h1 : q ∉ t1 := fun h => hqS' (mem_powerset.mp (mem_filter.mp ht1).1 h)
          have h2 : q ∉ t2 := fun h => hqS' (mem_powerset.mp (mem_filter.mp ht2).1 h)
          have := congrArg (fun u : Finset ℕ => u.erase q) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hRHS_bd]
    ring

private lemma cumulativeBrun_sieve_le {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (M : Finset ℕ) (hMR : M ⊆ blockUnion B R) :
    (∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card) ≤
      if M = ∅ then 1 else 0 := by
  have hid := cumulativeBrun_identity hord (fun _ => (1 : ℝ)) M hMR
  have h1 : (∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ _p ∈ s, (1 : ℝ)) =
      ∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card := by
    refine Finset.sum_congr rfl fun s _ => by simp
  have h2 : (∏ _p ∈ M, ((1 : ℝ) - 1)) = if M = ∅ then 1 else 0 := by
    by_cases hM : M = ∅
    · subst hM; simp
    · rw [ite_eq_right hM]
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      exact Finset.prod_eq_zero hp (sub_self 1)
  have h3 : 0 ≤ ∑ s ∈ M.powerset.filter (fun s => isBrunBd R B s),
      (∏ _p ∈ s, (1 : ℝ)) * ∏ _p ∈ M.filter (fun p => ∀ x ∈ s, p < x), ((1 : ℝ) - 1) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg (by simp) (Finset.prod_nonneg fun _ _ => by norm_num)
  rw [h1, h2] at hid
  linarith

/-! #### Ballot DP and 5-line exponential-tilt telescoping bound -/

private noncomputable def ballotDP (S0 S : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
      if n ≤ 2 * k + 1 then
        ∑ c ∈ Finset.range (n + 1),
          ballotDP S0 S k (n - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)
      else 0

private noncomputable def ballotBd (S0 S : ℝ) (k : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (2 * (k + 1) + 1),
    ballotDP S0 S k (2 * (k + 1) - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)

private lemma ballotDP_nonneg {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) (k n : ℕ) :
    0 ≤ ballotDP S0 S k n := by
  induction k generalizing n with
  | zero =>
    unfold ballotDP
    split_ifs <;> norm_num
  | succ k ih =>
    unfold ballotDP
    by_cases hn : n ≤ 2 * k + 1
    · rw [ite_eq_left hn]
      refine Finset.sum_nonneg fun c _ => ?_
      have hbase : 0 ≤ if k = 0 then S0 else S := by split_ifs <;> assumption
      exact div_nonneg (mul_nonneg (ih _) (pow_nonneg hbase c)) (Nat.cast_nonneg _)
    · rw [ite_eq_right hn]

private lemma ballotDP_eq_zero_of_ge {S0 S : ℝ} (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ballotDP S0 S k n = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold ballotDP
    rw [ite_eq_right (by omega)]

private def validPrefix (B : ℕ → Finset ℕ) (k n : ℕ) (s : Finset ℕ) : Prop :=
  s.card = n ∧ ∀ j, 1 ≤ j → j ≤ k → (s ∩ blockUnion B j).card ≤ 2 * j - 1

private lemma ballot_sum_split {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (_hg : ∀ p, 0 ≤ g p) (k n : ℕ) (hk : k < R) :
    (∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p) =
      ∑ c ∈ Finset.range (n + 1),
        (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (n - c)),
          ∏ p ∈ s1, g p) * elemSym (B k) g c := by
  have hdisj : Disjoint (blockUnion B k) (B k) := blockUnion_disjoint_block hord hk
  let LHS := (blockUnion B (k + 1)).powerset.filter (validPrefix B k n)
  have hpart : (∑ s ∈ LHS, ∏ p ∈ s, g p) =
      ∑ c ∈ Finset.range (n + 1),
        ∑ s ∈ LHS.filter (fun s => (s ∩ B k).card = c), ∏ p ∈ s, g p := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hs
        have hle : (s ∩ B k).card ≤ n := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := B k))
          have hc := (mem_filter.mp hs).2.1
          omega
        exact ⟨(s ∩ B k).card, by omega, hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩
        exact hs
    · intro c1 _ c2 _ hne
      refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn : c ≤ n := by have := mem_range.mp hc; omega
  let A1 := (blockUnion B k).powerset.filter (validPrefix B k (n - c))
  let A2 := (B k).powersetCard c
  rw [elemSym, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s ∩ blockUnion B k, s ∩ B k)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsL, hsc⟩ := mem_filter.mp hs
    obtain ⟨hsp, hcard, hchi⟩ := mem_filter.mp hsL
    have hsub : s ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp hsp
    have hunion : s = (s ∩ blockUnion B k) ∪ (s ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hsub).symm
    have hdisj_s : Disjoint (s ∩ blockUnion B k) (s ∩ B k) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_sum : (s ∩ blockUnion B k).card + (s ∩ B k).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj_s, ← hunion, hcard]
    refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right,
      ⟨show (s ∩ blockUnion B k).card = n - c by omega, fun j hj1 hjk => ?_⟩⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hsc⟩⟩
    have hinter : (s ∩ blockUnion B k) ∩ blockUnion B j = s ∩ blockUnion B j := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (blockUnion_mono B hjk)]
    rw [hinter]
    exact hchi j hj1 hjk
  · intro s1 hs1 s2 hs2 heq
    have hsub1 : s1 ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs1).1).1
    have hsub2 : s2 ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs2).1).1
    have hu1 : s1 = (s1 ∩ blockUnion B k) ∪ (s1 ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub1).symm
    have hu2 : s2 = (s2 ∩ blockUnion B k) ∪ (s2 ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub2).symm
    rw [hu1, hu2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1sub, h1card, h1chi⟩ := mem_filter.mp hp1
    obtain ⟨h2sub, h2card⟩ := Finset.mem_powersetCard.mp hp2
    have h1s : p.1 ⊆ blockUnion B k := mem_powerset.mp h1sub
    have hdisj_p : Disjoint p.1 p.2 := hdisj.mono h1s h2sub
    have hi1 : (p.1 ∪ p.2) ∩ blockUnion B k = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1s,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h2sub),
        Finset.union_empty]
    have hi2 : (p.1 ∪ p.2) ∩ B k = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1s),
        Finset.empty_union]
    refine ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ⟨?_, ?_⟩⟩, ?_⟩,
      Prod.ext hi1 hi2⟩
    · rw [blockUnion_succ]
      exact Finset.union_subset_union h1s h2sub
    · rw [Finset.card_union_of_disjoint hdisj_p, h1card, h2card]; omega
    · intro j hj1 hjk
      have hinter : (p.1 ∪ p.2) ∩ blockUnion B j = p.1 ∩ blockUnion B j := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.symm.mono h2sub (blockUnion_mono B hjk)),
          Finset.union_empty]
      rw [hinter]
      exact h1chi j hj1 hjk
    · rw [hi2]; exact h2card
  · intro s hs
    have hsub : s ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
    have hu : s = (s ∩ blockUnion B k) ∪ (s ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub).symm
    have hdisj_s : Disjoint (s ∩ blockUnion B k) (s ∩ B k) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    nth_rw 1 [hu]
    exact Finset.prod_union hdisj_s

private lemma sum_valid_le_ballotDP {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S)
    (hB0 : (∑ p ∈ B 0, g p) ≤ S0) (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ S) :
    ∀ k, k ≤ R → ∀ n,
      (∑ s ∈ (blockUnion B k).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p) ≤
        ballotDP S0 S k n := by
  intro k
  induction k with
  | zero =>
    intro _ n
    have hU0 : blockUnion B 0 = ∅ := by simp [blockUnion]
    rw [hU0]
    unfold ballotDP
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl]
      have hfilt : ((∅ : Finset ℕ).powerset.filter (validPrefix B 0 0)) = {∅} := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, Finset.subset_empty, mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, Finset.card_empty, fun j hj1 hj0 => by omega⟩
      rw [hfilt]
      simp
    · rw [ite_eq_right hn]
      have hempty : ((∅ : Finset ℕ).powerset.filter (validPrefix B 0 n)) = ∅ := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, Finset.subset_empty, notMem_empty,
          iff_false, not_and]
        rintro rfl hcard _
        exact hn (by simpa using hcard.symm)
      rw [hempty, Finset.sum_empty]
  | succ k ih =>
    intro hkR n
    unfold ballotDP
    by_cases hn : n ≤ 2 * k + 1
    · rw [ite_eq_left hn]
      have hsub : (blockUnion B (k + 1)).powerset.filter (validPrefix B (k + 1) n) ⊆
          (blockUnion B (k + 1)).powerset.filter (validPrefix B k n) := by
        intro s hs
        obtain ⟨hsp, hc, hchi⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨hsp, hc, fun j hj1 hjk => hchi j hj1 (by omega)⟩
      calc
        _ ≤ ∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _)
        _ = ∑ c ∈ Finset.range (n + 1),
              (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (n - c)),
                ∏ p ∈ s1, g p) * elemSym (B k) g c :=
            ballot_sum_split hord g hg k n (by omega)
        _ ≤ ∑ c ∈ Finset.range (n + 1),
              ballotDP S0 S k (n - c) * ((if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have h1 := ih (by omega) (n - c)
            have h2 := elemSym_le_pow_div_fact (B k) g (fun p _ => hg p) c
            have hBk_le : (∑ p ∈ B k, g p) ≤ if k = 0 then S0 else S := by
              by_cases hk0 : k = 0
              · subst hk0; simpa using hB0
              · rw [ite_eq_right hk0]; exact hBk k (by omega) (by omega)
            have h3 : (∑ p ∈ B k, g p) ^ c / (c.factorial : ℝ) ≤
                (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg _) hBk_le c)
                (Nat.cast_nonneg _)
            have hnn1 : 0 ≤ elemSym (B k) g c := elemSym_nonneg _ _ (fun p _ => hg p) c
            have hnn2 : 0 ≤ ballotDP S0 S k (n - c) := ballotDP_nonneg hS0 hS k (n - c)
            exact mul_le_mul h1 (h2.trans h3) hnn1 hnn2
        _ = ∑ c ∈ Finset.range (n + 1),
              ballotDP S0 S k (n - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right hn]
      have hempty : (blockUnion B (k + 1)).powerset.filter (validPrefix B (k + 1) n) = ∅ := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
        intro hsp hcard hchi
        have hself := hchi (k + 1) (by omega) le_rfl
        rw [Finset.inter_eq_left.mpr hsp, hcard] at hself
        omega
      rw [hempty, Finset.sum_empty]

private lemma sum_bd_layer_le_ballotBd {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S)
    (hB0 : (∑ p ∈ B 0, g p) ≤ S0) (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ S)
    {k : ℕ} (hk : k < R) :
    (∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k (2 * (k + 1))),
        ∏ p ∈ s, g p) ≤ ballotBd S0 S k := by
  rw [ballot_sum_split hord g hg k (2 * (k + 1)) hk]
  unfold ballotBd
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 := sum_valid_le_ballotDP hord g hg hS0 hS hB0 hBk k (by omega) (2 * (k + 1) - c)
  have h2 := elemSym_le_pow_div_fact (B k) g (fun p _ => hg p) c
  have hBk_le : (∑ p ∈ B k, g p) ≤ if k = 0 then S0 else S := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using hB0
    · rw [ite_eq_right hk0]; exact hBk k (by omega) hk
  have h3 : (∑ p ∈ B k, g p) ^ c / (c.factorial : ℝ) ≤
      (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg _) hBk_le c)
      (Nat.cast_nonneg _)
  have hnn1 : 0 ≤ elemSym (B k) g c := elemSym_nonneg _ _ (fun p _ => hg p) c
  have hnn2 : 0 ≤ ballotDP S0 S k (2 * (k + 1) - c) := ballotDP_nonneg hS0 hS k _
  calc
    (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (2 * (k + 1) - c)), ∏ p ∈ s1, g p) *
        elemSym (B k) g c
      ≤ ballotDP S0 S k (2 * (k + 1) - c) * ((if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)) :=
        mul_le_mul h1 (h2.trans h3) hnn1 hnn2
    _ = ballotDP S0 S k (2 * (k + 1) - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) := by
        ring

private noncomputable def ballotPot (S0 S : ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 * k), ballotDP S0 S k n * (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * k)

private lemma ballotPot_nonneg {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) (k : ℕ) :
    0 ≤ ballotPot S0 S k :=
  div_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (ballotDP_nonneg hS0 hS k n) (by positivity))
    (by positivity)

private lemma ballot_tilt_step {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) {k : ℕ} (hk : 1 ≤ k) :
    ballotBd S0 S k + ballotPot S0 S (k + 1) ≤
      (Real.exp (5 * S) / 25) * ballotPot S0 S k := by
  have hk0 : k ≠ 0 := by omega
  have hcombine : ballotBd S0 S k + ballotPot S0 S (k + 1) =
      (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * (k + 1)) := by
    rw [Finset.sum_range_succ, add_div]
    have hlast : (∑ c ∈ Finset.range (2 * (k + 1) + 1),
        ballotDP S0 S k (2 * (k + 1) - c) * S ^ c / (c.factorial : ℝ)) * (5 : ℝ) ^ (2 * (k + 1)) /
        (5 : ℝ) ^ (2 * (k + 1)) = ballotBd S0 S k := by
      rw [mul_div_cancel_right₀ _ (by positivity)]
      unfold ballotBd
      refine Finset.sum_congr rfl fun c _ => by rw [ite_eq_right hk0]
    rw [hlast, add_comm]
    congr 1
    unfold ballotPot
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ 2 * k + 1 := by have := mem_range.mp hn; omega
    have hdp_eq : ballotDP S0 S (k + 1) n =
        ∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ) := by
      rw [ballotDP, ite_eq_left hn_le]
      refine Finset.sum_congr rfl fun c _ => by rw [ite_eq_right hk0]
    rw [hdp_eq]
  rw [hcombine]
  have hnum_le :
      (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) ≤
      (∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) * Real.exp (5 * S) := by
    have hprod_expand :
        (∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) *
        (∑ c ∈ Finset.range (2 * (k + 1) + 1), (5 * S) ^ c / (c.factorial : ℝ)) =
        ∑ mc ∈ Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1),
          (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun mc _ => ?_
      rw [mul_pow, pow_add]
      ring
    have hdouble_le :
        (∑ n ∈ Finset.range (2 * (k + 1) + 1),
          (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
            (5 : ℝ) ^ n) ≤
        ∑ mc ∈ Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1),
          (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
      let pairs := (Finset.range (2 * (k + 1) + 1)).sigma (fun n => Finset.range (n + 1))
      have hlhs_eq :
          (∑ n ∈ Finset.range (2 * (k + 1) + 1),
            (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
              (5 : ℝ) ^ n) =
          ∑ p ∈ pairs,
            (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      rw [hlhs_eq]
      let pairs' := pairs.filter (fun p => p.1 - p.2 < 2 * k)
      have hfilt_eq :
          (∑ p ∈ pairs, (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1) =
          ∑ p ∈ pairs', (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hlt
        · rfl
        · push Not at hlt
          rw [ballotDP_eq_zero_of_ge k (p.1 - p.2) hk hlt, zero_mul, zero_div, zero_mul]
      rw [hfilt_eq]
      have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.1 - p.2, p.2)) (pairs' : Set (Σ _ : ℕ, ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have h1le : p1.2 ≤ p1.1 := by
          have := (Finset.mem_sigma.mp (mem_filter.mp hp1).1).2
          have := mem_range.mp this
          omega
        have h2le : p2.2 ≤ p2.1 := by
          have := (Finset.mem_sigma.mp (mem_filter.mp hp2).1).2
          have := mem_range.mp this
          omega
        have hfst : p1.1 - p1.2 = p2.1 - p2.2 := (Prod.mk.inj heq).1
        have hsnd : p1.2 = p2.2 := (Prod.mk.inj heq).2
        have h1eq : p1.1 = p2.1 := by omega
        cases p1; cases p2
        simp only at h1eq hsnd
        subst h1eq; subst hsnd; rfl
      have himg_sub : pairs'.image (fun p => (p.1 - p.2, p.2)) ⊆
          Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1) := by
        intro mc hmc
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hmc
        obtain ⟨hps, hlt⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hps
        have hn := mem_range.mp hp1
        have hc := mem_range.mp hp2
        exact Finset.mem_product.mpr ⟨mem_range.mpr hlt, mem_range.mpr (by omega)⟩
      have hsum_img :
          (∑ p ∈ pairs', (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1) =
          ∑ mc ∈ pairs'.image (fun p => (p.1 - p.2, p.2)),
            (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hle : p.2 ≤ p.1 := by
          have := mem_range.mp (Finset.mem_sigma.mp (mem_filter.mp hp).1).2
          omega
        rw [Nat.sub_add_cancel hle]
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun mc _ _ =>
        mul_nonneg (div_nonneg (mul_nonneg (ballotDP_nonneg hS0 hS k mc.1) (pow_nonneg hS mc.2))
          (Nat.cast_nonneg _)) (by positivity))
    have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 5 * S by linarith) (2 * (k + 1) + 1)
    have hnn : 0 ≤ ∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (ballotDP_nonneg hS0 hS k m) (by positivity)
    exact hdouble_le.trans (hprod_expand ▸ mul_le_mul_of_nonneg_left hexp hnn)
  calc
    (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * (k + 1))
      ≤ ((∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) * Real.exp (5 * S)) /
          (5 : ℝ) ^ (2 * (k + 1)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = (Real.exp (5 * S) / 25) * ballotPot S0 S k := by
        unfold ballotPot
        have hpow : (5 : ℝ) ^ (2 * (k + 1)) = 25 * (5 : ℝ) ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
        rw [hpow]
        ring

private lemma numerical_exp_bounds :
    Real.log (25 / 12 : ℝ) ≤ 734 / 1000 ∧
    Real.log (5 / 3 : ℝ) ≤ 511 / 1000 ∧
    Real.exp (2 / 1000 : ℝ) ≤ 1003 / 1000 ∧
    Real.exp (513 / 1000 : ℝ) ≤ (5 / 3 : ℝ) * (1003 / 1000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 734 / 1000) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 511 / 1000) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound (x := (2 / 1000 : ℝ)) (n := 3) (by norm_num) (by decide)
    have h2 := (abs_le.mp h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  · have h := Real.exp_bound (x := (513 / 1000 : ℝ)) (n := 6) (by norm_num) (by decide)
    have h2 := (abs_le.mp h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith

private lemma ballot_telescope_bound (R : ℕ) :
    let S0 : ℝ := 736 / 1000
    let S : ℝ := 513 / 1000
    let eS0 : ℝ := (25 / 12 : ℝ) * (1003 / 1000)
    let eS : ℝ := (5 / 3 : ℝ) * (1003 / 1000)
    (∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k)) ≤ 95 / 100 := by
  intro S0 S eS0 eS
  have hS0 : (0 : ℝ) ≤ S0 := by dsimp [S0]; norm_num
  have hS : (0 : ℝ) ≤ S := by dsimp [S]; norm_num
  have heS0 : (0 : ℝ) ≤ eS0 := by dsimp [eS0]; norm_num
  have heS : (0 : ℝ) ≤ eS := by dsimp [eS]; norm_num
  have hnum := numerical_exp_bounds
  have hexp5 : Real.exp (5 * S) ≤ eS ^ 5 := by
    have heq : Real.exp (5 * S) = (Real.exp S) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos S).le hnum.2.2.2 5
  let rho : ℝ := eS ^ 6 / 25
  have hrho_le1 : rho ≤ 1 := by dsimp [rho, eS]; norm_num
  let Bpot : ℕ → ℝ := fun k => ballotPot S0 S k * (eS0 * eS ^ (k - 1))
  have hBpot_nn (k : ℕ) : 0 ≤ Bpot k :=
    mul_nonneg (ballotPot_nonneg hS0 hS k) (mul_nonneg heS0 (pow_nonneg heS _))
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ballotBd S0 S k * (eS0 * eS ^ k) + Bpot (k + 1) ≤ rho * Bpot k := by
    intro k hk
    have h1 := ballot_tilt_step hS0 hS hk
    have h2 : ballotBd S0 S k + ballotPot S0 S (k + 1) ≤ (eS ^ 5 / 25) * ballotPot S0 S k := by
      have hdiv : Real.exp (5 * S) / 25 ≤ eS ^ 5 / 25 :=
        div_le_div_of_nonneg_right hexp5 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hdiv (ballotPot_nonneg hS0 hS k)
      exact h1.trans hmul
    have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ eS0 * eS ^ k by positivity)
    have hsub : k = (k - 1) + 1 := by omega
    calc
      ballotBd S0 S k * (eS0 * eS ^ k) + Bpot (k + 1)
        = (ballotBd S0 S k + ballotPot S0 S (k + 1)) * (eS0 * eS ^ k) := by
            dsimp [Bpot]; ring
      _ ≤ (eS ^ 5 / 25) * ballotPot S0 S k * (eS0 * eS ^ k) := hmul
      _ = rho * Bpot k := by
            dsimp [rho, Bpot]
            nth_rw 2 [hsub]
            rw [pow_succ]
            ring
  have htele : ∀ m : ℕ, 2 ≤ m →
      (∑ k ∈ Finset.Ico 1 m, ballotBd S0 S k * (eS0 * eS ^ k)) + Bpot m ≤ rho * Bpot 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton]
      exact hstep 1 le_rfl
    | succ m hm ih =>
      have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hnot : m ∉ Finset.Ico 1 m := by simp
      rw [hIco, Finset.sum_insert hnot]
      have hs := hstep m (by omega)
      have hr : rho * Bpot m ≤ Bpot m := mul_le_of_le_one_left (hBpot_nn m) hrho_le1
      linarith
  have hbd0 : ballotBd S0 S 0 = S0 ^ 2 / 2 := by
    unfold ballotBd
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ballotDP, Nat.factorial]
    norm_num
  have hB1 : Bpot 1 = (1 / 25 + S0 / 5) * eS0 := by
    dsimp [Bpot]
    unfold ballotPot
    rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : ballotDP S0 S 1 0 = 1 := by
      rw [ballotDP, ite_eq_left (by decide), Finset.sum_range_one]
      simp [ballotDP]
    have hd1 : ballotDP S0 S 1 1 = S0 := by
      rw [ballotDP, ite_eq_left (by decide), Finset.sum_range_succ, Finset.sum_range_one]
      simp [ballotDP, Nat.factorial]
    rw [hd0, hd1]
    ring
  have hnum_final : (S0 ^ 2 / 2) * eS0 + rho * ((1 / 25 + S0 / 5) * eS0) ≤ 95 / 100 := by
    dsimp [S0, rho, eS0, eS]
    norm_num
  by_cases hR0 : R = 0
  · subst hR0; norm_num
  · by_cases hR1 : R = 1
    · subst hR1
      rw [Finset.sum_range_one, pow_zero, mul_one, hbd0]
      have hnn : 0 ≤ rho * ((1 / 25 + S0 / 5) * eS0) := by
        dsimp [rho, S0, eS0, eS]; positivity
      linarith
    · have hR2 : 2 ≤ R := by omega
      have hsplit : Finset.range R = insert 0 (Finset.Ico 1 R) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      have h0not : 0 ∉ Finset.Ico 1 R := by simp
      rw [hsplit, Finset.sum_insert h0not, pow_zero, mul_one, hbd0]
      have ht := htele R hR2
      have hBR := hBpot_nn R
      rw [hB1] at ht
      linarith

private lemma inv_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u)⁻¹ ≤ Real.exp (u + 2 * u ^ 2) := by
  have h1u : 0 < 1 - u := by linarith
  have hmul : 1 ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u + 2 * u ^ 2 by positivity) 2
    have hexp : 1 + (u + 2 * u ^ 2) ≤ Real.exp (u + 2 * u ^ 2) := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpoly : 1 ≤ (1 - u) * (1 + (u + 2 * u ^ 2)) := by
      have hid : (1 - u) * (1 + (u + 2 * u ^ 2)) - 1 = u ^ 2 * (1 - 2 * u) := by ring
      have hnn : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1u.le)
  exact inv_le_of_inv_le₀ (Real.exp_pos _) (by
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith)

private lemma cumulativeBrun_main_lower {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p ∈ blockUnion B R, g p ≤ 1 / 2)
    (hS0 : (∑ p ∈ B 0, g p) ≤ 736 / 1000)
    (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ 513 / 1000)
    (hV0 : (∏ p ∈ B 0, (1 - g p)⁻¹) ≤ (25 / 12 : ℝ) * (1003 / 1000))
    (hVk : ∀ j, 1 ≤ j → j < R → (∏ p ∈ B j, (1 - g p)⁻¹) ≤ (5 / 3 : ℝ) * (1003 / 1000)) :
    (1 / 20 : ℝ) * (∏ p ∈ blockUnion B R, (1 - g p)) ≤
      ∑ s ∈ (blockUnion B R).powerset.filter (chiBrun R B),
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p := by
  let P := blockUnion B R
  let V := ∏ p ∈ P, (1 - g p)
  have hV_pos : 0 < V := Finset.prod_pos fun p hp => by linarith [hg1 p hp]
  have hid := cumulativeBrun_identity hord g P Subset.rfl
  rw [hid]
  let S0 : ℝ := 736 / 1000
  let S : ℝ := 513 / 1000
  let eS0 : ℝ := (25 / 12 : ℝ) * (1003 / 1000)
  let eS : ℝ := (5 / 3 : ℝ) * (1003 / 1000)
  have hprod_inv_U : ∀ m : ℕ, 1 ≤ m → m ≤ R →
      (∏ p ∈ blockUnion B m, (1 - g p)⁻¹) ≤ eS0 * eS ^ (m - 1) := by
    intro m hm1 hmR
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hU1 : blockUnion B 1 = B 0 := by simp [blockUnion]
      rw [hU1, Nat.sub_self, pow_zero, mul_one]
      exact hV0
    | succ m hm1 ih =>
      rw [blockUnion_succ, Finset.prod_union (blockUnion_disjoint_block hord (by omega))]
      have h1 := ih (by omega)
      have h2 := hVk m hm1 (by omega)
      have hnn1 : 0 ≤ ∏ p ∈ blockUnion B m, (1 - g p)⁻¹ :=
        Finset.prod_nonneg fun p hp =>
          inv_nonneg.mpr (by linarith [hg1 p (blockUnion_mono B (by omega) hp)])
      have hnn2 : 0 ≤ ∏ p ∈ B m, (1 - g p)⁻¹ :=
        Finset.prod_nonneg fun p hp =>
          inv_nonneg.mpr (by
            have : p ∈ blockUnion B R := mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), hp⟩
            linarith [hg1 p this])
      calc
        _ ≤ (eS0 * eS ^ (m - 1)) * eS := mul_le_mul h1 h2 hnn2 (by dsimp [eS0, eS]; positivity)
        _ = eS0 * eS ^ ((m + 1) - 1) := by
            have : (m + 1) - 1 = (m - 1) + 1 := by omega
            rw [this, pow_succ]
            ring
  have hbd_factor : ∀ s ∈ P.powerset.filter (fun s => isBrunBd R B s), ∀ m : ℕ,
      1 ≤ m → m ≤ R → s ⊆ blockUnion B m →
      (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤ V * (eS0 * eS ^ (m - 1)) := by
    intro s _ m hm1 hmR hsm
    have hsub : P \ blockUnion B m ⊆ P.filter (fun p => ∀ x ∈ s, p < x) := by
      intro p hp
      obtain ⟨hpP, hpnot⟩ := Finset.mem_sdiff.mp hp
      refine mem_filter.mpr ⟨hpP, fun x hx => ?_⟩
      obtain ⟨j1, hj1, hxj1⟩ := mem_biUnion.mp (hsm hx)
      obtain ⟨j2, hj2, hpj2⟩ := mem_biUnion.mp hpP
      have hj1m : j1 < m := mem_range.mp hj1
      have hj2R : j2 < R := mem_range.mp hj2
      have hj_lt : j1 < j2 := by
        by_contra hle
        push Not at hle
        exact hpnot (mem_biUnion.mpr ⟨j2, mem_range.mpr (lt_of_le_of_lt hle hj1m), hpj2⟩)
      exact hord j1 j2 hj_lt hj2R x hxj1 p hpj2
    have hprod_le : (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤
        ∏ p ∈ P \ blockUnion B m, (1 - g p) := by
      have hdisj : Disjoint (P \ blockUnion B m)
          (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) := Finset.disjoint_sdiff
      have hunion : (P \ blockUnion B m) ∪
          (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) =
          P.filter (fun p => ∀ x ∈ s, p < x) := Finset.union_sdiff_of_subset hsub
      rw [← hunion, Finset.prod_union hdisj]
      have hnn : 0 ≤ ∏ p ∈ P \ blockUnion B m, (1 - g p) :=
        Finset.prod_nonneg fun p hp => by linarith [hg1 p (Finset.mem_sdiff.mp hp).1]
      have hle1 : ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m), (1 - g p) ≤ 1 := by
        have := prod_one_sub_mem_unit (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) g
          (fun p hp => ⟨hg0 p, by linarith [hg1 p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1]⟩)
        exact this.2
      exact mul_le_of_le_one_right hnn hle1
    have hV_eq : (∏ p ∈ P \ blockUnion B m, (1 - g p)) = V * ∏ p ∈ blockUnion B m, (1 - g p)⁻¹ := by
      have hUsub : blockUnion B m ⊆ P := blockUnion_mono B hmR
      have hsplit : (∏ p ∈ P \ blockUnion B m, (1 - g p)) * (∏ p ∈ blockUnion B m, (1 - g p)) = V := by
        rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hUsub]
      have hne : (∏ p ∈ blockUnion B m, (1 - g p)) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun p hp => by linarith [hg1 p (hUsub hp)])
      rw [Finset.prod_inv_distrib, ← hsplit, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    calc
      (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p))
        ≤ ∏ p ∈ P \ blockUnion B m, (1 - g p) := hprod_le
      _ = V * ∏ p ∈ blockUnion B m, (1 - g p)⁻¹ := hV_eq
      _ ≤ V * (eS0 * eS ^ (m - 1)) := mul_le_mul_of_nonneg_left (hprod_inv_U m hm1 hmR) hV_pos.le
  have hbd_sum_le :
      (∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤
      V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) := by
    let layer (k : ℕ) : Finset (Finset ℕ) :=
      (blockUnion B (k + 1)).powerset.filter (validPrefix B k (2 * (k + 1)))
    have hbd_sub : P.powerset.filter (fun s => isBrunBd R B s) ⊆
        (Finset.range R).biUnion layer := by
      intro s hs
      obtain ⟨hsp, hbd⟩ := mem_filter.mp hs
      obtain ⟨m, hm1, hmR, hcard, hsub_m, hsmall⟩ := isBrunBd_spec hord (mem_powerset.mp hsp) hbd
      refine mem_biUnion.mpr ⟨m - 1, mem_range.mpr (by omega), ?_⟩
      have hm_eq : (m - 1) + 1 = m := by omega
      refine mem_filter.mpr ⟨mem_powerset.mpr (hm_eq.symm ▸ hsub_m), ⟨by omega, ?_⟩⟩
      intro j hj1 hjm
      exact hsmall j hj1 (by omega)
    have hdisj_layers : Set.PairwiseDisjoint (Finset.range R : Set ℕ) layer := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
      have c1 := (mem_filter.mp hs1).2.1
      have c2 := (mem_filter.mp hs2).2.1
      omega
    have hterm_le : ∀ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p) ≤
        (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) := by
      intro s hs
      obtain ⟨hsp, hbd⟩ := mem_filter.mp hs
      obtain ⟨m, hm1, hmR, hcard, hsub_m, _⟩ := isBrunBd_spec hord (mem_powerset.mp hsp) hbd
      have hdiv : s.card / 2 = m := by omega
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left (hbd_factor s hs m hm1 hmR hsub_m)
        (Finset.prod_nonneg fun p _ => hg0 p)
    calc
      (∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
          (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p))
        ≤ ∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ s ∈ (Finset.range R).biUnion layer,
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbd_sub (fun s _ _ =>
            mul_nonneg (Finset.prod_nonneg fun p _ => hg0 p)
              (mul_nonneg hV_pos.le (by dsimp [eS0, eS]; positivity)))
      _ = ∑ k ∈ Finset.range R, ∑ s ∈ layer k,
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) :=
          Finset.sum_biUnion hdisj_layers
      _ = ∑ k ∈ Finset.range R, (∑ s ∈ layer k, ∏ p ∈ s, g p) * (V * (eS0 * eS ^ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hc : s.card = 2 * (k + 1) := (mem_filter.mp hs).2.1
          have hdiv : s.card / 2 - 1 = k := by omega
          rw [hdiv]
      _ ≤ ∑ k ∈ Finset.range R, ballotBd S0 S k * (V * (eS0 * eS ^ k)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkR : k < R := mem_range.mp hk
          have hlayer := sum_bd_layer_le_ballotBd hord g hg0 (by norm_num : (0 : ℝ) ≤ S0)
            (by norm_num : (0 : ℝ) ≤ S) hS0 hBk hkR
          exact mul_le_mul_of_nonneg_right hlayer
            (mul_nonneg hV_pos.le (by dsimp [eS0, eS]; positivity))
      _ = V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have htele : (∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k)) ≤ 95 / 100 :=
    ballot_telescope_bound R
  have hbd_95 : V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) ≤ V * (95 / 100) :=
    mul_le_mul_of_nonneg_left htele hV_pos.le
  have hbd_tot := hbd_sum_le.trans hbd_95
  have hsub := sub_le_sub_left hbd_tot V
  have hring : (1 / 20 : ℝ) * V = V - V * (95 / 100) := by ring
  rw [hring]
  exact hsub

private lemma chiBrun_prod_le {R : ℕ} (hR : 1 ≤ R) {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {z0 : ℝ} (hz0 : 1 < z0)
    (e : ℕ → ℝ) (he0 : e 0 = 1) (he_pos : ∀ j, 0 < e j)
    (he_dec : ∀ j, e (j + 1) ≤ e j)
    (he_sum : (∑ j ∈ Finset.range (R - 1), e (j + 1)) ≤ 6 / 5)
    (hB_hi : ∀ j < R, ∀ p ∈ B j, 1 ≤ p ∧ (p : ℝ) ≤ z0 ^ e j)
    {s : Finset ℕ} (hsR : s ⊆ blockUnion B R) (hchi : chiBrun R B s) :
    (∏ p ∈ s, (p : ℝ)) ≤ z0 ^ (17 / 5 : ℝ) := by
  classical
  have hlogz : 0 < Real.log z0 := Real.log_pos hz0
  have hprod_pos : 0 < ∏ p ∈ s, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
    exact_mod_cast (show 0 < p by have := (hB_hi j (mem_range.mp hj) p hpj).1; omega)
  have hlog_le : Real.log (∏ p ∈ s, (p : ℝ)) ≤ (17 / 5 : ℝ) * Real.log z0 := by
    have hlog_prod : Real.log (∏ p ∈ s, (p : ℝ)) = ∑ p ∈ s, Real.log (p : ℝ) := by
      refine Real.log_prod fun p hp => ?_
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
      exact_mod_cast (show p ≠ 0 by have := (hB_hi j (mem_range.mp hj) p hpj).1; omega)
    rw [hlog_prod]
    have hpart_s : s = (Finset.range R).biUnion (fun j => s ∩ B j) := by
      ext p
      simp only [mem_biUnion, mem_range, mem_inter]
      constructor
      · intro hp
        obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
        exact ⟨j, mem_range.mp hj, hp, hpj⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj_s : Set.PairwiseDisjoint (Finset.range R : Set ℕ) (fun j => s ∩ B j) := by
      intro j1 hj1 j2 hj2 hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hb1 := (mem_inter.mp h1).2
      have hb2 := (mem_inter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl p (hord j1 j2 hlt (mem_range.mp hj2) p hb1 p hb2)
      · exact lt_irrefl p (hord j2 j1 hgt (mem_range.mp hj1) p hb2 p hb1)
    have hsum_blocks : (∑ p ∈ s, Real.log (p : ℝ)) ≤
        (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) * Real.log z0 := by
      nth_rw 1 [hpart_s]
      rw [Finset.sum_biUnion hdisj_s, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjR : j < R := mem_range.mp hj
      calc
        (∑ p ∈ s ∩ B j, Real.log (p : ℝ))
          ≤ ∑ _p ∈ s ∩ B j, e j * Real.log z0 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpB := (mem_inter.mp hp).2
            have hinfo := hB_hi j hjR p hpB
            have h1 : Real.log (p : ℝ) ≤ Real.log (z0 ^ e j) :=
              Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) hinfo.2
            rwa [Real.log_rpow (by linarith)] at h1
        _ = ((s ∩ B j).card : ℝ) * e j * Real.log z0 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    let t : ℕ → ℝ := fun k => ((s ∩ blockUnion B k).card : ℝ)
    have ht0 : t 0 = 0 := by simp [t, blockUnion]
    have hdiff : ∀ j < R, ((s ∩ B j).card : ℝ) = t (j + 1) - t j := by
      intro j hj
      dsimp [t]
      have hu : s ∩ blockUnion B (j + 1) = (s ∩ blockUnion B j) ∪ (s ∩ B j) := by
        rw [blockUnion_succ, Finset.inter_union_distrib_left]
      have hd : Disjoint (s ∩ blockUnion B j) (s ∩ B j) :=
        (blockUnion_disjoint_block hord hj).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hu, Finset.card_union_of_disjoint hd]
      push_cast
      ring
    have habel : ∀ m : ℕ, 1 ≤ m → ∀ f : ℕ → ℝ, f 0 = 0 →
        (∑ j ∈ Finset.range m, (f (j + 1) - f j) * e j) =
          f m * e (m - 1) + ∑ j ∈ Finset.range (m - 1), f (j + 1) * (e j - e (j + 1)) := by
      intro m hm f hf0
      induction m, hm using Nat.le_induction with
      | base =>
        simp [hf0]
      | succ m hm ih =>
        rw [Finset.sum_range_succ, ih, show m + 1 - 1 = m by omega]
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsum_m : (∑ j ∈ Finset.range m, f (j + 1) * (e j - e (j + 1))) =
            (∑ j ∈ Finset.range (m - 1), f (j + 1) * (e j - e (j + 1))) +
              f m * (e (m - 1) - e m) := by
          nth_rw 1 [hm_eq]
          rw [Finset.sum_range_succ, show m - 1 + 1 = m by omega]
        rw [hsum_m]
        ring
    let cap : ℕ → ℝ := fun k => if k = 0 then 0 else (2 * (k : ℝ) - 1)
    have hcap0 : cap 0 = 0 := rfl
    have hcap_diff : ∀ j, cap (j + 1) - cap j = if j = 0 then 1 else 2 := by
      intro j
      cases j with
      | zero => dsimp [cap]; norm_num
      | succ j =>
        dsimp [cap]
        push_cast
        ring
    have ht_le_cap : ∀ k, 1 ≤ k → k ≤ R → t k ≤ cap k := by
      intro k hk1 hkR
      dsimp [t, cap]
      rw [ite_eq_right (by omega : k ≠ 0)]
      have hnat := hchi k hk1 hkR
      have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul]; norm_num
      rw [← hcast]
      exact_mod_cast hnat
    have hexp_bound : (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) ≤ 17 / 5 := by
      have hrew : (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) =
          ∑ j ∈ Finset.range R, (t (j + 1) - t j) * e j :=
        Finset.sum_congr rfl fun j hj => by rw [hdiff j (mem_range.mp hj)]
      rw [hrew, habel R hR t ht0]
      have hcmp : t R * e (R - 1) + ∑ j ∈ Finset.range (R - 1), t (j + 1) * (e j - e (j + 1)) ≤
          cap R * e (R - 1) + ∑ j ∈ Finset.range (R - 1), cap (j + 1) * (e j - e (j + 1)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (ht_le_cap R hR le_rfl) (he_pos _).le)
          (Finset.sum_le_sum fun j hj => ?_)
        have hjR : j + 1 ≤ R := by have := mem_range.mp hj; omega
        exact mul_le_mul_of_nonneg_right (ht_le_cap (j + 1) (by omega) hjR)
          (sub_nonneg.mpr (he_dec j))
      rw [← habel R hR cap hcap0] at hcmp
      have hcap_eval : (∑ j ∈ Finset.range R, (cap (j + 1) - cap j) * e j) =
          e 0 + 2 * ∑ j ∈ Finset.range (R - 1), e (j + 1) := by
        have hR_eq : R = (R - 1) + 1 := by omega
        nth_rw 1 [hR_eq]
        rw [Finset.sum_range_succ', hcap_diff 0, ite_eq_left rfl, one_mul, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcap_diff (j + 1), ite_eq_right (Nat.succ_ne_zero j)]
      rw [hcap_eval, he0] at hcmp
      linarith
    exact hsum_blocks.trans (mul_le_mul_of_nonneg_right hexp_bound hlogz.le)
  have hlog_rhs : (17 / 5 : ℝ) * Real.log z0 = Real.log (z0 ^ (17 / 5 : ℝ)) :=
    (Real.log_rpow (by linarith) (17 / 5 : ℝ)).symm
  rw [hlog_rhs] at hlog_le
  exact (Real.log_le_log_iff hprod_pos (Real.rpow_pos_of_pos (by linarith) _)).mp hlog_le

/-! #### Exact combining identity for disjoint prime sets P1 (Bonferroni) and P2 (Cumulative Brun) -/

private lemma combine_ring_ineq {a1m a1p a2 x y : ℝ}
    (hx : a1m ≤ x ∧ x ≤ a1p) (hy : a2 ≤ y) (h1p : 0 ≤ a1p) (hy1 : y ≤ 1) :
    a1m + a1p * (a2 - 1) ≤ x * y := by
  have hid : x * y - (a1m + a1p * (a2 - 1)) =
      (x - a1m) + (a1p - x) * (1 - y) + a1p * (y - a2) := by ring
  have hnn : 0 ≤ (x - a1m) + (a1p - x) * (1 - y) + a1p * (y - a2) := by
    exact add_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      (mul_nonneg h1p (by linarith))
  linarith

private lemma prime_dvd_prod_mem {p : ℕ} (hp : Nat.Prime p) (u : Finset ℕ)
    (h : p ∣ ∏ q ∈ u, q) : ∃ q ∈ u, p ∣ q := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨q, hq, hqd⟩ := ih h2
      exact ⟨q, mem_insert_of_mem hq, hqd⟩

private noncomputable def combWeight (P1 P2 : Finset ℕ) (r R : ℕ) (B : ℕ → Finset ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2 then
    let s1 := d.primeFactors ∩ P1
    let s2 := d.primeFactors ∩ P2
    if s2 = ∅ then
      if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0
    else
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
      (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)
  else 0

private lemma abs_combWeight_le_one (P1 P2 : Finset ℕ) (r R : ℕ) (B : ℕ → Finset ℕ) (d : ℕ) :
    |combWeight P1 P2 r R B d| ≤ 1 := by
  unfold combWeight
  dsimp only
  split_ifs <;> simp

private lemma combWeight_support_prod {P1 P2 : Finset ℕ} {r R : ℕ} {B : ℕ → Finset ℕ} {d : ℕ}
    (h1 : combWeight P1 P2 r R B d ≠ 0) :
    Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2 ∧
    (d.primeFactors ∩ P1).card ≤ 2 * r + 2 ∧
    chiBrun R B (d.primeFactors ∩ P2) := by
  unfold combWeight at h1
  dsimp only at h1
  by_cases hsq : Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2
  · rw [ite_eq_left hsq] at h1
    by_cases hs2 : d.primeFactors ∩ P2 = ∅
    · rw [ite_eq_left hs2] at h1
      by_cases hc1 : (d.primeFactors ∩ P1).card ≤ 2 * r + 1
      · refine ⟨hsq.1, hsq.2, by omega, ?_⟩
        rw [hs2]
        intro k hk1 _
        simp
      · rw [ite_eq_right hc1] at h1; exact False.elim (h1 rfl)
    · rw [ite_eq_right hs2] at h1
      by_cases hc2 : (d.primeFactors ∩ P1).card ≤ 2 * r + 2
      · by_cases hchi : chiBrun R B (d.primeFactors ∩ P2)
        · exact ⟨hsq.1, hsq.2, hc2, hchi⟩
        · rw [ite_eq_right hchi, mul_zero] at h1; exact False.elim (h1 rfl)
      · rw [ite_eq_right hc2, zero_mul] at h1; exact False.elim (h1 rfl)
  · rw [ite_eq_right hsq] at h1; exact False.elim (h1 rfl)

private lemma sum_combWeight_divisors {P1 P2 : Finset ℕ}
    (hdisj : Disjoint P1 P2)
    (hP1 : ∀ p ∈ P1, Nat.Prime p) (hP2 : ∀ p ∈ P2, Nat.Prime p)
    {r R : ℕ} {B : ℕ → Finset ℕ}
    (hU : P2 = blockUnion B R)
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {Dset : Finset ℕ} (hD : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset)
    {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) ≤
      if m.primeFactors ∩ (P1 ∪ P2) = ∅ then 1 else 0 := by
  classical
  let m1 := m.primeFactors ∩ P1
  let m2 := m.primeFactors ∩ P2
  let fpair : Finset ℕ × Finset ℕ → ℝ := fun s =>
    if s.2 = ∅ then (if s.1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s.1.card else 0)
    else (if s.1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s.1.card else 0) *
         (if chiBrun R B s.2 then (-1 : ℝ) ^ s.2.card else 0)
  have hsum_eq :
      (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) =
      ∑ s ∈ m1.powerset ×ˢ m2.powerset, fpair s := by
    let active := Dset.filter (fun d => d ∣ m ∧ combWeight P1 P2 r R B d ≠ 0)
    have hact_eq : (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) =
        ∑ d ∈ active, combWeight P1 P2 r R B d := by
      have h1 : active = (Dset.filter (fun d => d ∣ m)).filter (fun d => combWeight P1 P2 r R B d ≠ 0) := by
        ext d; simp [active, and_assoc]
      symm
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : combWeight P1 P2 r R B d ≠ 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact (not_ne_iff.mp h).symm
    let Sprod := (m1.powerset ×ˢ m2.powerset).filter (fun s => fpair s ≠ 0)
    have hprod_eq : (∑ s ∈ m1.powerset ×ˢ m2.powerset, fpair s) = ∑ s ∈ Sprod, fpair s := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : fpair s ≠ 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact (not_ne_iff.mp h).symm
    rw [hact_eq, hprod_eq]
    refine Finset.sum_bij (fun d _ => (d.primeFactors ∩ P1, d.primeFactors ∩ P2)) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨_, hdm, hne⟩ := mem_filter.mp hd
      have hsup := combWeight_support_prod hne
      have hpf_sub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdm hm.ne'
      have hval : combWeight P1 P2 r R B d = fpair (d.primeFactors ∩ P1, d.primeFactors ∩ P2) := by
        unfold combWeight
        dsimp only [fpair]
        rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
      refine mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_powerset.mpr
        (Finset.inter_subset_inter_right hpf_sub), mem_powerset.mpr (Finset.inter_subset_inter_right hpf_sub)⟩,
        hval ▸ hne⟩
    · intro d1 hd1 d2 hd2 heq
      have hsup1 := combWeight_support_prod (mem_filter.mp hd1).2.2
      have hsup2 := combWeight_support_prod (mem_filter.mp hd2).2.2
      have hpf1 : d1.primeFactors = (d1.primeFactors ∩ P1) ∪ (d1.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup1.2.1]
      have hpf2 : d2.primeFactors = (d2.primeFactors ∩ P1) ∪ (d2.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup2.2.1]
      have hpf_eq : d1.primeFactors = d2.primeFactors := by
        rw [hpf1, hpf2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      rw [← Nat.prod_primeFactors_of_squarefree hsup1.1, ← Nat.prod_primeFactors_of_squarefree hsup2.1,
        hpf_eq]
    · intro s hs
      obtain ⟨hsp, hne⟩ := mem_filter.mp hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hsp
      have hs1_sub : s.1 ⊆ m1 := mem_powerset.mp hs1
      have hs2_sub : s.2 ⊆ m2 := mem_powerset.mp hs2
      let u := s.1 ∪ s.2
      let d := ∏ p ∈ u, p
      have hu_prime : ∀ p ∈ u, Nat.Prime p := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · exact hP1 p (mem_inter.mp (hs1_sub h)).2
        · exact hP2 p (mem_inter.mp (hs2_sub h)).2
      have hd_pf : d.primeFactors = u := Nat.primeFactors_prod hu_prime
      have hd_sq : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpd : p ∣ ∏ q ∈ u, q := (dvd_mul_left p p).trans hp2
        have hpu : p ∈ u := by
          have := Nat.mem_primeFactors.mpr ⟨hp, hpd, (Finset.prod_pos fun q hq => (hu_prime q hq).pos).ne'⟩
          rwa [hd_pf] at this
        have hmul : ∏ q ∈ u, q = p * ∏ q ∈ u.erase p, q :=
          (Finset.mul_prod_erase u (fun x => x) hpu).symm
        dsimp only [d] at hp2
        rw [hmul] at hp2
        have hp_div : p ∣ ∏ q ∈ u.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
        obtain ⟨q, hq, hpq⟩ := prime_dvd_prod_mem hp (u.erase p) hp_div
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hu_prime q (Finset.mem_of_mem_erase hq))).mp hpq
        exact (Finset.mem_erase.mp hq).1 hqp.symm
      have hu_sub_P : u ⊆ P1 ∪ P2 :=
        Finset.union_subset_union (hs1_sub.trans Finset.inter_subset_right)
          (hs2_sub.trans Finset.inter_subset_right)
      have hu_i1 : u ∩ P1 = s.1 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hs1_sub.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.symm.mono_left (hs2_sub.trans Finset.inter_subset_right)),
          Finset.union_empty]
      have hu_i2 : u ∩ P2 = s.2 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hs2_sub.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.mono_left (hs1_sub.trans Finset.inter_subset_right)),
          Finset.empty_union]
      have hcw_eq : combWeight P1 P2 r R B d = fpair s := by
        unfold combWeight
        dsimp only [fpair]
        rw [hd_pf, ite_eq_left ⟨hd_sq, hu_sub_P⟩, hu_i1, hu_i2]
      have hdm : d ∣ m := by
        have hu_m : u ⊆ m.primeFactors :=
          Finset.union_subset (hs1_sub.trans Finset.inter_subset_left)
            (hs2_sub.trans Finset.inter_subset_left)
        have h1 : (∏ p ∈ u, p) ∣ (∏ p ∈ m.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset u m.primeFactors id hu_m
        exact h1.trans (Nat.prod_primeFactors_dvd m)
      refine ⟨d, mem_filter.mpr ⟨hD d (hcw_eq ▸ hne), hdm, hcw_eq ▸ hne⟩, ?_⟩
      rw [hd_pf, hu_i1, hu_i2]
    · intro d hd
      have hsup := combWeight_support_prod (mem_filter.mp hd).2.2
      unfold combWeight
      dsimp only [fpair]
      rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
  rw [hsum_eq, Finset.sum_product]
  let a1m : ℝ := ∑ s1 ∈ m1.powerset.filter (fun s1 => s1.card ≤ 2 * r + 1), (-1 : ℝ) ^ s1.card
  let a1p : ℝ := ∑ s1 ∈ m1.powerset.filter (fun s1 => s1.card ≤ 2 * r + 2), (-1 : ℝ) ^ s1.card
  let a2 : ℝ := ∑ s2 ∈ m2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card
  have hfactor : (∑ s1 ∈ m1.powerset, ∑ s2 ∈ m2.powerset, fpair (s1, s2)) =
      a1m + a1p * (a2 - 1) := by
    have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
    have hinner (s1 : Finset ℕ) :
        (∑ s2 ∈ m2.powerset, fpair (s1, s2)) =
        (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0) +
        (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) * (a2 - 1) := by
      have h0mem : (∅ : Finset ℕ) ∈ m2.powerset := mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase _ _ h0mem]
      dsimp only [fpair]
      rw [ite_eq_left rfl]
      congr 1
      have hsum_er : (∑ s2 ∈ m2.powerset.erase ∅,
          if s2 = ∅ then (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0)
          else (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
               (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)) =
        (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
        (∑ s2 ∈ m2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s2 hs2 => ?_
        rw [ite_eq_right (Finset.mem_erase.mp hs2).1]
      rw [hsum_er]
      congr 1
      have ha2_eq : a2 = 1 + ∑ s2 ∈ m2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0 := by
        dsimp [a2]
        rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left hchi0]
        simp
      linarith
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
    rfl
  rw [hfactor]
  let x : ℝ := if m1 = ∅ then 1 else 0
  let y : ℝ := if m2 = ∅ then 1 else 0
  have h1m : a1m ≤ x := by
    have hb := (bonferroni_ineq m1 (fun _ => (1 : ℝ)) (fun _ _ => ⟨by norm_num, le_rfl⟩) (2 * r + 1)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have htr : truncSum m1 (fun _ => (1 : ℝ)) (2 * r + 1) = a1m := by
      rw [truncSum_eq_powerset_filter]
      refine Finset.sum_congr rfl fun s _ => by simp
    have hpr : (∏ _p ∈ m1, ((1 : ℝ) - 1)) = x := by
      dsimp [x]
      by_cases h : m1 = ∅
      · rw [h, ite_eq_left rfl, Finset.prod_empty]
      · rw [ite_eq_right h]
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact Finset.prod_eq_zero hp (sub_self 1)
    rw [hpow, htr, hpr] at hb
    linarith
  have h1p : x ≤ a1p := by
    have hb := (bonferroni_ineq m1 (fun _ => (1 : ℝ)) (fun _ _ => ⟨by norm_num, le_rfl⟩) (2 * r + 2)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    have htr : truncSum m1 (fun _ => (1 : ℝ)) (2 * r + 2) = a1p := by
      rw [truncSum_eq_powerset_filter]
      refine Finset.sum_congr rfl fun s _ => by simp
    have hpr : (∏ _p ∈ m1, ((1 : ℝ) - 1)) = x := by
      dsimp [x]
      by_cases h : m1 = ∅
      · rw [h, ite_eq_left rfl, Finset.prod_empty]
      · rw [ite_eq_right h]
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact Finset.prod_eq_zero hp (sub_self 1)
    rw [hpow, htr, hpr] at hb
    linarith
  have ha2 : a2 ≤ y :=
    cumulativeBrun_sieve_le hord m2 (by rw [← hU]; exact Finset.inter_subset_right)
  have hx_nn : 0 ≤ x := by dsimp [x]; split_ifs <;> norm_num
  have hy_le1 : y ≤ 1 := by dsimp [y]; split_ifs <;> norm_num
  have hcomb := combine_ring_ineq ⟨h1m, h1p⟩ ha2 (hx_nn.trans h1p) hy_le1
  have hxy : x * y = if m.primeFactors ∩ (P1 ∪ P2) = ∅ then 1 else 0 := by
    dsimp [x, y, m1, m2]
    rw [Finset.inter_union_distrib_left]
    by_cases h1 : m.primeFactors ∩ P1 = ∅ <;> by_cases h2 : m.primeFactors ∩ P2 = ∅ <;>
      simp [h1, h2]
  rwa [hxy] at hcomb

private lemma sum_combWeight_gn {P1 P2 : Finset ℕ}
    (hdisj : Disjoint P1 P2)
    (hP1 : ∀ p ∈ P1, Nat.Prime p) (hP2 : ∀ p ∈ P2, Nat.Prime p)
    {r R : ℕ} {B : ℕ → Finset ℕ}
    {Dset : Finset ℕ} (hD : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset)
    (n : ℕ) :
    (∑ d ∈ Dset, combWeight P1 P2 r R B d * gn n d) =
      truncSum P1 (gn n) (2 * r + 2) *
        (∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p) -
      elemSym P1 (gn n) (2 * r + 2) := by
  classical
  let fpair : Finset ℕ × Finset ℕ → ℝ := fun s =>
    if s.2 = ∅ then (if s.1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s.1.card else 0)
    else (if s.1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s.1.card else 0) *
         (if chiBrun R B s.2 then (-1 : ℝ) ^ s.2.card else 0)
  let active := Dset.filter (fun d => combWeight P1 P2 r R B d ≠ 0)
  have hact_eq : (∑ d ∈ Dset, combWeight P1 P2 r R B d * gn n d) =
      ∑ d ∈ active, combWeight P1 P2 r R B d * gn n d := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : combWeight P1 P2 r R B d ≠ 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, not_ne_iff.mp h, zero_mul]
  let Sprod := (P1.powerset ×ˢ P2.powerset).filter (fun s => fpair s ≠ 0)
  have hbij : (∑ d ∈ active, combWeight P1 P2 r R B d * gn n d) =
      ∑ s ∈ Sprod, fpair s * ((∏ p ∈ s.1, gn n p) * (∏ p ∈ s.2, gn n p)) := by
    refine Finset.sum_bij (fun d _ => (d.primeFactors ∩ P1, d.primeFactors ∩ P2)) ?_ ?_ ?_ ?_
    · intro d hd
      have hne := (mem_filter.mp hd).2
      have hsup := combWeight_support_prod hne
      have hval : combWeight P1 P2 r R B d = fpair (d.primeFactors ∩ P1, d.primeFactors ∩ P2) := by
        unfold combWeight
        dsimp only [fpair]
        rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
      exact mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_powerset.mpr Finset.inter_subset_right,
        mem_powerset.mpr Finset.inter_subset_right⟩, hval ▸ hne⟩
    · intro d1 hd1 d2 hd2 heq
      have hsup1 := combWeight_support_prod (mem_filter.mp hd1).2
      have hsup2 := combWeight_support_prod (mem_filter.mp hd2).2
      have hpf1 : d1.primeFactors = (d1.primeFactors ∩ P1) ∪ (d1.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup1.2.1]
      have hpf2 : d2.primeFactors = (d2.primeFactors ∩ P1) ∪ (d2.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup2.2.1]
      have hpf_eq : d1.primeFactors = d2.primeFactors := by
        rw [hpf1, hpf2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      rw [← Nat.prod_primeFactors_of_squarefree hsup1.1, ← Nat.prod_primeFactors_of_squarefree hsup2.1,
        hpf_eq]
    · intro s hs
      obtain ⟨hsp, hne⟩ := mem_filter.mp hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hsp
      have hs1_sub : s.1 ⊆ P1 := mem_powerset.mp hs1
      have hs2_sub : s.2 ⊆ P2 := mem_powerset.mp hs2
      let u := s.1 ∪ s.2
      let d := ∏ p ∈ u, p
      have hu_prime : ∀ p ∈ u, Nat.Prime p := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · exact hP1 p (hs1_sub h)
        · exact hP2 p (hs2_sub h)
      have hd_pf : d.primeFactors = u := Nat.primeFactors_prod hu_prime
      have hd_sq : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpd : p ∣ ∏ q ∈ u, q := (dvd_mul_left p p).trans hp2
        have hpu : p ∈ u := by
          have := Nat.mem_primeFactors.mpr ⟨hp, hpd, (Finset.prod_pos fun q hq => (hu_prime q hq).pos).ne'⟩
          rwa [hd_pf] at this
        have hmul : ∏ q ∈ u, q = p * ∏ q ∈ u.erase p, q :=
          (Finset.mul_prod_erase u (fun x => x) hpu).symm
        dsimp only [d] at hp2
        rw [hmul] at hp2
        have hp_div : p ∣ ∏ q ∈ u.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
        obtain ⟨q, hq, hpq⟩ := prime_dvd_prod_mem hp (u.erase p) hp_div
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hu_prime q (Finset.mem_of_mem_erase hq))).mp hpq
        exact (Finset.mem_erase.mp hq).1 hqp.symm
      have hu_sub_P : u ⊆ P1 ∪ P2 := Finset.union_subset_union hs1_sub hs2_sub
      have hu_i1 : u ∩ P1 = s.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs1_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hs2_sub),
          Finset.union_empty]
      have hu_i2 : u ∩ P2 = s.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs2_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hs1_sub),
          Finset.empty_union]
      have hcw_eq : combWeight P1 P2 r R B d = fpair s := by
        unfold combWeight
        dsimp only [fpair]
        rw [hd_pf, ite_eq_left ⟨hd_sq, hu_sub_P⟩, hu_i1, hu_i2]
      refine ⟨d, mem_filter.mpr ⟨hD d (hcw_eq ▸ hne), hcw_eq ▸ hne⟩, ?_⟩
      rw [hd_pf, hu_i1, hu_i2]
    · intro d hd
      have hsup := combWeight_support_prod (mem_filter.mp hd).2
      have hpf : d.primeFactors = (d.primeFactors ∩ P1) ∪ (d.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup.2.1]
      have hdisj_d : Disjoint (d.primeFactors ∩ P1) (d.primeFactors ∩ P2) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hgn_eq : gn n d = (∏ p ∈ d.primeFactors ∩ P1, gn n p) * (∏ p ∈ d.primeFactors ∩ P2, gn n p) := by
        have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsup.1).symm
        nth_rw 1 [hd_eq]
        rw [gn_prod_primes n d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
        nth_rw 1 [hpf]
        exact Finset.prod_union hdisj_d
      rw [hgn_eq]
      congr 1
      unfold combWeight
      dsimp only [fpair]
      rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
  have hprod_full :
      (∑ s ∈ Sprod, fpair s * ((∏ p ∈ s.1, gn n p) * (∏ p ∈ s.2, gn n p))) =
      ∑ s ∈ P1.powerset ×ˢ P2.powerset, fpair s * ((∏ p ∈ s.1, gn n p) * (∏ p ∈ s.2, gn n p)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : fpair s ≠ 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, not_ne_iff.mp h, zero_mul]
  rw [hact_eq, hbij, hprod_full, Finset.sum_product]
  let M1m := truncSum P1 (gn n) (2 * r + 1)
  let M1p := truncSum P1 (gn n) (2 * r + 2)
  let M2 := ∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p
  have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
  have h0mem : (∅ : Finset ℕ) ∈ P2.powerset := mem_powerset.mpr (Finset.empty_subset _)
  have hinner (s1 : Finset ℕ) :
      (∑ s2 ∈ P2.powerset, fpair (s1, s2) * ((∏ p ∈ s1, gn n p) * (∏ p ∈ s2, gn n p))) =
      (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gn n p else 0) +
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gn n p else 0) * (M2 - 1) := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    dsimp only [fpair]
    rw [ite_eq_left rfl, Finset.prod_empty, mul_one]
    have hfirst : (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0) * (∏ p ∈ s1, gn n p) =
        if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gn n p else 0 := by
      split_ifs <;> ring
    rw [hfirst]
    congr 1
    have her : (∑ s2 ∈ P2.powerset.erase ∅,
        (if s2 = ∅ then (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0)
         else (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
              (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)) *
        ((∏ p ∈ s1, gn n p) * (∏ p ∈ s2, gn n p))) =
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gn n p else 0) *
      (∑ s2 ∈ P2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s2 hs2 => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hs2).1]
      split_ifs <;> ring
    rw [her]
    congr 1
    have hM2_eq : M2 = 1 + ∑ s2 ∈ P2.powerset.erase ∅,
        if chiBrun R B s2 then (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p else 0 := by
      dsimp [M2]
      rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left hchi0]
      simp
    linarith
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  rw [← truncSum_eq_powerset_filter, ← truncSum_eq_powerset_filter]
  have hdiff : M1p - M1m = elemSym P1 (gn n) (2 * r + 2) := by
    dsimp [M1p, M1m]
    unfold truncSum
    rw [show 2 * r + 2 + 1 = (2 * r + 1 + 1) + 1 by ring, Finset.sum_range_succ]
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    rw [hpow, one_mul]
    ring
  change M1m + M1p * (M2 - 1) = M1p * M2 - elemSym P1 (gn n) (2 * r + 2)
  linarith

end SieveWeights

/-! ### Section 6: Final assembly for arbitrary polylog exception exponent A -/

section FinalAssembly

open scoped Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps

private noncomputable def eExp (j : ℕ) : ℝ :=
  if j = 0 then 1 else (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1)

private lemma eExp_pos (j : ℕ) : 0 < eExp j := by
  unfold eExp
  split_ifs <;> positivity

private lemma eExp_dec (j : ℕ) : eExp (j + 1) ≤ eExp j := by
  cases j with
  | zero =>
    unfold eExp; norm_num
  | succ j =>
    unfold eExp
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ]
    have hnn : 0 ≤ (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
    linarith

private lemma eExp_mono {j1 j2 : ℕ} (h : j1 ≤ j2) : eExp j2 ≤ eExp j1 := by
  induction j2, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (eExp_dec k).trans ih

private lemma eExp_sum_le (m : ℕ) :
    (∑ j ∈ Finset.range m, eExp (j + 1)) ≤ 6 / 5 := by
  have hrew : (∑ j ∈ Finset.range m, eExp (j + 1)) =
      (12 / 25 : ℝ) * ∑ j ∈ Finset.range m, (3 / 5 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold eExp
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [hrew, geom_sum_eq (by norm_num : (3 / 5 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
  have h1 : ((3 / 5 : ℝ) ^ m - 1) / ((3 / 5 : ℝ) - 1) ≤ 5 / 2 := by
    have heq : ((3 / 5 : ℝ) ^ m - 1) / ((3 / 5 : ℝ) - 1) = (5 / 2 : ℝ) * (1 - (3 / 5 : ℝ) ^ m) := by
      ring
    rw [heq]
    linarith
  linarith

private lemma inv_factorial_le_exp_div_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hkpos.le (k + 1)
    have hle := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hkpos.le i) (Nat.cast_nonneg _))
      (mem_range.mpr (Nat.lt_succ_self k))
    exact hle.trans hsum
  have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hterm
  rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hkpos k), one_mul]
  rwa [div_le_iff₀ (by positivity)] at hterm

private lemma small_primes_sum_bound (CM xM : ℝ) (hCM : 0 < CM) (hxM : 4 ≤ xM)
    (hMert : ∀ a b : ℝ, xM ≤ a → a ≤ b →
      (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
        (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + CM / (Real.log a) ^ 2 + 1 / a) :
    ∃ Csm : ℝ, 0 < Csm ∧ ∀ w : ℝ, xM + 1 ≤ w →
      (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w),
        (4 : ℝ) / (p : ℝ)) ≤ Csm + 4 * Real.log (Real.log w) := by
  let Cbase : ℝ := 4 * (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
    4 * CM / (Real.log xM) ^ 2 + 4 / xM + 4 * |Real.log (Real.log xM)| + 1
  refine ⟨Cbase, by dsimp [Cbase]; positivity, ?_⟩
  intro w hw
  have hlogxM : 0 < Real.log xM := Real.log_pos (by linarith)
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hsub : (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w) ⊆
      (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∪
      (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
    intro p hp
    obtain ⟨hr, hpr, _, hpw⟩ := mem_filter.mp hp
    by_cases hpx : (p : ℝ) < xM
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by
        have : p ≤ ⌊xM⌋₊ := Nat.le_floor hpx.le; omega), hpr⟩)
    · push Not at hpx
      exact mem_union_right _ (mem_filter.mpr ⟨hr, hpr, hpx, hpw⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (4 : ℝ) / (p : ℝ))
    hsub (fun _ _ _ => by positivity)
  have h2 : (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∪
      (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (4 : ℝ) / (p : ℝ)) ≤
    (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (4 : ℝ) / (p : ℝ)) +
    (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (4 : ℝ) / (p : ℝ)) := by
    have hun := Finset.sum_union_inter
      (s₁ := (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime)
      (s₂ := (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w))
      (f := fun p : ℕ => (4 : ℝ) / (p : ℝ))
    have hint_nn : 0 ≤ ∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∩
        (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (4 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hfac1 : (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (4 : ℝ) / (p : ℝ)) =
      4 * ∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hfac2 : (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (4 : ℝ) / (p : ℝ)) =
      4 * ∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hm := hMert xM w le_rfl (by linarith)
  rw [Real.log_div hlogw.ne' hlogxM.ne'] at hm
  have habs := neg_abs_le (Real.log (Real.log xM))
  have hmul4 : 4 * (Real.log (Real.log w) - Real.log (Real.log xM) + CM / (Real.log xM) ^ 2 + 1 / xM) =
      4 * Real.log (Real.log w) - 4 * Real.log (Real.log xM) + 4 * CM / (Real.log xM) ^ 2 + 4 / xM := by
    ring
  dsimp [Cbase]
  linarith [h1, h2, hfac1, hfac2, hm, habs, hmul4]

private lemma good_n_support
    {X A R r : ℕ} {L z0 w0 : ℝ} {zcut : ℕ → ℝ} {P1 P2 Dset : Finset ℕ} {B : ℕ → Finset ℕ}
    (hXpos : (0 : ℝ) < (X : ℝ))
    (hL_eq : L = Real.log (X : ℝ))
    (hz0_eq : z0 = (X : ℝ) ^ (1 / 24 : ℝ)) (hz0_100 : 100 ≤ z0)
    (hw0_eq : w0 = L ^ (2 * A + 30)) (hw0_ge : 1000000 ≤ w0)
    (hlogL_ge2 : 2 ≤ Real.log L)
    (hsmall_sup : 32 * (2 * (A : ℝ) + 30) * (Real.log L) ^ 2 ≤ (1 / 840 : ℝ) * L)
    (hr_eq : r = 5 * ⌈Real.log L⌉₊ + 5)
    (hR1 : 1 ≤ R)
    (hP_disj : Disjoint P1 P2)
    (hP1_lt : ∀ p ∈ P1, (p : ℝ) < w0)
    (hP2_prime : ∀ p ∈ P2, Nat.Prime p)
    (hP2_eq_U : P2 = blockUnion B R)
    (hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (hB_hi : ∀ j < R, ∀ p ∈ B j, p ∈ P2 ∧ (p : ℝ) < zcut j)
    (hzcut_eq : ∀ j, zcut j = z0 ^ (eExp j))
    (hDset_eq : Dset = (Finset.range (X + 1)).filter (fun d => 0 < d ∧ d ^ 7 ≤ X)) :
    ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset := by
  intro d hd
  obtain ⟨hsq, hpf, hs1c, hs2chi⟩ := combWeight_support_prod hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hw0_pos : 0 < w0 := by linarith
  let s1 := d.primeFactors ∩ P1
  let s2 := d.primeFactors ∩ P2
  have hpf_u : d.primeFactors = s1 ∪ s2 := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hpf]
  have hdisj_d : Disjoint s1 s2 :=
    hP_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_prod : (d : ℝ) = (∏ p ∈ s1, (p : ℝ)) * (∏ p ∈ s2, (p : ℝ)) := by
    have hnat : d = (∏ p ∈ s1, p) * (∏ p ∈ s2, p) := by
      rw [← Finset.prod_union hdisj_d, ← hpf_u]
      exact (Nat.prod_primeFactors_of_squarefree hsq).symm
    rw [hnat]
    push_cast
    rfl
  have hs1_le : (∏ p ∈ s1, (p : ℝ)) ≤ (X : ℝ) ^ (1 / 840 : ℝ) := by
    have h1 : (∏ p ∈ s1, (p : ℝ)) ≤ w0 ^ s1.card := by
      calc
        (∏ p ∈ s1, (p : ℝ)) ≤ ∏ _p ∈ s1, w0 :=
          prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _)
            (fun p hp => (hP1_lt p (mem_inter.mp hp).2).le)
        _ = w0 ^ s1.card := by simp
    have h2 : w0 ^ s1.card ≤ w0 ^ (2 * r + 2) :=
      pow_le_pow_right₀ (by linarith) hs1c
    have h3 : w0 ^ (2 * r + 2) ≤ (X : ℝ) ^ (1 / 840 : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos hw0_pos _) (Real.rpow_pos_of_pos hXpos _),
        Real.log_pow, Real.log_rpow hXpos, ← hL_eq]
      have hlw : Real.log w0 = (2 * (A : ℝ) + 30) * Real.log L := by
        rw [hw0_eq, Real.log_pow]; push_cast; ring
      rw [hlw]
      have hr_le : ((2 * r + 2 : ℕ) : ℝ) ≤ 32 * Real.log L := by
        rw [hr_eq]
        have hc : (⌈Real.log L⌉₊ : ℝ) < Real.log L + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        push_cast
        linarith
      have hnn : 0 ≤ (2 * (A : ℝ) + 30) * Real.log L := by positivity
      have hmul := mul_le_mul_of_nonneg_right hr_le hnn
      linarith [hmul, hsmall_sup, show 32 * Real.log L * ((2 * (A : ℝ) + 30) * Real.log L) =
        32 * (2 * (A : ℝ) + 30) * (Real.log L) ^ 2 by ring]
    exact h1.trans (h2.trans h3)
  have hs2_le : (∏ p ∈ s2, (p : ℝ)) ≤ (X : ℝ) ^ (17 / 120 : ℝ) := by
    have hs2U : s2 ⊆ blockUnion B R := by rw [← hP2_eq_U]; exact Finset.inter_subset_right
    have hchi_b := chiBrun_prod_le hR1 hB_ord (by linarith : 1 < z0)
      eExp rfl eExp_pos eExp_dec (eExp_sum_le (R - 1))
      (fun j hj p hp => ⟨(hP2_prime p (hB_hi j hj p hp).1).one_le,
        by rw [← hzcut_eq j]; exact (hB_hi j hj p hp).2.le⟩)
      hs2U hs2chi
    have hzpow : z0 ^ (17 / 5 : ℝ) = (X : ℝ) ^ (17 / 120 : ℝ) := by
      rw [hz0_eq, ← Real.rpow_mul hXpos.le]
      norm_num
    rwa [hzpow] at hchi_b
  have hd_le_rpow : (d : ℝ) ≤ (X : ℝ) ^ (1 / 7 : ℝ) := by
    rw [hd_prod]
    have hmul := mul_le_mul hs1_le hs2_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.rpow_nonneg hXpos.le _)
    have hadd : (X : ℝ) ^ (1 / 840 : ℝ) * (X : ℝ) ^ (17 / 120 : ℝ) = (X : ℝ) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    rwa [hadd] at hmul
  have hd7 : d ^ 7 ≤ X := by
    have h1 : (d : ℝ) ^ 7 ≤ ((X : ℝ) ^ (1 / 7 : ℝ)) ^ 7 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_rpow 7
    have h2 : ((X : ℝ) ^ (1 / 7 : ℝ)) ^ 7 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    rw [h2] at h1
    exact_mod_cast h1
  have hd_lt : d < X + 1 := by
    have hle : d ≤ d ^ 7 := Nat.le_self_pow (by decide) d
    omega
  rw [hDset_eq]
  exact mem_filter.mpr ⟨mem_range.mpr hd_lt, hd_pos, hd7⟩

private lemma good_n_sieve_cond
    {X R r : ℕ} {z0 : ℝ} {Pall P1 P2 Dset : Finset ℕ} {B : ℕ → Finset ℕ}
    (hXpos : (0 : ℝ) < (X : ℝ)) (hz0_eq : z0 = (X : ℝ) ^ (1 / 24 : ℝ)) (hz0_pos : 0 < z0)
    (hPall_eq : Pall = (Finset.range (⌊z0⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < z0))
    (hP_disj : Disjoint P1 P2) (hP_union : P1 ∪ P2 = Pall)
    (hP1_prime : ∀ p ∈ P1, Nat.Prime p) (hP2_prime : ∀ p ∈ P2, Nat.Prime p)
    (hP2_eq_U : P2 = blockUnion B R)
    (hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (hsupport : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset) :
    ∀ m : ℕ, 0 < m →
      (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) ≤
        if (m.primeFactorsList.all fun p => Decidable.decide (X ≤ p ^ 24)) = Bool.true
        then 1 else 0 := by
  intro m hm
  have hsieve := sum_combWeight_divisors hP_disj hP1_prime hP2_prime hP2_eq_U hB_ord hsupport hm
  have hz24 : z0 ^ 24 = (X : ℝ) := by
    rw [hz0_eq, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hiff : m.primeFactors ∩ (P1 ∪ P2) = ∅ ↔
      (m.primeFactorsList.all fun p => Decidable.decide (X ≤ p ^ 24)) = Bool.true := by
    rw [hP_union, List.all_eq_true]
    constructor
    · intro hempty p hp
      refine decide_eq_true ?_
      have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactorsList hm.ne').mp hp |>.1,
         (Nat.mem_primeFactorsList hm.ne').mp hp |>.2, hm.ne'⟩
      have hp_prime : Nat.Prime p := (Nat.mem_primeFactorsList hm.ne').mp hp |>.1
      by_contra hlt
      push Not at hlt
      have hplt : (p : ℝ) < z0 := by
        have hreal : ((p : ℝ) ^ 24) < (X : ℝ) := by exact_mod_cast hlt
        rw [← hz24] at hreal
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ hz0_pos.le hge 24
        linarith
      have hpall : p ∈ Pall := by
        rw [hPall_eq]
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_floor hplt.le; omega), hp_prime, hplt⟩
      have hmem : p ∈ m.primeFactors ∩ Pall := mem_inter.mpr ⟨hpm, hpall⟩
      rw [hempty] at hmem
      exact notMem_empty p hmem
    · intro hall
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpm, hpall⟩ := mem_inter.mp hp
      have hplist : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList hm.ne').mpr
        ⟨(Nat.mem_primeFactors.mp hpm).1, (Nat.mem_primeFactors.mp hpm).2.1⟩
      have hXle : X ≤ p ^ 24 := of_decide_eq_true (hall p hplist)
      have hplt : (p : ℝ) < z0 := by
        rw [hPall_eq] at hpall
        exact (mem_filter.mp hpall).2.2
      have hpow_lt : (p : ℝ) ^ 24 < (X : ℝ) := by
        have h1 : (p : ℝ) ^ 24 < z0 ^ 24 := pow_lt_pow_left₀ hplt (Nat.cast_nonneg p) (by decide)
        rwa [hz24] at h1
      have hXleR : (X : ℝ) ≤ (p : ℝ) ^ 24 := by exact_mod_cast hXle
      linarith
  by_cases hcond : m.primeFactors ∩ (P1 ∪ P2) = ∅
  · rw [ite_eq_left hcond] at hsieve
    rw [ite_eq_left (hiff.mp hcond)]
    exact hsieve
  · rw [ite_eq_right hcond] at hsieve
    rw [ite_eq_right (fun h => hcond (hiff.mpr h))]
    exact hsieve

private lemma good_n_block_est
    {CM xM w0 z0 : ℝ} {R n j : ℕ} {zcut : ℕ → ℝ} {P2 : Finset ℕ} {B : ℕ → Finset ℕ}
    (hCM : 0 < CM) (hz0_100 : 100 ≤ z0) (hw0_ge : 1000000 ≤ w0)
    (hxm_le : xM + 1 ≤ w0 ^ (3 / 5 : ℝ))
    (hw35_ge : (1000000 : ℝ) ≤ w0 ^ (3 / 5 : ℝ))
    (hslack : CM / (Real.log (w0 ^ (3 / 5 : ℝ))) ^ 2 + 1 / w0 ^ (3 / 5 : ℝ) + 160 / w0 ≤ 1 / 1000)
    (hzcut_eq : ∀ k, zcut k = z0 ^ (eExp k))
    (hzcut_R_ge : w0 ^ (3 / 5 : ℝ) < zcut R)
    (hMert : ∀ a b : ℝ, xM ≤ a → a ≤ b →
      (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
        (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + CM / (Real.log a) ^ 2 + 1 / a)
    (hP2_prime : ∀ p ∈ P2, Nat.Prime p)
    (hP2_ge : ∀ p ∈ P2, w0 ≤ (p : ℝ))
    (hB_def : ∀ k, B k = P2.filter (fun p : ℕ => zcut (k + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut k))
    (hj : j < R)
    (hn_good : |∑ p ∈ B j, legChi p n / (p : ℝ)| < 1 / 1000) :
    (∑ p ∈ B j, (gn n p + 2 * (gn n p) ^ 2)) ≤
      Real.log (Real.log (zcut j) / Real.log (zcut (j + 1))) + 2 / 1000 := by
  have hw0_pos : 0 < w0 := by linarith
  have hsum_pt : (∑ p ∈ B j, (gn n p + 2 * (gn n p) ^ 2)) ≤
      (∑ p ∈ B j, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ B j, legChi p n / (p : ℝ)) +
      (∑ p ∈ B j, (40 : ℝ) / (p : ℝ) ^ 2) := by
    have hpt : ∀ p ∈ B j, gn n p + 2 * (gn n p) ^ 2 ≤
        (1 : ℝ) / (p : ℝ) + legChi p n / (p : ℝ) + 40 / (p : ℝ) ^ 2 := by
      intro p hp
      rw [hB_def j] at hp
      have hp2 := (mem_filter.mp hp).1
      have hpr := hP2_prime p hp2
      have hpw := hP2_ge p hp2
      have hp5 : 5 ≤ p := by exact_mod_cast (show (5 : ℝ) ≤ (p : ℝ) by linarith)
      have hb := gn_prime_bounds n p hpr hp5
      have hsq : 2 * (gn n p) ^ 2 ≤ 32 / (p : ℝ) ^ 2 := by
        have h1 : (gn n p) ^ 2 ≤ ((2 : ℝ) / ((p : ℝ) - 2)) ^ 2 :=
          pow_le_pow_left₀ hb.1 hb.2.1 2
        have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h2 : ((2 : ℝ) / ((p : ℝ) - 2)) ^ 2 ≤ 16 / (p : ℝ) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hp2_pos 2) (pow_pos hp_pos 2)]
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 2)
        linarith [h3, show (2 : ℝ) * (16 / (p : ℝ) ^ 2) = 32 / (p : ℝ) ^ 2 by ring]
      have h832 : (8 : ℝ) / (p : ℝ) ^ 2 + 32 / (p : ℝ) ^ 2 = 40 / (p : ℝ) ^ 2 := by ring
      linarith [hb.2.2, hsq, h832]
    calc
      _ ≤ ∑ p ∈ B j, ((1 : ℝ) / (p : ℝ) + legChi p n / (p : ℝ) + 40 / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmono_R : eExp R ≤ eExp (j + 1) := eExp_mono hj
  have hz_ge_R : zcut R ≤ zcut (j + 1) := by
    rw [hzcut_eq R, hzcut_eq (j + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hmono_R
  have hinv_p : (∑ p ∈ B j, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (zcut j) / Real.log (zcut (j + 1))) +
      CM / (Real.log (zcut (j + 1))) ^ 2 + 1 / zcut (j + 1) := by
    have hsub : B j ⊆ (Finset.range (⌊zcut j⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ zcut (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut j) := by
      intro p hp
      rw [hB_def j] at hp
      obtain ⟨hp2, hlo, hhi⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_floor hhi.le; omega),
        hP2_prime p hp2, hlo, hhi⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun _ _ _ => by positivity)
    have hz_ge_xM : xM ≤ zcut (j + 1) := by linarith [hzcut_R_ge, hz_ge_R, hxm_le]
    have hz_le : zcut (j + 1) ≤ zcut j := by
      rw [hzcut_eq (j + 1), hzcut_eq j]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (eExp_dec j)
    exact h1.trans (hMert (zcut (j + 1)) (zcut j) hz_ge_xM hz_le)
  have hsq_p : (∑ p ∈ B j, (40 : ℝ) / (p : ℝ) ^ 2) ≤ 160 / w0 := by
    have h1 : (∑ p ∈ B j, (40 : ℝ) / (p : ℝ) ^ 2) = 40 * ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    let m : ℕ := ⌊w0⌋₊
    have hm1e6 : 1000000 ≤ m := Nat.le_floor hw0_ge
    have hm2 : 2 ≤ m := by omega
    have htail := sum_inv_sq_tail m hm2 (B j) (fun p hp => by
      rw [hB_def j] at hp
      exact Nat.floor_le_of_le (hP2_ge p (mem_filter.mp hp).1))
    have hwm : w0 ≤ 2 * (m : ℝ) := by
      have hlt : w0 < (m : ℝ) + 1 := Nat.lt_floor_add_one w0
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcmp : (2 : ℝ) / (m : ℝ) ≤ 4 / w0 := by
      rw [div_le_div_iff₀ hm_pos hw0_pos]; linarith
    have h40 := mul_le_mul_of_nonneg_left (htail.trans hcmp) (by norm_num : (0 : ℝ) ≤ 40)
    linarith [h40, show (40 : ℝ) * (4 / w0) = 160 / w0 by ring]
  have hz_ge_w35 : w0 ^ (3 / 5 : ℝ) ≤ zcut (j + 1) := hzcut_R_ge.le.trans hz_ge_R
  have hw35_pos : 0 < w0 ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hw0_pos _
  have hlog_w35_pos : 0 < Real.log (w0 ^ (3 / 5 : ℝ)) := Real.log_pos (by linarith)
  have hcm_le : CM / (Real.log (zcut (j + 1))) ^ 2 ≤ CM / (Real.log (w0 ^ (3 / 5 : ℝ))) ^ 2 :=
    div_le_div_of_nonneg_left hCM.le (pow_pos hlog_w35_pos 2)
      (pow_le_pow_left₀ hlog_w35_pos.le (Real.log_le_log hw35_pos hz_ge_w35) 2)
  have hinv_le : 1 / zcut (j + 1) ≤ 1 / w0 ^ (3 / 5 : ℝ) :=
    one_div_le_one_div_of_le hw35_pos hz_ge_w35
  have hchi_le : (∑ p ∈ B j, legChi p n / (p : ℝ)) ≤ 1 / 1000 :=
    (le_abs_self _).trans hn_good.le
  linarith [hsum_pt, hinv_p, hsq_p, hcm_le, hinv_le, hchi_le, hslack]

private lemma good_n_V_lower
    {n : ℕ} {cV zV L z0 : ℝ} {Pall P1 P2 : Finset ℕ}
    (hLpos : 0 < L) (hz0_zV : zV ≤ z0) (hlogz0 : Real.log z0 = (1 / 24 : ℝ) * L)
    (hEuler : ∀ z : ℝ, zV ≤ z →
      cV / (Real.log z) ^ 2 ≤
        ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z),
          (1 - (2 : ℝ) / ((p : ℝ) - 2)))
    (hPall_eq : Pall = (Finset.range (⌊z0⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < z0))
    (hP_disj : Disjoint P1 P2) (hP_union : P1 ∪ P2 = Pall) (h6n : 6 ∣ n) :
    576 * cV / L ^ 2 ≤ (∏ p ∈ P1, (1 - gn n p)) * (∏ p ∈ P2, (1 - gn n p)) := by
  rw [← Finset.prod_union hP_disj, hP_union]
  let P5 := Pall.filter (fun p => 5 ≤ p)
  have hPall_prod : (∏ p ∈ Pall, (1 - gn n p)) = ∏ p ∈ P5, (1 - gn n p) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hpr : Nat.Prime p := by rw [hPall_eq] at hp; exact (mem_filter.mp hp).2.1
    have hlt5 : p < 5 := by
      by_contra hge; push Not at hge
      exact hnot (mem_filter.mpr ⟨hp, hge⟩)
    have hsmall : p = 2 ∨ p = 3 := by
      have h2 := hpr.two_le
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim ((by decide : ¬ Nat.Prime 4) hpr)
    rcases hsmall with rfl | rfl
    · rw [gn_two]; ring
    · rw [gn_three (dvd_trans (by decide : 3 ∣ 6) h6n)]; ring
  rw [hPall_prod]
  have hP5_eq : P5 = (Finset.range (⌊z0⌋₊ + 1)).filter
      (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z0) := by
    ext p; simp only [P5, hPall_eq, mem_filter]; tauto
  rw [hP5_eq]
  have h1 := hEuler z0 hz0_zV
  have h2 : (∏ p ∈ (Finset.range (⌊z0⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z0),
        (1 - (2 : ℝ) / ((p : ℝ) - 2))) ≤
      ∏ p ∈ (Finset.range (⌊z0⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z0), (1 - gn n p) := by
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.2.1
      have hle : (2 : ℝ) / ((p : ℝ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hpr := (mem_filter.mp hp).2.1
      have hp5 := (mem_filter.mp hp).2.2.1
      linarith [(gn_prime_bounds n p hpr hp5).2.1]
  have hlog_eq : cV / (Real.log z0) ^ 2 = 576 * cV / L ^ 2 := by
    rw [hlogz0]; field_simp [hLpos.ne']; ring
  rw [← hlog_eq]
  exact h1.trans h2

private lemma good_n_bonf_err
    {A r n : ℕ} {xM Csm L w0 : ℝ} {P1 : Finset ℕ}
    (hLpos : 0 < L) (hlogL_ge2 : 2 ≤ Real.log L)
    (hw0_eq : w0 = L ^ (2 * A + 30)) (hw0_ge : 1000000 ≤ w0)
    (hxm_le : xM + 1 ≤ w0 ^ (3 / 5 : ℝ))
    (hsm_log : Csm + 4 * Real.log ((2 * (A : ℝ) + 30) * Real.log L) ≤ Real.log L)
    (hsm_bound : ∀ w : ℝ, xM + 1 ≤ w →
      (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w),
        (4 : ℝ) / (p : ℝ)) ≤ Csm + 4 * Real.log (Real.log w))
    (hr_eq : r = 5 * ⌈Real.log L⌉₊ + 5)
    (hP1_lt : ∀ p ∈ P1, (p : ℝ) < w0) (hP1_prime : ∀ p ∈ P1, Nat.Prime p)
    (h6n : 6 ∣ n) :
    elemSym P1 (gn n) (2 * r + 2) ≤ 1 / L ^ 10 := by
  have hS1_le : (∑ p ∈ P1, gn n p) ≤ Real.log L := by
    let P1_5 := P1.filter (fun p => 5 ≤ p)
    have hP1_eq : (∑ p ∈ P1, gn n p) = ∑ p ∈ P1_5, gn n p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hpr := hP1_prime p hp
      have hlt5 : p < 5 := by
        by_contra hge; push Not at hge
        exact hnot (mem_filter.mpr ⟨hp, hge⟩)
      have hsmall : p = 2 ∨ p = 3 := by
        have h2 := hpr.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim ((by decide : ¬ Nat.Prime 4) hpr)
      rcases hsmall with rfl | rfl
      · exact gn_two n
      · exact gn_three (dvd_trans (by decide : 3 ∣ 6) h6n)
    rw [hP1_eq]
    have hsub : P1_5 ⊆ (Finset.range (⌊w0⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w0) := by
      intro p hp
      obtain ⟨hp1, hp5⟩ := mem_filter.mp hp
      have hpw := hP1_lt p hp1
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_floor hpw.le; omega),
        hP1_prime p hp1, hp5, hpw⟩
    have hterm : ∀ p ∈ P1_5, gn n p ≤ (4 : ℝ) / (p : ℝ) := by
      intro p hp
      obtain ⟨hp1, hp5⟩ := mem_filter.mp hp
      have hb := (gn_prime_bounds n p (hP1_prime p hp1) hp5).2.1
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      refine hb.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hw_ge_xM : xM + 1 ≤ w0 :=
      hxm_le.trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    have hlw : Real.log w0 = (2 * (A : ℝ) + 30) * Real.log L := by
      rw [hw0_eq, Real.log_pow]; push_cast; ring
    calc
      (∑ p ∈ P1_5, gn n p)
        ≤ ∑ p ∈ P1_5, (4 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ (Finset.range (⌊w0⌋₊ + 1)).filter
            (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w0), (4 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Csm + 4 * Real.log (Real.log w0) := hsm_bound w0 hw_ge_xM
      _ = Csm + 4 * Real.log ((2 * (A : ℝ) + 30) * Real.log L) := by rw [hlw]
      _ ≤ Real.log L := hsm_log
  let k := 2 * r + 2
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_ge : 10 * Real.log L ≤ (k : ℝ) := by
    dsimp [k]
    rw [hr_eq]
    have hc : Real.log L ≤ (⌈Real.log L⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have h1 := elemSym_le_pow_div_fact P1 (gn n)
    (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) k
  have h2 : (∑ p ∈ P1, gn n p) ^ k / (k.factorial : ℝ) ≤
      (Real.log L) ^ k * ((Real.exp 1 / (k : ℝ)) ^ k) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hS1_le k)
      (inv_factorial_le_exp_div_pow k hk1)
      (by positivity) (pow_nonneg (by linarith) k)
  have h3 : Real.log L * (Real.exp 1 / (k : ℝ)) ≤ Real.exp (-1) := by
    have he2 : Real.exp 1 * Real.exp 1 ≤ 10 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [Real.exp_neg, ← one_div, mul_div_assoc', div_le_div_iff₀ hkpos (Real.exp_pos 1)]
    have hmul : Real.log L * (Real.exp 1 * Real.exp 1) ≤ Real.log L * 10 :=
      mul_le_mul_of_nonneg_left he2 (by linarith)
    linarith [hmul, hk_ge]
  have h4 : (Real.log L) ^ k * (Real.exp 1 / (k : ℝ)) ^ k ≤ (Real.exp (-1)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 k
  have h5 : (Real.exp (-1)) ^ k ≤ 1 / L ^ 10 := by
    rw [← Real.exp_nat_mul, show (k : ℝ) * (-1) = -(k : ℝ) by ring]
    have hle : -(k : ℝ) ≤ -(10 * Real.log L) := by linarith
    have hexp_eq : Real.exp (-(10 * Real.log L)) = 1 / L ^ 10 := by
      rw [Real.exp_neg, ← one_div,
        show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
        Real.exp_nat_mul, Real.exp_log hLpos]
    rw [← hexp_eq]
    exact Real.exp_le_exp.mpr hle
  exact h1.trans (h2.trans (h4.trans h5))

private lemma good_n_sieve_lower
    {A R r n : ℕ} {CM xM cV zV Csm L z0 w0 : ℝ} {zcut : ℕ → ℝ}
    {Pall P1 P2 Dset : Finset ℕ} {B : ℕ → Finset ℕ}
    (hCM : 0 < CM) (hcV : 0 < cV)
    (hL_1e8 : (100000000 : ℝ) ≤ L) (hL_cV2 : 1 / (18 * cV) + 1 ≤ L)
    (hlogL_ge2 : 2 ≤ Real.log L)
    (hz0_100 : 100 ≤ z0) (hz0_zV : zV ≤ z0) (hlogz0 : Real.log z0 = (1 / 24 : ℝ) * L)
    (hw0_eq : w0 = L ^ (2 * A + 30)) (hw0_ge : 1000000 ≤ w0)
    (hxm_le : xM + 1 ≤ w0 ^ (3 / 5 : ℝ)) (hw35_ge : (1000000 : ℝ) ≤ w0 ^ (3 / 5 : ℝ))
    (hsm_log : Csm + 4 * Real.log ((2 * (A : ℝ) + 30) * Real.log L) ≤ Real.log L)
    (hslack : CM / (Real.log (w0 ^ (3 / 5 : ℝ))) ^ 2 + 1 / w0 ^ (3 / 5 : ℝ) + 160 / w0 ≤ 1 / 1000)
    (hMert : ∀ a b : ℝ, xM ≤ a → a ≤ b →
      (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
        (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + CM / (Real.log a) ^ 2 + 1 / a)
    (hEuler : ∀ z : ℝ, zV ≤ z →
      cV / (Real.log z) ^ 2 ≤
        ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < z),
          (1 - (2 : ℝ) / ((p : ℝ) - 2)))
    (hsm_bound : ∀ w : ℝ, xM + 1 ≤ w →
      (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ (p : ℝ) < w),
        (4 : ℝ) / (p : ℝ)) ≤ Csm + 4 * Real.log (Real.log w))
    (hzcut_eq : ∀ k, zcut k = z0 ^ (eExp k))
    (hR_ge2 : 2 ≤ R) (hzcut_R_ge : w0 ^ (3 / 5 : ℝ) < zcut R)
    (hr_eq : r = 5 * ⌈Real.log L⌉₊ + 5)
    (hPall_eq : Pall = (Finset.range (⌊z0⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < z0))
    (hP_disj : Disjoint P1 P2) (hP_union : P1 ∪ P2 = Pall)
    (hP1_sub : P1 ⊆ Pall) (hP2_sub : P2 ⊆ Pall)
    (hP1_lt : ∀ p ∈ P1, (p : ℝ) < w0) (hP2_ge : ∀ p ∈ P2, w0 ≤ (p : ℝ))
    (hP1_prime : ∀ p ∈ P1, Nat.Prime p) (hP2_prime : ∀ p ∈ P2, Nat.Prime p)
    (hP2_eq_U : P2 = blockUnion B R)
    (hB_def : ∀ k, B k = P2.filter (fun p : ℕ => zcut (k + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut k))
    (hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (hsupport : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset)
    (h6n : 6 ∣ n)
    (hn_good : ∀ j < R, |∑ p ∈ B j, legChi p n / (p : ℝ)| < 1 / 1000) :
    10 * cV / L ^ 2 ≤ ∑ d ∈ Dset, combWeight P1 P2 r R B d * gn n d := by
  have hLpos : 0 < L := by linarith
  have hz0_pos : 0 < z0 := by linarith
  have hsum_eq := sum_combWeight_gn hP_disj hP1_prime hP2_prime hsupport n
  have hgn_bounds_all : ∀ p ∈ Pall, 0 ≤ gn n p ∧ gn n p ≤ 1 := by
    intro p hp
    have hpr : Nat.Prime p := by rw [hPall_eq] at hp; exact (mem_filter.mp hp).2.1
    by_cases hp5 : 5 ≤ p
    · have hb := gn_prime_bounds n p hpr hp5
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      refine ⟨hb.1, hb.2.1.trans ?_⟩
      rw [div_le_one (by linarith)]
      linarith
    · have hsmall : p = 2 ∨ p = 3 := by
        have h2 := hpr.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim ((by decide : ¬ Nat.Prime 4) hpr)
      rcases hsmall with rfl | rfl
      · rw [gn_two]; norm_num
      · rw [gn_three (dvd_trans (by decide : 3 ∣ 6) h6n)]; norm_num
  have hgn_P2_half : ∀ p ∈ blockUnion B R, gn n p ≤ 1 / 2 := by
    intro p hp
    rw [← hP2_eq_U] at hp
    have hpr := hP2_prime p hp
    have hpw := hP2_ge p hp
    have hp5 : 5 ≤ p := by exact_mod_cast (show (5 : ℝ) ≤ (p : ℝ) by linarith)
    have hb := (gn_prime_bounds n p hpr hp5).2.1
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hblock_est : ∀ j < R,
      (∑ p ∈ B j, (gn n p + 2 * (gn n p) ^ 2)) ≤
        Real.log (Real.log (zcut j) / Real.log (zcut (j + 1))) + 2 / 1000 :=
    fun j hj => good_n_block_est hCM hz0_100 hw0_ge hxm_le hw35_ge hslack hzcut_eq
      hzcut_R_ge hMert hP2_prime hP2_ge hB_def hj (hn_good j hj)
  have hlog_zcut (k : ℕ) : Real.log (zcut k) = eExp k * ((1 / 24 : ℝ) * L) := by
    rw [hzcut_eq k, Real.log_rpow hz0_pos, hlogz0]
  have hnum := numerical_exp_bounds
  have hratio0 : Real.log (zcut 0) / Real.log (zcut 1) = 25 / 12 := by
    rw [hlog_zcut 0, hlog_zcut 1]
    have he0 : eExp 0 = 1 := by unfold eExp; simp
    have he1 : eExp 1 = 12 / 25 := by unfold eExp; norm_num
    rw [he0, he1, div_eq_iff (by positivity)]
    ring
  have hratiok : ∀ j, 1 ≤ j → Real.log (zcut j) / Real.log (zcut (j + 1)) = 5 / 3 := by
    intro j hj
    rw [hlog_zcut j, hlog_zcut (j + 1)]
    have hej : eExp j = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1) := by
      unfold eExp; rw [ite_eq_right (by omega : j ≠ 0)]
    have hej1 : eExp (j + 1) = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1) * (3 / 5 : ℝ) := by
      unfold eExp
      rw [ite_eq_right (by omega : j + 1 ≠ 0)]
      have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hej, hej1, div_eq_iff (by positivity)]
    ring
  have hB0_sum : (∑ p ∈ B 0, gn n p) ≤ 736 / 1000 := by
    have h1 := hblock_est 0 (by omega)
    rw [hratio0] at h1
    have hle : (∑ p ∈ B 0, gn n p) ≤ ∑ p ∈ B 0, (gn n p + 2 * (gn n p) ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (gn n p)]
    linarith [hle, h1, hnum.1]
  have hBk_sum : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, gn n p) ≤ 513 / 1000 := by
    intro j hj1 hjR
    have h1 := hblock_est j hjR
    rw [hratiok j hj1] at h1
    have hle : (∑ p ∈ B j, gn n p) ≤ ∑ p ∈ B j, (gn n p + 2 * (gn n p) ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (gn n p)]
    linarith [hle, h1, hnum.2.1]
  have hV0_bound : (∏ p ∈ B 0, (1 - gn n p)⁻¹) ≤ (25 / 12 : ℝ) * (1003 / 1000) := by
    have h1 : (∏ p ∈ B 0, (1 - gn n p)⁻¹) ≤
        ∏ p ∈ B 0, Real.exp (gn n p + 2 * (gn n p) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => inv_nonneg.mpr ?_) (fun p hp => ?_)
      · have hpU : p ∈ blockUnion B R := mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), hp⟩
        linarith [hgn_P2_half p hpU]
      · have hpU : p ∈ blockUnion B R := mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), hp⟩
        have hp2 : p ∈ P2 := by rw [hB_def 0] at hp; exact (mem_filter.mp hp).1
        exact inv_one_sub_le_exp (hgn_bounds_all p (hP2_sub hp2)).1 (hgn_P2_half p hpU)
    rw [← Real.exp_sum] at h1
    have h2 := hblock_est 0 (by omega)
    rw [hratio0] at h2
    calc
      (∏ p ∈ B 0, (1 - gn n p)⁻¹)
        ≤ Real.exp (Real.log (25 / 12 : ℝ) + 2 / 1000) := h1.trans (Real.exp_le_exp.mpr h2)
      _ = (25 / 12 : ℝ) * Real.exp (2 / 1000) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ (25 / 12 : ℝ) * (1003 / 1000) :=
          mul_le_mul_of_nonneg_left hnum.2.2.1 (by norm_num)
  have hVk_bound : ∀ j, 1 ≤ j → j < R →
      (∏ p ∈ B j, (1 - gn n p)⁻¹) ≤ (5 / 3 : ℝ) * (1003 / 1000) := by
    intro j hj1 hjR
    have h1 : (∏ p ∈ B j, (1 - gn n p)⁻¹) ≤
        ∏ p ∈ B j, Real.exp (gn n p + 2 * (gn n p) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => inv_nonneg.mpr ?_) (fun p hp => ?_)
      · have hpU : p ∈ blockUnion B R := mem_biUnion.mpr ⟨j, mem_range.mpr hjR, hp⟩
        linarith [hgn_P2_half p hpU]
      · have hpU : p ∈ blockUnion B R := mem_biUnion.mpr ⟨j, mem_range.mpr hjR, hp⟩
        have hp2 : p ∈ P2 := by rw [hB_def j] at hp; exact (mem_filter.mp hp).1
        exact inv_one_sub_le_exp (hgn_bounds_all p (hP2_sub hp2)).1 (hgn_P2_half p hpU)
    rw [← Real.exp_sum] at h1
    have h2 := hblock_est j hjR
    rw [hratiok j hj1] at h2
    calc
      (∏ p ∈ B j, (1 - gn n p)⁻¹)
        ≤ Real.exp (Real.log (5 / 3 : ℝ) + 2 / 1000) := h1.trans (Real.exp_le_exp.mpr h2)
      _ = (5 / 3 : ℝ) * Real.exp (2 / 1000) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ (5 / 3 : ℝ) * (1003 / 1000) :=
          mul_le_mul_of_nonneg_left hnum.2.2.1 (by norm_num)
  have hM2_low : (1 / 20 : ℝ) * (∏ p ∈ P2, (1 - gn n p)) ≤
      ∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p := by
    rw [hP2_eq_U]
    exact cumulativeBrun_main_lower hB_ord (gn n)
      (fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hgn_P2_half hB0_sum hBk_sum hV0_bound hVk_bound
  have hM1p_low : (∏ p ∈ P1, (1 - gn n p)) ≤ truncSum P1 (gn n) (2 * r + 2) := by
    have hb := (bonferroni_ineq P1 (gn n)
      (fun p hp => hgn_bounds_all p (hP1_sub hp)) (2 * r + 2)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    rw [hpow, one_mul] at hb
    linarith
  have hV1_nn : 0 ≤ ∏ p ∈ P1, (1 - gn n p) :=
    Finset.prod_nonneg fun p hp => by linarith [(hgn_bounds_all p (hP1_sub hp)).2]
  have hV2_nn : 0 ≤ ∏ p ∈ P2, (1 - gn n p) :=
    Finset.prod_nonneg fun p hp => by linarith [(hgn_bounds_all p (hP2_sub hp)).2]
  have hV_low : 576 * cV / L ^ 2 ≤ (∏ p ∈ P1, (1 - gn n p)) * (∏ p ∈ P2, (1 - gn n p)) :=
    good_n_V_lower hLpos hz0_zV hlogz0 hEuler hPall_eq hP_disj hP_union h6n
  have hBonf_err : elemSym P1 (gn n) (2 * r + 2) ≤ 1 / L ^ 10 :=
    good_n_bonf_err hLpos hlogL_ge2 hw0_eq hw0_ge hxm_le hsm_log hsm_bound hr_eq hP1_lt hP1_prime h6n
  rw [hsum_eq]
  have hprod_mul : (1 / 20 : ℝ) * (576 * cV / L ^ 2) ≤
      truncSum P1 (gn n) (2 * r + 2) *
        (∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gn n p) := by
    have hstep1 := mul_le_mul hM1p_low hM2_low (mul_nonneg (by norm_num) hV2_nn)
      (hV1_nn.trans hM1p_low)
    have hstep2 : (1 / 20 : ℝ) * (576 * cV / L ^ 2) ≤
        (∏ p ∈ P1, (1 - gn n p)) * ((1 / 20 : ℝ) * ∏ p ∈ P2, (1 - gn n p)) := by
      have := mul_le_mul_of_nonneg_left hV_low (by norm_num : (0 : ℝ) ≤ 1 / 20)
      linarith
    exact hstep2.trans hstep1
  have herr_small : 1 / L ^ 10 ≤ 18 * cV / L ^ 2 := by
    have hL8 : 1 / (18 * cV) ≤ L ^ 8 := by
      have h1 : 1 / (18 * cV) ≤ L := by linarith
      have h2 : L ≤ L ^ 8 := le_self_pow₀ (by linarith) (by decide)
      exact h1.trans h2
    rw [div_le_div_iff₀ (pow_pos hLpos 10) (pow_pos hLpos 2)]
    have hmul := mul_le_mul_of_nonneg_left hL8 (show (0 : ℝ) < 18 * cV by positivity).le
    have hsimp : 18 * cV * (1 / (18 * cV)) = 1 := by field_simp [hcV.ne']
    rw [hsimp] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hLpos.le 2)
    have hpow10 : L ^ 8 * L ^ 2 = L ^ 10 := by rw [← pow_add]
    linarith [hmul2, hpow10]
  have hcoef : (1 / 20 : ℝ) * (576 * cV / L ^ 2) - 18 * cV / L ^ 2 ≥ 10 * cV / L ^ 2 := by
    have hrew : (1 / 20 : ℝ) * (576 * cV / L ^ 2) - 18 * cV / L ^ 2 =
        (54 / 5 : ℝ) * (cV / L ^ 2) := by ring
    have hrew2 : 10 * cV / L ^ 2 = 10 * (cV / L ^ 2) := by ring
    rw [hrew, hrew2]
    have hnn : 0 ≤ cV / L ^ 2 := by positivity
    linarith
  linarith

private lemma main_assembly (A : ℕ) :
    ∃ X0 : ℕ, ∀ X ≥ X0,
      let Dset : Finset ℕ := (Finset.range (X + 1)).filter (fun d => 0 < d ∧ d ^ 7 ≤ X)
      ∃ E : Finset ℕ,
        (E.card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 6 ∧
        ∀ n ∈ Finset.Ioc (X / 2) X, 6 ∣ n → n ∉ E →
          ∃ lam : ℕ → ℝ,
            (∀ d ∈ Dset, |lam d| ≤ 1) ∧
            (∀ m : ℕ, 0 < m →
              (∑ d ∈ Dset.filter (fun d => d ∣ m), lam d) ≤
                if (m.primeFactorsList.all fun p => Decidable.decide (X ≤ p ^ 24)) = Bool.true
                then 1 else 0) ∧
            (2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 6) ≤
              ((goldReps n).card : ℝ) * ∑ d ∈ Dset, lam d * gn n d := by
  obtain ⟨CM, hCM, xM, hxM, hMert⟩ := mertens_Ico_upper
  obtain ⟨cV, hcV, zV, hzV, hEuler⟩ := mertens_euler_prod_lower
  have hlog_tend : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hloglog_tend : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  obtain ⟨Csm, _, hsm_bound⟩ := small_primes_sum_bound CM xM hCM hxM hMert
  -- Asymptotic conditions as X → ∞
  have hEv1 : ∀ᶠ X : ℕ in atTop,
      ((goldExc X).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 12 :=
    almost_all_goldbach_lower A
  have hEv2 : ∀ᶠ X : ℕ in atTop,
      10000 ≤ X ∧
      max 100000000 (max (Real.exp 2) (max (20000 / cV + 1) ((1 / (18 * cV)) + 1))) ≤ Real.log (X : ℝ) := by
    filter_upwards [eventually_ge_atTop (10000 : ℕ),
      hlog_tend.eventually_ge_atTop
        (max 100000000 (max (Real.exp 2) (max (20000 / cV + 1) ((1 / (18 * cV)) + 1))))] with X h1 h2
    exact ⟨h1, h2⟩
  have hEv3 : ∀ᶠ X : ℕ in atTop,
      max 100 zV ≤ (X : ℝ) ^ (1 / 24 : ℝ) ∧
      max (1000000 : ℝ) (xM + 1) ≤ ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ) := by
    have hz : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 24 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hw : Tendsto (fun X : ℕ => ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
        ((tendsto_pow_atTop (by omega : 2 * A + 30 ≠ 0)).comp hlog_tend)
    filter_upwards [hz.eventually_ge_atTop (max 100 zV),
      hw.eventually_ge_atTop (max (1000000 : ℝ) (xM + 1))] with X h1 h2
    exact ⟨h1, h2⟩
  have hEv4 : ∀ᶠ X : ℕ in atTop,
      (2 * (A : ℝ) + 30) * Real.log (Real.log (X : ℝ)) < (12 / 25 : ℝ) * (1 / 24 : ℝ) * Real.log (X : ℝ) ∧
      32 * (2 * (A : ℝ) + 30) * (Real.log (Real.log (X : ℝ))) ^ 2 ≤ (1 / 840 : ℝ) * Real.log (X : ℝ) := by
    have hl1 : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ (1 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
      eventually_log_rpow_le_rpow 1 (by norm_num)
    have hl2 : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ (2 : ℝ) ≤ y ^ (1 / 2 : ℝ) :=
      eventually_log_rpow_le_rpow 2 (by norm_num)
    have hy1 : ∀ᶠ y : ℝ in atTop, 60000 * (2 * (A : ℝ) + 30) ≤ y ^ (1 / 2 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
    filter_upwards [hlog_tend.eventually (hl1.and (hl2.and (hy1.and (eventually_ge_atTop (4 : ℝ)))))] with X h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hypos : 0 < Real.log (X : ℝ) := by linarith
    have hlog1 : Real.log (Real.log (X : ℝ)) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      rwa [Real.rpow_one] at h1
    have hlog2 : (Real.log (Real.log (X : ℝ))) ^ 2 ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa [Real.rpow_natCast] using h2
    have hy_sq : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) = Real.log (X : ℝ) := by
      rw [← Real.rpow_add hypos]; norm_num
    have hy_14 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hA_pos : (0 : ℝ) < 2 * (A : ℝ) + 30 := by positivity
    constructor
    · have hmul1 : (2 * (A : ℝ) + 30) * Real.log (Real.log (X : ℝ)) ≤
          (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hlog1.trans hy_14) hA_pos.le
      have hmul2 : 60000 * (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.log (X : ℝ) := by
        calc 60000 * (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hypos.le _)
          _ = Real.log (X : ℝ) := hy_sq
      linarith
    · have hmul1 : 32 * (2 * (A : ℝ) + 30) * (Real.log (Real.log (X : ℝ))) ^ 2 ≤
          32 * (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have hmul2 : 60000 * (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.log (X : ℝ) := by
        calc 60000 * (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hypos.le _)
          _ = Real.log (X : ℝ) := hy_sq
      have hA_nn : 0 ≤ (2 * (A : ℝ) + 30) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by positivity
      linarith
  have hEv5 : ∀ᶠ X : ℕ in atTop,
      2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤ (X : ℝ) / 24 ∧
      Csm + 4 * Real.log ((2 * (A : ℝ) + 30) * Real.log (Real.log (X : ℝ))) ≤ Real.log (Real.log (X : ℝ)) ∧
      CM / (Real.log (((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ))) ^ 2 +
        1 / ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ) +
        160 / (Real.log (X : ℝ)) ^ (2 * A + 30) ≤ 1 / 1000 := by
    have hlogA : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ ((A + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_log_rpow_le_rpow _ (by norm_num))
    have hXpow : ∀ᶠ X : ℕ in atTop, (48000000 : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
    have hlogu : ∀ᶠ u : ℝ in atTop,
        Csm + 4 * Real.log ((2 * (A : ℝ) + 30) * u) ≤ u := by
      have h1 : ∀ᶠ u : ℝ in atTop, (Real.log u) ^ (1 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        eventually_log_rpow_le_rpow 1 (by norm_num)
      have h2 : ∀ᶠ u : ℝ in atTop, 8 ≤ u ^ (1 / 2 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 8
      have h3 : ∀ᶠ u : ℝ in atTop, 2 * (Csm + 4 * Real.log (2 * (A : ℝ) + 30)) + 2 ≤ u :=
        eventually_ge_atTop _
      filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with u hu1 hu2 hu3 hu_one
      have hupos : 0 < u := by linarith
      have hApos : (0 : ℝ) < 2 * (A : ℝ) + 30 := by positivity
      rw [Real.log_mul hApos.ne' hupos.ne']
      have hlu : Real.log u ≤ u ^ (1 / 2 : ℝ) := by rwa [Real.rpow_one] at hu1
      have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add hupos]; norm_num
      have h8 : 8 * u ^ (1 / 2 : ℝ) ≤ u := by
        calc 8 * u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hu2 (Real.rpow_nonneg hupos.le _)
          _ = u := hsq
      have h4lu : 8 * Real.log u ≤ u :=
        (mul_le_mul_of_nonneg_left hlu (by norm_num : (0 : ℝ) ≤ 8)).trans h8
      have hcomb : 2 * (Csm + 4 * (Real.log (2 * (A : ℝ) + 30) + Real.log u)) + 2 ≤ u + u := by
        calc
          2 * (Csm + 4 * (Real.log (2 * (A : ℝ) + 30) + Real.log u)) + 2
            = (2 * (Csm + 4 * Real.log (2 * (A : ℝ) + 30)) + 2) + 8 * Real.log u := by ring
          _ ≤ u + u := add_le_add hu3 h4lu
      linarith only [hcomb]
    have hw_big : ∀ᶠ X : ℕ in atTop,
        4000 ≤ ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ) ∧
        640000 ≤ (Real.log (X : ℝ)) ^ (2 * A + 30) ∧
        4000 * CM ≤ (Real.log (((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ))) ^ 2 := by
      have hw1 : Tendsto (fun X : ℕ => ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
          ((tendsto_pow_atTop (by omega : 2 * A + 30 ≠ 0)).comp hlog_tend)
      have hw2 : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ (2 * A + 30)) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 * A + 30 ≠ 0)).comp hlog_tend
      have hw3 : Tendsto (fun X : ℕ =>
          (Real.log (((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ))) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp hw1)
      filter_upwards [hw1.eventually_ge_atTop 4000, hw2.eventually_ge_atTop 640000,
        hw3.eventually_ge_atTop (4000 * CM)] with X h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hlogA, hXpow, hloglog_tend.eventually hlogu, hw_big,
      eventually_ge_atTop (2 : ℕ)] with X hlA hXp hlu hw hX2
    refine ⟨?_, hlu, ?_⟩
    · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hlA' : (Real.log (X : ℝ)) ^ (A + 1) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rwa [Real.rpow_natCast] at hlA
      have h1 : 2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤
          2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlA' (by positivity)
      have h2 : 2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * 24 ≤ (X : ℝ) := by
        have hadd1 : (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have hadd2 : (X : ℝ) ^ (5 / 12 : ℝ) * (X : ℝ) ^ (7 / 12 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hXp (Real.rpow_nonneg hXpos.le (7 / 12 : ℝ))
        rw [hadd2] at hmul
        have heq : 2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * 24 =
            48000000 * (X : ℝ) ^ (7 / 12 : ℝ) := by
          rw [← hadd1]; ring
        linarith
      linarith
    · obtain ⟨hw1, hw2, hw3⟩ := hw
      have ht1 : CM / (Real.log (((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ))) ^ 2 ≤ 1 / 4000 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have ht2 : 1 / ((Real.log (X : ℝ)) ^ (2 * A + 30)) ^ (3 / 5 : ℝ) ≤ 1 / 4000 :=
        one_div_le_one_div_of_le (by norm_num) hw1
      have ht3 : 160 / (Real.log (X : ℝ)) ^ (2 * A + 30) ≤ 1 / 4000 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (hEv3.and (hEv4.and hEv5))))
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨hGold, ⟨hX10k, hLbig⟩, ⟨hz_big, hw35_big⟩, ⟨hlogw_lt, hsmall_sup⟩,
    ⟨hquad_tail, hsm_log, hslack⟩⟩ := hX0 X hX
  let L : ℝ := Real.log (X : ℝ)
  let z0 : ℝ := (X : ℝ) ^ (1 / 24 : ℝ)
  let w0 : ℝ := L ^ (2 * A + 30)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_1e8 : (100000000 : ℝ) ≤ L := (le_max_left _ _).trans hLbig
  have hL_e2 : Real.exp 2 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLbig)
  have hL_cV : 20000 / cV + 1 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
  have hL_cV2 : 1 / (18 * cV) + 1 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
  have hLpos : 0 < L := by linarith
  have hlogL_ge2 : 2 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr hL_e2
  have hz0_100 : 100 ≤ z0 := (le_max_left _ _).trans hz_big
  have hz0_zV : zV ≤ z0 := (le_max_right _ _).trans hz_big
  have hz0_pos : 0 < z0 := by linarith
  have hlogz0 : Real.log z0 = (1 / 24 : ℝ) * L := by
    dsimp [z0, L]
    rw [Real.log_rpow hXpos]
  have hw0_pos : 0 < w0 := pow_pos hLpos _
  have hw0_ge : 1000000 ≤ w0 := by
    have h1 : (1000000 : ℝ) ≤ w0 ^ (3 / 5 : ℝ) := (le_max_left _ _).trans hw35_big
    have h2 : (1 : ℝ) ≤ w0 := by
      have : (1 : ℝ) ≤ L := by linarith
      exact one_le_pow₀ this
    exact h1.trans (Real.rpow_le_self_of_one_le h2 (by norm_num))
  -- Define block cutoffs zcut j = z0 ^ (eExp j)
  let zcut : ℕ → ℝ := fun j => z0 ^ (eExp j)
  have hzcut_pos (j : ℕ) : 0 < zcut j := Real.rpow_pos_of_pos hz0_pos _
  have hzcut_0 : zcut 0 = z0 := by simp [zcut, eExp]
  have hlog_zcut (j : ℕ) : Real.log (zcut j) = eExp j * ((1 / 24 : ℝ) * L) := by
    dsimp [zcut]
    rw [Real.log_rpow hz0_pos, hlogz0]
  have hw0_lt_zcut1 : w0 < zcut 1 := by
    rw [← Real.log_lt_log_iff hw0_pos (hzcut_pos 1), hlog_zcut 1]
    have hlw : Real.log w0 = (2 * (A : ℝ) + 30) * Real.log L := by
      dsimp [w0]
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlw]
    dsimp [eExp]
    norm_num
    linarith
  have hR_ex : ∃ j : ℕ, 1 ≤ j ∧ zcut j ≤ w0 := by
    have htend : Tendsto (fun j : ℕ => (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ j * ((1 / 24 : ℝ) * L))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun j : ℕ => (3 / 5 : ℝ) ^ j) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := (h0.const_mul (12 / 25 : ℝ)).mul_const ((1 / 24 : ℝ) * L)
      simpa using h1
    have hlw_pos : 0 < Real.log w0 := Real.log_pos (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_lt_const hlw_pos)
    refine ⟨N + 1, by omega, ?_⟩
    rw [← Real.log_le_log_iff (hzcut_pos (N + 1)) hw0_pos, hlog_zcut (N + 1)]
    have heq : eExp (N + 1) = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ N := by
      unfold eExp; simp
    rw [heq]
    exact (hN N le_rfl).le
  let R : ℕ := Nat.find hR_ex
  have hR_spec : 1 ≤ R ∧ zcut R ≤ w0 := Nat.find_spec hR_ex
  have hR_ge2 : 2 ≤ R := by
    by_contra hlt
    have hR1 : R = 1 := by omega
    have := hR_spec.2
    rw [hR1] at this
    linarith
  have hR_prev : w0 < zcut (R - 1) := by
    have hmin := Nat.find_min hR_ex (show R - 1 < R by omega)
    by_contra hle
    push Not at hle
    exact hmin ⟨by omega, hle⟩
  have hzcut_R_ge : w0 ^ (3 / 5 : ℝ) < zcut R := by
    have hpow : zcut R = (zcut (R - 1)) ^ (3 / 5 : ℝ) := by
      dsimp [zcut]
      rw [← Real.rpow_mul hz0_pos.le]
      congr 1
      unfold eExp
      rw [ite_eq_right (by omega : R ≠ 0), ite_eq_right (by omega : R - 1 ≠ 0)]
      have hsub : R - 1 = (R - 1 - 1) + 1 := by omega
      nth_rw 1 [hsub]
      rw [pow_succ]
      ring
    rw [hpow]
    exact Real.rpow_lt_rpow hw0_pos.le hR_prev (by norm_num)
  have hR_le_2L : (R : ℝ) ≤ 2 * L := by
    have h1 : Real.log w0 < Real.log (zcut (R - 1)) :=
      Real.log_lt_log hw0_pos hR_prev
    have h2 : (1 : ℝ) ≤ Real.log w0 := by
      have hlt : Real.exp 1 ≤ w0 := by
        have := Real.exp_one_lt_d9
        linarith
      exact (Real.le_log_iff_exp_le hw0_pos).mpr hlt
    rw [hlog_zcut (R - 1)] at h1
    have he : eExp (R - 1) = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (R - 2) := by
      unfold eExp
      rw [ite_eq_right (by omega : R - 1 ≠ 0)]
      have hsub : R - 1 - 1 = R - 2 := by omega
      rw [hsub]
    rw [he] at h1
    have hpow_le : (5 / 3 : ℝ) ^ (R - 2) ≤ L := by
      have hpos35 : (0 : ℝ) < (3 / 5 : ℝ) ^ (R - 2) := by positivity
      have hinv : (5 / 3 : ℝ) ^ (R - 2) = ((3 / 5 : ℝ) ^ (R - 2))⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, inv_le_iff_one_le_mul₀ hpos35]
      have hsmall : (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (R - 2) * ((1 / 24 : ℝ) * L) ≤
          (3 / 5 : ℝ) ^ (R - 2) * L := by
        have hnn : 0 ≤ (3 / 5 : ℝ) ^ (R - 2) * L := by positivity
        linarith [show (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (R - 2) * ((1 / 24 : ℝ) * L) =
          (1 / 50 : ℝ) * ((3 / 5 : ℝ) ^ (R - 2) * L) by ring]
      linarith
    have hbern : 1 + (2 / 3 : ℝ) * ((R - 2 : ℕ) : ℝ) ≤ (5 / 3 : ℝ) ^ (R - 2) := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2 / 3) (R - 2)
      norm_num at hb
      linarith
    have hcast : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := Nat.cast_sub hR_ge2
    rw [hcast] at hbern
    linarith
  -- Prime sets P_all, P1, P2, blocks B j
  let Pall : Finset ℕ := (Finset.range (⌊z0⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < z0)
  let P1 : Finset ℕ := Pall.filter (fun p => (p : ℝ) < w0)
  let P2 : Finset ℕ := Pall.filter (fun p => w0 ≤ (p : ℝ))
  let B : ℕ → Finset ℕ := fun j => P2.filter (fun p => zcut (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut j)
  have hP_disj : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    linarith
  have hP_union : P1 ∪ P2 = Pall := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : (p : ℝ) < w0
      · exact Or.inl ⟨h, hlt⟩
      · push Not at hlt; exact Or.inr ⟨h, hlt⟩
  have hP1_prime : ∀ p ∈ P1, Nat.Prime p := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hP2_prime : ∀ p ∈ P2, Nat.Prime p := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p := by
    intro j1 j2 hlt _ p hp q hq
    have hp_lo : zcut (j1 + 1) ≤ (p : ℝ) := (mem_filter.mp hp).2.1
    have hq_hi : (q : ℝ) < zcut j2 := (mem_filter.mp hq).2.2
    have hmono_z : zcut j2 ≤ zcut (j1 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (eExp_mono hlt)
    exact_mod_cast (lt_of_lt_of_le hq_hi (hmono_z.trans hp_lo))
  have hP2_eq_U : P2 = blockUnion B R := by
    ext p
    simp only [blockUnion, mem_biUnion, mem_range, B, mem_filter]
    constructor
    · intro hp2
      have hpw : w0 ≤ (p : ℝ) := (mem_filter.mp hp2).2
      have hpz : (p : ℝ) < zcut 0 := by rw [hzcut_0]; exact (mem_filter.mp (mem_filter.mp hp2).1).2.2
      have hex : ∃ j, j < R ∧ zcut (j + 1) ≤ (p : ℝ) :=
        ⟨R - 1, by omega, by rw [show R - 1 + 1 = R by omega]; exact hR_spec.2.trans hpw⟩
      let j := Nat.find hex
      have hj := Nat.find_spec hex
      refine ⟨j, hj.1, hp2, hj.2, ?_⟩
      by_cases hj0 : j = 0
      · rw [hj0]; exact hpz
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        by_contra hge
        push Not at hge
        exact hmin ⟨by omega, by rwa [show j - 1 + 1 = j by omega]⟩
    · rintro ⟨_, _, hp2, _⟩
      exact hp2
  -- Quad exception set
  let Nset : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n)
  let badBlock : ℕ → Finset ℕ := fun j =>
    Nset.filter (fun n => (1 / 1000 : ℝ) ≤ |∑ p ∈ B j, legChi p n / (p : ℝ)|)
  let quadExc : Finset ℕ := (Finset.range R).biUnion badBlock
  have hquad_card : (quadExc.card : ℝ) * L ^ A ≤ (X : ℝ) / 12 := by
    have hblock_card : ∀ j < R, ((badBlock j).card : ℝ) ≤
        1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ)) := by
      intro j hj
      have hB_info : ∀ p ∈ B j, Nat.Prime p ∧ w0 ≤ (p : ℝ) ∧ (p : ℝ) < (X : ℝ) ^ (1 / 24 : ℝ) := by
        intro p hp
        have hp2 := (mem_filter.mp hp).1
        have hpall := (mem_filter.mp hp2).1
        exact ⟨(mem_filter.mp hpall).2.1, (mem_filter.mp hp2).2, (mem_filter.mp hpall).2.2⟩
      have hmom := quad_second_moment X (by omega) (B j) w0 (by linarith) hB_info
      have hmarkov : ((badBlock j).card : ℝ) * (1 / 1000 : ℝ) ^ 2 ≤
          ∑ n ∈ Nset, (∑ p ∈ B j, legChi p n / (p : ℝ)) ^ 2 := by
        calc
          ((badBlock j).card : ℝ) * (1 / 1000 : ℝ) ^ 2
            = ∑ _n ∈ badBlock j, (1 / 1000 : ℝ) ^ 2 := by simp
          _ ≤ ∑ n ∈ badBlock j, (∑ p ∈ B j, legChi p n / (p : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hge := (mem_filter.mp hn).2
              rw [← sq_abs (∑ p ∈ B j, legChi p n / (p : ℝ))]
              exact pow_le_pow_left₀ (by norm_num) hge 2
          _ ≤ ∑ n ∈ Nset, (∑ p ∈ B j, legChi p n / (p : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => sq_nonneg _)
      have hcomb := hmarkov.trans hmom
      linarith
    have hbi_le : (quadExc.card : ℝ) ≤ ∑ j ∈ Finset.range R, ((badBlock j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : (∑ j ∈ Finset.range R, ((badBlock j).card : ℝ)) ≤
        (R : ℝ) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) := by
      calc
        (∑ j ∈ Finset.range R, ((badBlock j).card : ℝ))
          ≤ ∑ _j ∈ Finset.range R, (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) :=
            Finset.sum_le_sum fun j hj => hblock_card j (mem_range.mp hj)
        _ = (R : ℝ) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) := by simp
    have hterm1 : 4000000 * (X : ℝ) * L ^ (A + 1) / w0 ≤ (X : ℝ) / 24 := by
      have hpow_ge : L ^ (A + 1) * L ≤ w0 := by
        dsimp [w0]
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hmul1 : 4000000 * (X : ℝ) * L ^ (A + 1) * 24 ≤ (X : ℝ) * (L ^ (A + 1) * L) := by
        have h1 : 96000000 * ((X : ℝ) * L ^ (A + 1)) ≤ L * ((X : ℝ) * L ^ (A + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show 4000000 * (X : ℝ) * L ^ (A + 1) * 24 = 96000000 * ((X : ℝ) * L ^ (A + 1)) by ring,
          show (X : ℝ) * (L ^ (A + 1) * L) = L * ((X : ℝ) * L ^ (A + 1)) by ring]
      have hmul2 : (X : ℝ) * (L ^ (A + 1) * L) ≤ (X : ℝ) * w0 :=
        mul_le_mul_of_nonneg_left hpow_ge hXpos.le
      rw [div_le_div_iff₀ hw0_pos (by norm_num)]
      linarith
    have hsplit_all :
        (2 * L) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) * L ^ A =
        4000000 * (X : ℝ) * L ^ (A + 1) / w0 +
        2000000 * (X : ℝ) ^ (1 / 12 : ℝ) * L ^ (A + 1) := by
      rw [pow_succ]; ring
    have h1 : (quadExc.card : ℝ) * L ^ A ≤
        (R : ℝ) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) * L ^ A :=
      mul_le_mul_of_nonneg_right (hbi_le.trans hsum_le) (pow_nonneg hLpos.le A)
    have h2 : (R : ℝ) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) * L ^ A ≤
        (2 * L) * (1000000 * (2 * (X : ℝ) / w0 + (X : ℝ) ^ (1 / 12 : ℝ))) * L ^ A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR_le_2L (by positivity))
        (pow_nonneg hLpos.le A)
    linarith [h1, h2, hsplit_all, hterm1, hquad_tail]
  -- Combined exception set E = goldExc X ∪ quadExc
  let Dset : Finset ℕ := (Finset.range (X + 1)).filter (fun d => 0 < d ∧ d ^ 7 ≤ X)
  let r : ℕ := 5 * ⌈Real.log L⌉₊ + 5
  have hsupport : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset :=
    good_n_support hXpos rfl rfl hz0_100 rfl hw0_ge hlogL_ge2 hsmall_sup rfl
      (by omega) hP_disj (fun p hp => (mem_filter.mp hp).2) hP2_prime hP2_eq_U hB_ord
      (fun j _ p hp => ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩) (fun _ => rfl) rfl
  have hsieve_cond : ∀ m : ℕ, 0 < m →
      (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) ≤
        if (m.primeFactorsList.all fun p => Decidable.decide (X ≤ p ^ 24)) = Bool.true
        then 1 else 0 :=
    good_n_sieve_cond hXpos rfl hz0_pos rfl hP_disj hP_union hP1_prime hP2_prime hP2_eq_U
      hB_ord hsupport
  refine ⟨goldExc X ∪ quadExc, ?_, ?_⟩
  · have hcu : ((goldExc X ∪ quadExc).card : ℝ) ≤ ((goldExc X).card : ℝ) + (quadExc.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hmul := mul_le_mul_of_nonneg_right hcu (pow_nonneg hLpos.le A)
    linarith [hGold, hquad_card]
  · intro n hnI h6n hnNotE
    have hn_not_gold : n ∉ goldExc X := fun h => hnNotE (mem_union_left _ h)
    have hn_not_quad : n ∉ quadExc := fun h => hnNotE (mem_union_right _ h)
    have hn_even : Even n := by
      obtain ⟨k, rfl⟩ := h6n
      exact ⟨3 * k, by ring⟩
    have hgold_low : (X : ℝ) / 100000 ≤ ((goldReps n).card : ℝ) * L ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact hn_not_gold (mem_filter.mpr ⟨hnI, hn_even, hlt⟩)
    have hn_good : ∀ j < R, |∑ p ∈ B j, legChi p n / (p : ℝ)| < 1 / 1000 := by
      intro j hj
      by_contra hge
      push Not at hge
      apply hn_not_quad
      exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨mem_filter.mpr ⟨hnI, h6n⟩, hge⟩⟩
    refine ⟨combWeight P1 P2 r R B, fun d _ => abs_combWeight_le_one P1 P2 r R B d,
      hsieve_cond, ?_⟩
    have hmain_sieve : 10 * cV / L ^ 2 ≤ ∑ d ∈ Dset, combWeight P1 P2 r R B d * gn n d :=
      good_n_sieve_lower hCM hcV hL_1e8 hL_cV2 hlogL_ge2 hz0_100 hz0_zV hlogz0 rfl hw0_ge
        ((le_max_right _ _).trans hw35_big) ((le_max_left _ _).trans hw35_big) hsm_log hslack
        hMert hEuler hsm_bound (fun _ => rfl) hR_ge2 hzcut_R_ge rfl rfl hP_disj hP_union
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun p hp => (mem_filter.mp hp).2) (fun p hp => (mem_filter.mp hp).2)
        hP1_prime hP2_prime hP2_eq_U (fun _ => rfl) hB_ord hsupport h6n hn_good
    have hgold_div : (X : ℝ) / (100000 * L ^ 2) ≤ ((goldReps n).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hprod_final :
        ((X : ℝ) / (100000 * L ^ 2)) * (10 * cV / L ^ 2) ≤
          ((goldReps n).card : ℝ) * ∑ d ∈ Dset, combWeight P1 P2 r R B d * gn n d :=
      mul_le_mul hgold_div hmain_sieve (by positivity) (Nat.cast_nonneg _)
    have htarget : (2 : ℝ) * ((X : ℝ) / L ^ 6) ≤ ((X : ℝ) / (100000 * L ^ 2)) * (10 * cV / L ^ 2) := by
      have hL2 : 20000 / cV ≤ L ^ 2 := by
        have h1 : 20000 / cV ≤ L := by linarith
        have h2 : L ≤ L ^ 2 := le_self_pow₀ (by linarith) (by decide)
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hL2 hcV.le
      have hsimp : cV * (20000 / cV) = 20000 := by field_simp [hcV.ne']
      rw [hsimp] at hmul
      have hrew1 : ((X : ℝ) / (100000 * L ^ 2)) * (10 * cV / L ^ 2) =
          (cV * L ^ 2 / 10000) * ((X : ℝ) / L ^ 6) := by
        field_simp [hLpos.ne']
        ring
      rw [hrew1]
      have hcoef : (2 : ℝ) ≤ cV * L ^ 2 / 10000 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    exact htarget.trans hprod_final

end FinalAssembly

end Conjectures.Cuts.Taskd0d068c7_aux

theorem Conjectures.Cuts.Taskd0d068c7dcb9fe04b8e42178 :
  ∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       have x6 : ℕ → ℕ → Finset ℕ := fun (x6 x7 : ℕ) => {x8 ∈ Finset.range x7 | x8.Coprime x7 ∧ (x6 + x7 - x8).Coprime x7};       have x7 : ℕ → ℕ → Finset ℕ := fun (x7 x8 : ℕ) => {x9 ∈ x6 x7 x8 | x8 ∣ (2 : ℕ) * x9 * (x7 + x8 - x9) + (1 : ℕ)};       have x8 : Finset ℕ := {x8 ∈ Finset.range (x3 + (1 : ℕ)) | (0 : ℕ) < x8 ∧ x8 ^ (7 : ℕ) ≤ x3};       have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => ↑(x5 x9).card / ↑(x6 x9 x10).card;       ∃ (x10 : Finset ℕ), ↑x10.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (6 : ℝ) ∧ ∀ x11 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3, (6 : ℕ) ∣ x11 → x11 ∉ x10 → ∃ (x15 : ℕ → ℝ), (∀ x16 ∈ x8, |x15 x16| ≤ (1 : ℝ)) ∧ (∀ (x16 : ℕ), (0 : ℕ) < x16 → ∑ x18 ∈ x8 with x18 ∣ x16, x15 x18 ≤ if (x16.primeFactorsList.all fun (x18 : ℕ) => Decidable.decide (x3 ≤ x18 ^ (24 : ℕ))) = Bool.true then (1 : ℝ) else (0 : ℝ)) ∧ (2 : ℝ) * (↑x3 / Real.log ↑x3 ^ (6 : ℕ)) ≤ ∑ x16 ∈ x8, x15 x16 * ∑ x17 ∈ x7 x11 x16, x9 x11 x16 := by
  intro x1
  obtain ⟨x2, hx2⟩ := Conjectures.Cuts.Taskd0d068c7_aux.main_assembly x1
  refine ⟨x2, fun x3 hx3 => ?_⟩
  dsimp only
  obtain ⟨x10, hx10_card, hx10_good⟩ := hx2 x3 hx3
  refine ⟨x10, hx10_card, fun x11 hx11 h6 hx11_not => ?_⟩
  obtain ⟨x15, hx15_abs, hx15_sieve, hx15_main⟩ := hx10_good x11 hx11 h6 hx11_not
  refine ⟨x15, hx15_abs, hx15_sieve, ?_⟩
  refine hx15_main.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  change ((Conjectures.Cuts.Taskd0d068c7_aux.goldReps x11).card : ℝ) *
      (x15 d * (((Conjectures.Cuts.Taskd0d068c7_aux.Qset x11 d).card : ℝ) /
        ((Conjectures.Cuts.Taskd0d068c7_aux.Uset x11 d).card : ℝ))) =
    x15 d * (((Conjectures.Cuts.Taskd0d068c7_aux.Qset x11 d).card : ℝ) *
      (((Conjectures.Cuts.Taskd0d068c7_aux.goldReps x11).card : ℝ) /
        ((Conjectures.Cuts.Taskd0d068c7_aux.Uset x11 d).card : ℝ)))
  ring
