import Mathlib
import Conjectures.Goldbach.B13NondividingResidueReduction
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Goldbach.Type2MovingDiagonalMoment
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.Goldbach.Type2CornerMoebiusTruncation

section
/- The frozen denominator band is narrowed in frozen_iff_transition. -/

open MeasureTheory Finset Conjectures.Goldbach.AnalyticLargeSieve_aux

namespace GoldbachB22Band

noncomputable def spectrum (N : ℕ) (w : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ range N, w k * Ex ((k : ℝ) * x)

noncomputable def samples (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 D).sigma fun q => (range q).filter fun a => a.Coprime q

noncomputable def center (i : Σ _ : ℕ, ℕ) : ℝ := (i.2 : ℝ) / i.1

theorem translated_samples (N D : ℕ) (w : ℕ → ℂ) (t : ℝ) :
    (∑ i ∈ samples D, ‖spectrum N w (center i + t)‖^2) ≤
      (Real.pi * N + (D : ℝ)^2) * ∑ k ∈ range N, ‖w k‖^2 := by
  let shifted (k : ℕ) := w k * Ex ((k : ℝ) * t)
  have trans (x : ℝ) : spectrum N w (x + t) = spectrum N shifted x := by
    unfold spectrum
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, Ex_add]
    dsimp only [shifted]
    ring
  have h := large_sieve 0 N D shifted
  simp only [zero_add, Nat.Ico_zero_eq_range] at h
  change (∑ q ∈ Icc 1 D, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    ‖spectrum N shifted ((a : ℝ)/q)‖^2) ≤ _ at h
  simpa only [trans, samples, Finset.sum_sigma, center, shifted, norm_mul, norm_Ex, mul_one]
    using h

theorem spectrum_continuous (N : ℕ) (w : ℕ → ℂ) : Continuous (spectrum N w) := by
  unfold spectrum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact continuous_Ex.comp (continuous_const.mul continuous_id)

set_option maxHeartbeats 600000 in
/-- A measurable subregion of the unit interval, covered by windows of a common
radius around reduced fractions with denominators up to D. Each numerator is
strictly below its denominator, which is automatic on the new denominator band. -/
theorem window_energy (N D : ℕ) (w : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (s : Set ℝ) (hs : MeasurableSet s) (hunit : s ⊆ Set.Icc 0 1)
    (cover : ∀ x ∈ s, ∃ i ∈ samples D, |x - center i| ≤ r) :
    (∫ x in s, ‖spectrum N w x‖^2) ≤
      2*r * ((Real.pi * N + (D : ℝ)^2) * ∑ k ∈ range N, ‖w k‖^2) := by
  classical
  let g (x : ℝ) := ‖spectrum N w x‖^2
  let cells (i : Σ _ : ℕ, ℕ) := Set.Icc (center i - r) (center i + r)
  let grid := samples D
  have hg : Continuous g := (spectrum_continuous N w).norm.pow 2
  have nonneg (x : ℝ) : 0 ≤ g x := sq_nonneg _
  have hc (i) : MeasurableSet (cells i) := measurableSet_Icc
  have intcell (i) : Integrable ((cells i).indicator g) :=
    ((hg.continuousOn.integrableOn_Icc).integrable_indicator (hc i))
  have hi : IntegrableOn g s := hg.continuousOn.integrableOn_Icc.mono_set hunit
  have mass : (∫ x in s, g x) ≤ ∑ i ∈ grid, ∫ x in cells i, g x := by
    have eqsum : (∑ i ∈ grid, ∫ x in cells i, g x) =
        ∫ x, ∑ i ∈ grid, (cells i).indicator g x := by
      rw [integral_finsetSum grid (fun i _ => intcell i)]
      exact sum_congr rfl fun i _ => (integral_indicator (hc i)).symm
    rw [← integral_indicator hs, eqsum]
    apply integral_mono (hi.integrable_indicator hs) (integrable_finsetSum _ (fun i _ => intcell i))
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨i, hidx, hdist⟩ := cover x hx
      obtain ⟨hleft, hright⟩ := abs_le.mp hdist
      have hw : x ∈ cells i := ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hx]
      calc
        g x = (cells i).indicator g x := (Set.indicator_of_mem hw _).symm
        _ ≤ _ := single_le_sum (s := grid) (f := fun j => (cells j).indicator g x)
          (fun j _ => Set.indicator_nonneg (fun t _ => nonneg t) x) hidx
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => nonneg _) _)
  have shift (i : Σ _ : ℕ, ℕ) :
      (∫ x in cells i, g x) = ∫ t in -r..r, g (center i + t) := by
    change (∫ x in Set.Icc (center i-r) (center i+r), g x) = _
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : center i - r ≤ center i + r)]
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left g (center i) (a := -r) (b := r)).symm
  have cg (i : Σ _ : ℕ, ℕ) : Continuous (fun t => g (center i + t)) :=
    hg.comp (continuous_const.add continuous_id)
  simp_rw [shift] at mass
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (cg i).intervalIntegrable (-r) r)] at mass
  refine mass.trans ?_
  let budget := (Real.pi * N + (D : ℝ)^2) * ∑ k ∈ range N, ‖w k‖^2
  have bound := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hr)
    ((continuous_finsetSum grid (fun i _ => cg i)).intervalIntegrable (-r) r)
    (intervalIntegrable_const (c := budget)) (fun t _ => translated_samples N D w t)
  refine bound.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [budget]
  ring

def arcs (n H D : ℕ) : Set ℝ :=
  {x | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧
    |x - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}

theorem denominator_shell_cover (n H D B : ℕ) (hn : 0 < n) (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ arcs n H D \ arcs n H B) :
    ∃ i ∈ samples D, |x - center i| ≤ (H : ℝ)/(((B+1 : ℕ) : ℝ)*n) := by
  obtain ⟨⟨q,a,hq,hd,ha,hcop,hwidth⟩, hout⟩ := hx
  have hgt : B < q := by
    by_contra! h
    exact hout ⟨q,a,hq,h,ha,hcop,hwidth⟩
  have halt : a < q := by
    rcases lt_or_eq_of_le ha with h | heq
    · exact h
    · subst a
      have h1 : q = 1 := by simpa using hcop
      omega
  refine ⟨⟨q,a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hd⟩,
    mem_filter.mpr ⟨mem_range.mpr halt,hcop⟩⟩, hwidth.trans ?_⟩
  have hr : ((B+1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hgt
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))

end GoldbachB22Band

namespace GoldbachB22Band
open MeasureTheory Finset GoldbachTransitionSquare

theorem shell_pair_bound (n H D B : ℕ) (hn : 0 < n) (hB : 1 ≤ B) (w : ℕ → ℝ) :
    ‖pairIntegral (wide n D H \ wide n B H) n w w‖ ≤
      2 * ((H : ℝ) / (((B+1 : ℕ) : ℝ)*n)) *
        ((Real.pi * (n+1 : ℕ) + (D : ℝ)^2) * ∑ k ∈ range (n+1), (w k)^2) := by
  let s := wide n D H \ wide n B H
  let t := Set.Ioc (0 : ℝ) 1 ∩ s
  have hs : MeasurableSet s := (wide_measurable n D H).diff (wide_measurable n B H)
  have ht : MeasurableSet t := measurableSet_Ioc.inter hs
  have hunit : t ⊆ Set.Icc 0 1 := fun _ hx => ⟨hx.1.1.le, hx.1.2⟩
  let c := fun k => (w k : ℂ)
  have hcover (x : ℝ) (hx : x ∈ t) := denominator_shell_cover n H D B hn hB (x := x) hx.2
  have he := window_energy (n+1) D c (r := (H : ℝ) / (((B+1 : ℕ) : ℝ)*n))
    (by positivity) t ht hunit hcover
  have hnorm (x : ℝ) :
      ‖fourierSum n w x * fourierSum n w x * GoldbachTransitionSquare.phase (-(n:ℝ)*x)‖ =
        ‖spectrum (n+1) c x‖^2 := by
    rw [norm_mul, norm_mul, GoldbachTransitionSquare.norm_phase, mul_one, sq]
    rfl
  change ‖intervalIntegral (s.indicator _) 0 1 volume‖ ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs]
  calc
    _ ≤ ∫ x in t, ‖fourierSum n w x * fourierSum n w x *
        GoldbachTransitionSquare.phase (-(n:ℝ)*x)‖ := norm_integral_le_integral_norm _
    _ = ∫ x in t, ‖spectrum (n+1) c x‖^2 := by simp_rw [hnorm]
    _ ≤ _ := by simpa only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs] using he

end GoldbachB22Band

open Finset GoldbachTransitionSquare
namespace GoldbachB22Band

theorem full_weight_le_divisors_log (U L B m : ℕ) :
    |band U L B ArithmeticFunction.vonMangoldt m| ≤
      (m.divisors.card : ℝ) * Real.log m := by
  let F := m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m/a)
  let Λ := ArithmeticFunction.vonMangoldt
  change |∑ a ∈ F, lowMoebiusWeight U a * Λ (m/a)| ≤ _
  calc
    _ ≤ ∑ a ∈ F, ‖lowMoebiusWeight U a * Λ (m/a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ F, (m.divisors.card : ℝ) * Λ (m/a) := by
      refine sum_le_sum fun a ha => ?_
      have hdiv := (mem_filter.mp ha).1
      have hle : a.divisors.card ≤ m.divisors.card := card_le_card
        (Nat.divisors_subset_of_dvd (Nat.ne_zero_of_mem_divisors hdiv)
          (Nat.dvd_of_mem_divisors hdiv))
      have hpos : 0 ≤ Λ (m/a) := ArithmeticFunction.vonMangoldt_nonneg
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right
        ((abs_lowMoebiusWeight_le U a).trans (by exact_mod_cast hle)) hpos
    _ ≤ ∑ a ∈ m.divisors, (m.divisors.card : ℝ) * Λ (m/a) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
        mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by rw [← mul_sum, Nat.sum_div_divisors, ArithmeticFunction.vonMangoldt_sum]

theorem full_weight_log_energy (n U L B : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ range (n+1), (band U L B ArithmeticFunction.vonMangoldt m)^2) ≤
      (n : ℝ) * (1 + Real.log n)^5 := by
  let w := band U L B ArithmeticFunction.vonMangoldt
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hb (m : ℕ) (hm : m ∈ Ioc 0 n) : ‖w m‖ ≤ (1 + Real.log n) * m.divisors.card := by
    obtain ⟨hmpos,hmle⟩ := mem_Ioc.mp hm
    have h : Real.log m ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmle)
    exact (full_weight_le_divisors_log U L B m).trans
      ((mul_le_mul_of_nonneg_left (show Real.log m ≤ 1 + Real.log n by linarith)
        (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have summed := OAI.Problem337.DivisorSquareMean.sum_norm_sq_le_log_of_subset
    w (Ioc 0 n) n (1 + Real.log n) (fun _ hx => hx) hb
  have range_eq : range (n+1) = insert 0 (Ioc 0 n) := by
    ext m
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  change (∑ m ∈ range (n+1), (w m)^2) ≤ _
  rw [range_eq, sum_insert (by simp)]
  have hzero : w 0 = 0 := by simp [w, band]
  simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_add]
  simp only [Real.norm_eq_abs, sq_abs] at summed
  exact summed.trans_eq (by ring)

end GoldbachB22Band

open scoped Topology
open Finset Filter TypeTwoDiagonal GoldbachTransitionSquare

namespace GoldbachBandExponent
noncomputable section

def height (n : ℕ) := 256 * cutoffB n * (Nat.log 2 (n + 2))^2
def ceilingDenom (n : ℕ) := max (cutoffB n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊
def weight (n : ℕ) := band (cutoffU n) (cutoffL n) (cutoffB n) ArithmeticFunction.vonMangoldt

-- The base-two logarithm bound is adapted from Type2MovingDiagonalMoment, Apache-2.0.
private theorem log2_le (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have square : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logarithm := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) square
  rw [Real.log_pow] at logarithm
  norm_num at logarithm
  have divided := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have multiplied := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [logarithm, divided, multiplied]

def logScale (n : ℕ) : ℝ := 1 + Real.log n
def logCut (n : ℕ) : ℕ := ⌈(cutoffB n : ℝ) * (logScale n)^8⌉₊
def logCostBound : ℝ := 8192 * (2*Real.pi+1)

def logBandCost (n : ℕ) (mass : ℝ) : ℝ :=
  2 * ((height n : ℝ) / (((logCut n:ℝ)+1) * n)) *
    (Real.pi * ((n:ℝ)+1) + (ceilingDenom n:ℝ)^2) * mass

theorem logBandCost_le (n : ℕ) (hn : 2 ≤ n) (mass : ℝ)
    (hM : mass ≤ (n:ℝ)*(logScale n)^5) :
    logBandCost n mass ≤ logCostBound * n / logScale n := by
  let L := logScale n
  let B : ℝ := cutoffB n
  let Q : ℝ := (logCut n : ℝ)+1
  let A : ℝ := Real.pi*((n:ℝ)+1)+(ceilingDenom n:ℝ)^2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have L1 : 1 ≤ L := by dsimp [L, logScale]; linarith [Real.log_nonneg hn1]
  have L0 : 0 < L := zero_lt_one.trans_le L1
  have B0 : 0 ≤ B := Nat.cast_nonneg _
  have Q0 : 0 < Q := by dsimp [Q]; positivity
  have cut : B*L^8 ≤ Q := (Nat.le_ceil (B*L^8)).trans (by dsimp [Q,logCut,B,L]; linarith)
  have hh : (height n : ℝ) ≤ 4096*B*L^2 := by
    have lg : (Nat.log 2 (n+2) : ℝ) ≤ 4*L := by dsimp [L,logScale]; linarith [log2_le n hn]
    have natlog0 : (0:ℝ) ≤ Nat.log 2 (n+2) := Nat.cast_nonneg _
    dsimp only [height]
    push_cast
    change 256*B*(_)^2 ≤ _
    calc
      _ ≤ 256*B*(4*L)^2 := by gcongr
      _ = _ := by ring
  have hd : (ceilingDenom n : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    dsimp [ceilingDenom]
    rw [Nat.cast_max]
    apply max_le
    · exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    · exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hd2 : (ceilingDenom n : ℝ)^2 ≤ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2).trans_eq (Real.sq_sqrt hn0.le)
  have ha : A ≤ (2*Real.pi+1)*n := by
    dsimp only [A]
    nlinarith only [hd2, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn1)]
  have A0 : 0 ≤ A := by dsimp only [A]; positivity
  have C0 : 0 ≤ logCostBound := by dsimp [logCostBound]; positivity
  change 2*((height n : ℝ)/(Q*n))*A*mass ≤ logCostBound*n/L
  rw [show 2*((height n : ℝ)/(Q*n))*A*mass = (2*(height n:ℝ)*A*mass)/(Q*n) by ring,
    div_le_div_iff₀ (mul_pos Q0 hn0) L0]
  calc
    _ ≤ 2*(height n:ℝ)*A*((n:ℝ)*L^5)*L := by gcongr
    _ ≤ 2*(4096*B*L^2)*((2*Real.pi+1)*n)*((n:ℝ)*L^5)*L := by gcongr
    _ = (logCostBound*(n:ℝ)^2)*(B*L^8) := by dsimp [logCostBound]; ring
    _ ≤ (logCostBound*(n:ℝ)^2)*Q := mul_le_mul_of_nonneg_left cut (by positivity)
    _ = _ := by ring

theorem logBandCost_small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ mass : ℝ,
    mass ≤ (n:ℝ)*(logScale n)^5 → logBandCost n mass ≤ ε*(n:ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hL : Tendsto logScale atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [logScale]; linarith) hlog
  have lim : Tendsto (fun n : ℕ => logCostBound / logScale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const hε)
  refine ⟨max 2 N, fun n hn mass hm => ?_⟩
  calc
    _ ≤ logCostBound*n/logScale n := logBandCost_le n ((le_max_left _ _).trans hn) mass hm
    _ = (logCostBound/logScale n)*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hN n ((le_max_right _ _).trans hn)).le (Nat.cast_nonneg _)

end
end GoldbachBandExponent

namespace GoldbachB22Band
open Finset GoldbachBandExponent GoldbachTransitionSquare MeasureTheory
noncomputable section

def shell (n : ℕ) (lo : ℕ) : Set ℝ := wide n (ceilingDenom n) (height n) \ wide n lo (height n)

def shellValue (n lo : ℕ) : ℂ := pairIntegral (shell n lo) n (weight n) (weight n)

theorem shell_mono_cut (n : ℕ) (hn : 2 ≤ n) : 1 ≤ cutoffB n ∧ cutoffB n ≤ logCut n := by
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hB : 1 ≤ cutoffB n := Nat.floor_pos.mpr (Real.one_le_rpow hone (by norm_num))
  have hL : 1 ≤ logScale n := by dsimp [logScale]; linarith [Real.log_nonneg hone]
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 8)) (Nat.cast_nonneg (cutoffB n) (α := ℝ))
  rw [mul_one] at h
  have hK := h.trans (Nat.le_ceil _)
  exact ⟨hB, by exact_mod_cast hK⟩

theorem polylog_shell_budget (n : ℕ) (hn : 2 ≤ n) :
    ‖shellValue n (logCut n)‖ ≤
      logBandCost n (∑ m ∈ range (n+1), (weight n m)^2) := by
  have h := shell_mono_cut n hn
  have estimate := shell_pair_bound n (height n) (ceilingDenom n) (logCut n)
    (by omega) (h.1.trans h.2) (weight n)
  simpa only [shellValue, shell, logBandCost, Nat.cast_add, Nat.cast_one, mul_assoc] using estimate

theorem polylog_shell_bound (n : ℕ) (hn : 2 ≤ n) :
    ‖shellValue n (logCut n)‖ ≤ logCostBound*n/logScale n := by
  exact (polylog_shell_budget n hn).trans (logBandCost_le n hn _
    (full_weight_log_energy n _ _ _ (by omega)))

theorem polylog_shell_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖shellValue n (logCut n)‖ ≤ ε*n := by
  obtain ⟨N,hN⟩ := logBandCost_small ε hε
  refine ⟨max 2 N, fun n hn => ?_⟩
  have hn2 := (le_max_left 2 N).trans hn
  exact (polylog_shell_budget n hn2).trans
    (hN n ((le_max_right 2 N).trans hn) _ (full_weight_log_energy n _ _ _ (by omega)))

def transitionSet (n : ℕ) := shell n (cutoffB n) ∩ wide n (logCut n) (height n)
def transitionValue (n : ℕ) := pairIntegral (transitionSet n) n (weight n) (weight n)

theorem split_at_log_cut (n : ℕ) (hn : 2 ≤ n) :
    shellValue n (cutoffB n) = transitionValue n + shellValue n (logCut n) := by
  let A := wide n (cutoffB n) (height n)
  let K := wide n (logCut n) (height n)
  let D := wide n (ceilingDenom n) (height n)
  let f := fun x : ℝ => fourierSum n (weight n) x * fourierSum n (weight n) x *
    GoldbachTransitionSquare.phase (-(n:ℝ)*x)
  have hAK : A ⊆ K := by
    rintro x ⟨q,a,hq,hb,ha,hc,hx⟩
    exact ⟨q,a,hq,hb.trans (shell_mono_cut n hn).2,ha,hc,hx⟩
  have hA : MeasurableSet A := wide_measurable ..
  have hK : MeasurableSet K := wide_measurable ..
  have hD : MeasurableSet D := wide_measurable ..
  have hnear := integrable_pair _ ((hD.diff hA).inter hK) n (weight n) (weight n)
  have hfar := integrable_pair _ (hD.diff hK) n (weight n) (weight n)
  change (∫ x in (0:ℝ)..1, (D \ A).indicator f x) =
    (∫ x in (0:ℝ)..1, ((D \ A) ∩ K).indicator f x) +
    ∫ x in (0:ℝ)..1, (D \ K).indicator f x
  rw [← intervalIntegral.integral_add hnear hfar]
  apply intervalIntegral.integral_congr
  intro x _
  change (D \ A).indicator f x = ((D \ A) ∩ K).indicator f x + (D \ K).indicator f x
  have hsplit : ((D \ A) ∩ K) ∪ (D \ K) = D \ A := by
    ext y
    have hAKy : y ∈ A → y ∈ K := fun hy => hAK hy
    change (((y ∈ D ∧ y ∉ A) ∧ y ∈ K) ∨ (y ∈ D ∧ y ∉ K)) ↔ (y ∈ D ∧ y ∉ A)
    tauto
  have hdj : Disjoint ((D \ A) ∩ K) (D \ K) :=
    Set.disjoint_left.mpr fun _ hy hz => hz.2 hy.2
  have hi := congrFun (Set.indicator_union_of_disjoint (f := f) hdj) x
  simpa only [hsplit, Pi.add_apply] using hi

theorem shell_small_iff_transition :
    smallEven (fun n => shellValue n (cutoffB n)) ↔ smallEven transitionValue := by
  have diff (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖shellValue n (cutoffB n) - transitionValue n‖ ≤ ε*n := by
    obtain ⟨N,hN⟩ := polylog_shell_small ε hε
    filter_upwards [Filter.eventually_ge_atTop (max 2 N)] with n hn
    rw [split_at_log_cut n ((le_max_left ..).trans hn), add_sub_cancel_left]
    exact hN n ((le_max_right ..).trans hn)
  constructor
  · apply smallEven_transfer
    intro ε hε
    filter_upwards [diff ε hε] with n hn
    rwa [norm_sub_rev]
  · exact smallEven_transfer diff

end
end GoldbachB22Band

theorem GoldbachB22Band.frozen_iff_transition : (
∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8 \ x10 x7).indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ)
) ↔ GoldbachTransitionSquare.smallEven GoldbachB22Band.transitionValue :=
  GoldbachB22Band.shell_small_iff_transition


open Finset

namespace GoldbachB22ShortCharacter

theorem cancel_divisor {d : ℕ} (g m : ℕ) (hd : 0 < d) :
    d ∣ g*m ↔ d / d.gcd g ∣ m := by
  let b := d.gcd g
  have hb : 0 < b := Nat.gcd_pos_of_pos_left g hd
  have h₁ : (d/b)*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d g)
  have h₂ : (g/b)*b = g := Nat.div_mul_cancel (Nat.gcd_dvd_right d g)
  have h₃ : ((g/b)*m)*b = g*m := by rw [Nat.mul_right_comm, h₂]
  calc
    d ∣ g*m ↔ (d/b)*b ∣ ((g/b)*m)*b := by rw [h₁,h₃]
    _ ↔ (d/b) ∣ (g/b)*m := Nat.mul_dvd_mul_iff_right hb
    _ ↔ _ := (Nat.coprime_div_gcd_div_gcd hb).dvd_mul_left

theorem multiple_interval_sum {q k : ℕ} (χ : DirichletCharacter ℂ q) (hk : 0 < k)
    (L R : ℕ) :
    (∑ m ∈ (Ioc L R).filter (fun m => k ∣ m), χ (m : ZMod q)) =
      χ (k : ZMod q) * ∑ j ∈ Ioc (L/k) (R/k), χ (j : ZMod q) := by
  classical
  have bounds (j : ℕ) : (L/k < j ∧ j ≤ R/k) ↔ (L < k*j ∧ k*j ≤ R) := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.le_div_iff_mul_le hk, Nat.mul_comm k j]
  have indices : (Ioc L R).filter (fun m => k ∣ m) =
      (Ioc (L/k) (R/k)).image (fun j => k*j) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨hLR, j, rfl⟩
      exact ⟨j,(bounds j).mpr hLR,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(bounds j).mp hj,dvd_mul_right k j⟩
  rw [indices, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h), mul_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_mul, map_mul]

theorem divisor_interval_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (g L R : ℕ)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℂ)
    {P : ℝ} (hP : ∀ x y : ℕ, ‖∑ j ∈ Ioc x y, χ (j : ZMod q)‖ ≤ P) :
    ‖∑ m ∈ Ioc L R, (∑ d ∈ D.filter (fun d => d ∣ g*m), w d) * χ (m : ZMod q)‖ ≤
      (∑ d ∈ D, ‖w d‖) * P := by
  classical
  have expand (m d : ℕ) : (if d ∣ g*m then w d else 0) * χ (m : ZMod q) =
      if d ∣ g*m then w d * χ (m : ZMod q) else 0 := by split <;> simp_all
  simp_rw [sum_filter, sum_mul, expand]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  let k := d / d.gcd g
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (hD d hd) (Nat.gcd_dvd_left d g))
    (Nat.gcd_pos_of_pos_left g (hD d hd))
  have test (m : ℕ) : d ∣ g*m ↔ k ∣ m := cancel_divisor g m (hD d hd)
  simp_rw [test]
  rw [← sum_filter, ← mul_sum, multiple_interval_sum χ hk, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ 1 * ‖∑ j ∈ Ioc (L/k) (R/k), χ (j : ZMod q)‖ :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hP (L/k) (R/k)

theorem truncated_moebius_interval_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (g U L R : ℕ) (hsize : ∀ m ∈ Ioc L R, 1 < g*m)
    {P : ℝ} (hP : ∀ x y : ℕ, ‖∑ j ∈ Ioc x y, χ (j : ZMod q)‖ ≤ P) :
    ‖∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ U * P := by
  classical
  let w (d : ℕ) : ℂ := (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)
  have trunc (m : ℕ) (hm : m ∈ Ioc L R) :
      ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) =
        -∑ d ∈ (Icc 1 U).filter (fun d => d ∣ g*m), w d := by
    have hp := hsize m hm
    have hn : g*m ≠ 0 := by omega
    have indices : (g*m).divisors.filter (fun d => d ≤ U) =
        (Icc 1 U).filter (fun d => d ∣ g*m) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd,_⟩,hU⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hU⟩,hd⟩
      · rintro ⟨⟨_,hU⟩,hd⟩
        exact ⟨⟨hd,hn⟩,hU⟩
    have h := Conjectures.Goldbach.Type2CornerMoebiusTruncation (g*m) U hp
    dsimp only at h
    rw [h, indices, Complex.ofReal_neg, Complex.ofReal_sum]
  have replace : (∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * χ (m : ZMod q)) =
      -(∑ m ∈ Ioc L R, (∑ d ∈ (Icc 1 U).filter (fun d => d ∣ g*m), w d) *
        χ (m : ZMod q)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m hm => by rw [trunc m hm, neg_mul]
  have hnorm (d : ℕ) : ‖w d‖ ≤ 1 := by
    dsimp only [w]
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have coef : (∑ d ∈ Icc 1 U, ‖w d‖) ≤ U := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 U, (1 : ℝ) := sum_le_sum fun d _ => hnorm d
      _ = _ := by simp
  have nonneg : 0 ≤ P := (norm_nonneg _).trans (hP 0 0)
  rw [replace,norm_neg]
  exact (divisor_interval_bound χ g L R (Icc 1 U) (fun d hd => (mem_Icc.mp hd).1)
    w hP).trans (mul_le_mul_of_nonneg_right coef nonneg)

noncomputable def muC (e : ℕ) : ℂ := ((ArithmeticFunction.moebius e : ℤ) : ℂ)

theorem unit_mask {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (∑ e ∈ q.divisors.filter (fun e => e ∣ m), muC e) =
      if m.Coprime q then (1 : ℂ) else 0 := by
  let b := m.gcd q
  have hb : 0 < b := Nat.gcd_pos_of_pos_right _ hq
  have indices : q.divisors.filter (fun e => e ∣ m) = b.divisors := by
    ext e
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨he,_⟩,hm⟩
      exact ⟨Nat.dvd_gcd hm he,hb.ne'⟩
    · rintro ⟨he,_⟩
      exact ⟨⟨he.trans (Nat.gcd_dvd_right m q),hq.ne'⟩,he.trans (Nat.gcd_dvd_left m q)⟩
  have conv : (∑ e ∈ b.divisors, ArithmeticFunction.moebius e) =
      (1 : ArithmeticFunction ℤ) b := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  rw [indices]
  simp_rw [muC, ← Int.cast_sum, conv]
  change (((1 : ArithmeticFunction ℤ) b : ℤ) : ℂ) = if b = 1 then (1 : ℂ) else 0
  by_cases h : b = 1 <;> simp [h,ArithmeticFunction.one_apply]

theorem lift_interval_bound {f q : ℕ} (hq : 0 < q) (hfq : f ∣ q)
    (χ : DirichletCharacter ℂ f) {P : ℝ}
    (hP : ∀ x y : ℕ, ‖∑ j ∈ Ioc x y, χ (j : ZMod f)‖ ≤ P) (L R : ℕ) :
    ‖∑ j ∈ Ioc L R, (DirichletCharacter.changeLevel hfq χ) (j : ZMod q)‖ ≤
      (q.divisors.card : ℝ) * P := by
  classical
  have same (j : ℕ) : (DirichletCharacter.changeLevel hfq χ) (j : ZMod q) =
      (∑ e ∈ q.divisors.filter (fun e => e ∣ 1*j), muC e) * χ (j : ZMod f) := by
    rw [one_mul, unit_mask hq]
    by_cases hj : j.Coprime q
    · rw [if_pos hj,one_mul]
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hfq (ZMod.unitOfCoprime j hj)
      simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hfq] using h
    · rw [if_neg hj,zero_mul]
      exact MulChar.map_nonunit _ (fun h => hj ((ZMod.isUnit_iff_coprime j q).mp h))
  simp_rw [same]
  have hp : 0 ≤ P := (norm_nonneg _).trans (hP 0 0)
  apply (divisor_interval_bound χ 1 L R q.divisors (fun e h => Nat.pos_of_mem_divisors h)
    muC hP).trans
  apply mul_le_mul_of_nonneg_right _ hp
  calc
    _ ≤ ∑ _ ∈ q.divisors, (1 : ℝ) := by
      refine sum_le_sum fun e _ => ?_
      rw [muC,Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
    _ = _ := by simp

end GoldbachB22ShortCharacter

namespace GoldbachB22ShortCharacter

theorem primitive_interval_pv {f : ℕ} (hf : 1 < f) (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (L R : ℕ) :
    ‖∑ j ∈ Finset.Ioc L R, χ (j : ZMod f)‖ ≤
      2 * (Real.sqrt f * (harmonic f : ℝ)) := by
  have initialBound (N : ℕ) :
      ‖∑ j ∈ Finset.range N, χ (j : ZMod f)‖ ≤ Real.sqrt f * (harmonic f : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => χ (j : ZMod f)) N]
    exact OAI.LargePrimeGaps.primitive_polya_vinogradov hf hχ N
  by_cases hLR : L ≤ R
  · have indices : Finset.Ioc L R = Finset.Ico (L+1) (R+1) := by
      ext j
      simp only [Finset.mem_Ioc,Finset.mem_Ico]
      omega
    rw [indices, Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hLR 1)]
    exact (norm_sub_le _ _).trans ((add_le_add (initialBound (R+1)) (initialBound (L+1))).trans_eq (by ring))
  · rw [Finset.Ioc_eq_empty_of_le (by omega : R ≤ L), Finset.sum_empty,norm_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (initialBound 0))

theorem truncated_induced_pv {f q : ℕ} (hf : 1 < f) (hq : 0 < q) (hfq : f ∣ q)
    (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) (g U L R : ℕ)
    (hsize : ∀ m ∈ Finset.Ioc L R, 1 < g*m) :
    ‖∑ m ∈ Finset.Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) *
        DirichletCharacter.changeLevel hfq χ (m : ZMod q)‖ ≤
      (U : ℝ) * ((q.divisors.card : ℝ) * (2 * (Real.sqrt f * (harmonic f : ℝ)))) := by
  exact truncated_moebius_interval_bound (DirichletCharacter.changeLevel hfq χ) g U L R hsize
    (lift_interval_bound hq hfq χ (primitive_interval_pv hf χ hχ))

end GoldbachB22ShortCharacter


open Finset
namespace GoldbachB22SignedAbel
noncomputable section

def variation (f : ℕ → ℂ) (n : ℕ) : ℝ := ‖f n‖ + ∑ j ∈ range n, ‖f (j+1) - f j‖

-- The array may already contain cancellation over a prescribed set of moduli and residues.
theorem rectangle_weighted (c : ℕ → ℕ → ℂ) (u v : ℕ → ℂ) (n m : ℕ) (B : ℝ)
    (h : ∀ i ≤ n+1, ∀ j ≤ m+1, ‖∑ a ∈ range i, ∑ b ∈ range j, c a b‖ ≤ B) :
    ‖∑ a ∈ range (n+1), u a * ∑ b ∈ range (m+1), v b * c a b‖ ≤
      B * variation v m * variation u n := by
  apply OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
  intro i hi
  have eqn : (∑ a ∈ range i, ∑ b ∈ range (m+1), v b * c a b) =
      ∑ b ∈ range (m+1), v b * ∑ a ∈ range i, c a b := by
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [eqn]
  apply OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
  intro j hj
  rw [sum_comm]
  exact h i hi j hj

def rootPhase (β : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*β : ℝ) : ℂ))

private theorem variation_phase (β : ℝ) (n : ℕ) :
    variation (fun k => (rootPhase β)^k) n ≤ 1 + (n:ℝ)*(2*Real.pi*|β|) := by
  let z := rootPhase β
  have hz : ‖z‖ = 1 := by
    dsimp [z,rootPhase]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz' : ‖z-1‖ ≤ 2*Real.pi*|β| := by
    have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*β)
    simpa only [z,rootPhase,Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using hb
  unfold variation
  change ‖z^n‖ + (∑ j ∈ range n, ‖z^(j+1) - z^j‖) ≤ _
  rw [norm_pow,hz,one_pow]
  apply add_le_add (le_refl 1)
  calc
    _ ≤ ∑ _j ∈ range n, 2*Real.pi*|β| := by
      apply sum_le_sum
      intro j _
      rw [pow_succ, ← mul_sub_one, norm_mul,norm_pow,hz,one_pow,one_mul]
      exact hz'
    _ = _ := by simp

theorem signed_phase (c : ℕ → ℕ → ℂ) (β : ℝ) (n m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (prefixes : ∀ i ≤ n+1, ∀ j ≤ m+1, ‖∑ a ∈ range i, ∑ b ∈ range j, c a b‖ ≤ B) :
    ‖∑ a ∈ range (n+1), (rootPhase β)^a * ∑ b ∈ range (m+1), (rootPhase β)^b * c a b‖ ≤
      B * (1+(m:ℝ)*(2*Real.pi*|β|)) * (1+(n:ℝ)*(2*Real.pi*|β|)) := by
  refine (rectangle_weighted c _ _ n m B prefixes).trans ?_
  have hv (k : ℕ) : 0 ≤ variation (fun i => (rootPhase β)^i) k := by
    unfold variation
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (variation_phase β m) hB)
    (variation_phase β n) (hv n) (mul_nonneg hB (by positivity))

-- This identity exhibits the signed aggregate inside the truncated rectangle.
theorem product_prefix {ι : Type*} (s : Finset ι) (g : ι → ℂ) (f h : ι → ℕ → ℂ)
    (i j : ℕ) :
    (∑ a ∈ range i, ∑ b ∈ range j, ∑ t ∈ s, g t * f t a * h t b) =
      ∑ t ∈ s, g t * ((∑ a ∈ range i, f t a) * (∑ b ∈ range j, h t b)) := by
  simp_rw [sum_comm (s:=range j) (t:=s)]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [←mul_sum]
  rw [←sum_mul, ←mul_sum, mul_assoc]

end
end GoldbachB22SignedAbel


open Finset

namespace GoldbachB22Conductor

theorem conductor_divisor_budget (Q n c : ℕ) :
    c * (∑ q ∈ (Ioc Q (2 * Q)).filter (fun q => c ∣ q),
      ∑ d ∈ n.divisors.filter (fun d => c * d ∣ q), d) ≤
      2 * Q * n.divisors.card := by
  classical
  let mods := (Ioc Q (2 * Q)).filter (fun q => c ∣ q)
  have count (d : ℕ) :
      (mods.filter (fun q => c * d ∣ q)).card ≤ 2 * Q / (c * d) := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro q hq
    rcases mem_filter.mp hq with ⟨hm, hd⟩
    have hQ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le Q) hQ.1, hQ.2⟩, hd⟩
  change c * (∑ q ∈ mods, ∑ d ∈ n.divisors.filter (fun d => c * d ∣ q), d) ≤ _
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ d ∈ n.divisors, 2 * Q := by
      apply sum_le_sum
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        c * ((mods.filter (fun q => c * d ∣ q)).card * d)
            = (mods.filter (fun q => c * d ∣ q)).card * (c * d) := by ac_rfl
        _ ≤ (2 * Q / (c * d)) * (c * d) :=
          Nat.mul_le_mul_right _ (count d)
        _ ≤ 2 * Q := Nat.div_mul_le_self _ _
    _ = _ := by simp [Nat.mul_comm]

theorem signed_gauss_budget (Q n c : ℕ) (hc : 0 < c) (G : ℕ → ℂ)
    (bound : ∀ q ∈ (Ioc Q (2 * Q)).filter (fun q => c ∣ q),
      ‖G q‖ ≤ Real.sqrt c * ∑ d ∈ n.divisors.filter (fun d => c * d ∣ q), (d : ℝ)) :
    (∑ q ∈ (Ioc Q (2 * Q)).filter (fun q => c ∣ q), ‖G q‖) ≤
      2 * Q * (n.divisors.card : ℝ) / Real.sqrt c := by
  let mods := (Ioc Q (2 * Q)).filter (fun q => c ∣ q)
  let w := fun q : ℕ => ∑ d ∈ n.divisors.filter (fun d => c * d ∣ q), (d : ℝ)
  have row : (∑ q ∈ mods, ‖G q‖) ≤ Real.sqrt c * ∑ q ∈ mods, w q := by
    rw [mul_sum]
    exact sum_le_sum bound
  have weight : (c : ℝ) * (∑ q ∈ mods, w q) ≤ 2 * (Q : ℝ) * n.divisors.card := by
    dsimp only [w, mods]
    have hh := (Nat.cast_le (α := ℝ)).mpr (conductor_divisor_budget Q n c)
    push_cast at hh
    exact hh
  have sc : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  refine row.trans ((le_div_iff₀ sc).mpr ?_)
  rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact weight

end GoldbachB22Conductor


open Finset
namespace GoldbachB22MixedAbel

def jump (f : ℕ → ℂ) (n j : ℕ) := if j = n then f j else f j - f (j+1)

def kernelJump (K : ℕ → ℕ → ℂ) (A P i j : ℕ) :=
  jump (fun a => jump (K a) P j) A i

private theorem expand (f g : ℕ → ℂ) (n : ℕ) :
    (∑ a ∈ range (n+1), f a * g a) =
    ∑ i ∈ range (n+1), jump f n i * ∑ a ∈ range (i+1), g a := by
  have h := Finset.sum_range_by_parts (M:=ℂ) f g (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  rw [h]
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [jump,eq_self,ite_true]
  have aux : (∑ i ∈ range n, (if i = n then f i else f i - f (i+1)) * ∑ a ∈ range (i+1), g a) =
      -(∑ i ∈ range n, (f (i+1) - f i) * ∑ a ∈ range (i+1), g a) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp hi))]
    ring
  rw [aux]
  abel

theorem mixed_abel (K c : ℕ → ℕ → ℂ) (A P : ℕ) :
    (∑ a ∈ range (A+1), ∑ p ∈ range (P+1), K a p * c a p) =
    ∑ i ∈ range (A+1), ∑ j ∈ range (P+1),
      kernelJump K A P i j * ∑ a ∈ range (i+1), ∑ p ∈ range (j+1), c a p := by
  simp_rw [expand (K _) (c _) P]
  rw [sum_comm, sum_comm (s:=range (A+1)) (t:=range (P+1)) (f:=fun i j => kernelJump K A P i j * _)]
  apply sum_congr rfl
  intro j _
  exact expand (fun a => jump (K a) P j) (fun a => ∑ p ∈ range (j+1), c a p) A

theorem mixed_abel_bound (K c : ℕ → ℕ → ℂ) (A P : ℕ) (B : ℝ)
    (hp : ∀ i ≤ A, ∀ j ≤ P, ‖∑ a ∈ range (i+1), ∑ p ∈ range (j+1), c a p‖ ≤ B) :
    ‖∑ a ∈ range (A+1), ∑ p ∈ range (P+1), K a p * c a p‖ ≤
      (∑ i ∈ range (A+1), ∑ j ∈ range (P+1), ‖kernelJump K A P i j‖)*B := by
  rw [mixed_abel, sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hp i (by simpa using hi) j (by simpa using hj)) (norm_nonneg _)

private theorem pow_gap (z : ℂ) (hz : ‖z‖=1) (k : ℕ) : ‖1-z^k‖ ≤ (k:ℝ)*‖1-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 1-z^k*z=(1-z^k)+z^k*(1-z) by ring]
    calc
      _ ≤ ‖1-z^k‖ + ‖z^k*(1-z)‖ := norm_add_le _ _
      _ ≤ (k:ℝ)*‖1-z‖ + ‖1-z‖ := by simpa [norm_mul,norm_pow,hz] using add_le_add_right ih ‖1-z‖
      _ = _ := by push_cast; ring

private theorem step (z : ℂ) (hz : ‖z‖=1) (a p : ℕ) :
    ‖z^(a*p) - z^(a*(p+1))‖ ≤ (a:ℝ)*‖1-z‖ := by
  rw [Nat.mul_succ,pow_add, ←mul_one_sub,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact pow_gap z hz a

private theorem mixed_step (z : ℂ) (hz : ‖z‖=1) (a p : ℕ) :
    ‖(z^(a*p)-z^(a*(p+1))) - (z^((a+1)*p)-z^((a+1)*(p+1)))‖ ≤
      (a:ℝ)*(p:ℝ)*‖1-z‖^2+‖1-z‖ := by
  have iden : (z^(a*p)-z^(a*(p+1))) - (z^((a+1)*p)-z^((a+1)*(p+1))) =
      z^(a*p) * ((1-z^a)*(1-z^p) + (z^a*z^p)*(z-1)) := by
    simp only [Nat.mul_succ,Nat.succ_mul,pow_add,pow_succ]
    ring
  rw [iden,norm_mul,norm_pow,hz,one_pow,one_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,hz,one_pow,one_mul,norm_sub_rev z 1]
  have h := mul_le_mul (pow_gap z hz a) (pow_gap z hz p) (norm_nonneg _) (by positivity)
  trans ((a:ℝ)*‖1-z‖)*((p:ℝ)*‖1-z‖)+‖1-z‖
  · exact add_le_add h le_rfl
  · exact le_of_eq (by ring)

theorem phase_variation (z : ℂ) (hz : ‖z‖=1) (A P : ℕ) :
    (∑ i ∈ range (A+1), ∑ j ∈ range (P+1), ‖kernelJump (fun a p => z^(a*p)) A P i j‖) ≤
      1 + 3*((A:ℝ)*P*‖1-z‖) + ((A:ℝ)*P*‖1-z‖)^2 := by
  let k := ‖1-z‖
  have k0 : 0 ≤ k := norm_nonneg _
  let M := (A:ℝ)*P*k^2 + k
  have row (i : ℕ) (hi : i < A) :
      (∑ j ∈ range (P+1), ‖kernelJump (fun a p => z^(a*p)) A P i j‖) ≤ P*M + P*k := by
    rw [sum_range_succ]
    apply add_le_add
    · calc
        _ ≤ ∑ _j ∈ range P, M := by
          apply sum_le_sum
          intro j hj
          have hj' := mem_range.mp hj
          simp only [kernelJump,jump,ite_eq_right (Nat.ne_of_lt hi),ite_eq_right (Nat.ne_of_lt hj')]
          refine (mixed_step z hz i j).trans ?_
          dsimp only [M,k]
          gcongr
        _ = _ := by simp
    · simp only [kernelJump,jump,ite_eq_right (Nat.ne_of_lt hi),eq_self,ite_true]
      simpa only [Nat.mul_comm i P,Nat.mul_comm (i+1) P] using step z hz P i
  have edge : (∑ j ∈ range (P+1), ‖kernelJump (fun a p => z^(a*p)) A P A j‖) ≤ P*(A*k)+1 := by
    rw [sum_range_succ]
    apply add_le_add
    · calc
        _ ≤ ∑ _j ∈ range P, (A:ℝ)*k := by
          apply sum_le_sum
          intro j hj
          simp only [kernelJump,jump,ite_eq_right (Nat.ne_of_lt (mem_range.mp hj)),eq_self,ite_true]
          exact step z hz A j
        _ = _ := by simp
    · simp [kernelJump,jump,norm_pow,hz]
  rw [sum_range_succ]
  calc
    _ ≤ (∑ _i ∈ range A, (P*M + P*k)) + (P*(A*k)+1) := by
      exact add_le_add (sum_le_sum (fun i hi => row i (mem_range.mp hi))) edge
    _ = _ := by simp [M,k]; ring

-- The factors x and y can be the two mixed-Abel jumps on independent rectangles.
theorem signed_recombine {ι α β : Type*} (samples : Finset ι) (left : Finset α)
    (right : Finset β) (g : ι → ℂ) (x : α → ℂ) (y : β → ℂ)
    (F : ι → α → ℂ) (G : ι → β → ℂ) :
    (∑ t ∈ samples, g t * (∑ i ∈ left, x i * F t i) * (∑ j ∈ right, y j * G t j)) =
    ∑ i ∈ left, ∑ j ∈ right, (x i * y j) * ∑ t ∈ samples, g t * F t i * G t j := by
  calc
    _ = ∑ t ∈ samples, ∑ i ∈ left, ∑ j ∈ right, (x i*y j)*(g t*F t i*G t j) := by
      apply sum_congr rfl
      intro t _
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [mul_sum]

theorem signed_recombine_bound {ι α β : Type*} (samples : Finset ι) (left : Finset α)
    (right : Finset β) (g : ι → ℂ) (x : α → ℂ) (y : β → ℂ)
    (F : ι → α → ℂ) (G : ι → β → ℂ) (B : ℝ)
    (h : ∀ i ∈ left, ∀ j ∈ right, ‖∑ t ∈ samples, g t * F t i * G t j‖ ≤ B) :
    ‖∑ t ∈ samples, g t * (∑ i ∈ left, x i * F t i) * (∑ j ∈ right, y j * G t j)‖ ≤
    (∑ i ∈ left, ‖x i‖)*(∑ j ∈ right, ‖y j‖)*B := by
  rw [signed_recombine, sum_mul, sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [mul_sum,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end GoldbachB22MixedAbel

open Finset
namespace GoldbachB22Projection
noncomputable section
variable {ι : Type*}

def avg (s : Finset ι) (v : ι → ℂ) := (∑ r ∈ s, v r) / (s.card : ℂ)

def component (nonPrincipal : Bool) (s : Finset ι) (v : ι → ℂ) (r : ι) : ℂ :=
  if nonPrincipal then v r - avg s v else avg s v

theorem centered_energy (s : Finset ι) (v : ι → ℂ) :
    (∑ r ∈ s, ‖v r - avg s v‖^2) + (s.card : ℝ) * ‖avg s v‖^2 =
    ∑ r ∈ s, ‖v r‖^2 := by
  classical
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  have hcard : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  let m := avg s v
  have hm : (∑ r ∈ s, v r) = (s.card : ℂ) * m := by
    dsimp [m, avg]
    field_simp
  have hre := congrArg Complex.re hm
  have him := congrArg Complex.im hm
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hre
  simp only [Complex.im_sum, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero] at him
  change (∑ r ∈ s, ‖v r - m‖^2) + (s.card : ℝ) * ‖m‖^2 = _
  have iden (z : ℂ) : ‖z-m‖^2 = ‖z‖^2 + ‖m‖^2 - (2*m.re*z.re+2*m.im*z.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  simp_rw [iden, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hre, him]
  simp only [sum_const, nsmul_eq_mul]
  rw [Complex.sq_norm m, Complex.normSq_apply]
  ring

theorem energy_le (h : Bool) (s : Finset ι) (v : ι → ℂ) :
    ∑ r ∈ s, ‖component h s v r‖^2 ≤ ∑ r ∈ s, ‖v r‖^2 := by
  have variance := centered_energy s v
  have hz := sum_nonneg (s:=s) (fun r _ => sq_nonneg ‖v r - avg s v‖)
  cases h <;> simp only [component, ite_true, ite_false, Bool.false_eq_true, sum_const,
    nsmul_eq_mul] <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (sq_nonneg ‖avg s v‖)]

theorem component_sub (h : Bool) (s : Finset ι) (v w : ι → ℂ) (r : ι) :
    component h s (fun i => v i - w i) r = component h s v r - component h s w r := by
  cases h <;> simp [component, avg, sum_sub_distrib, sub_div]
  ring

end
end GoldbachB22Projection

namespace GoldbachB22Projection
open Finset
noncomputable section
variable {ι : Type*}

theorem bilinear_transfer (s : Finset ι) (h k : Bool) (v w z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖(∑ i ∈ s, component h s v i * component k s v i * z i) -
      ∑ i ∈ s, component h s w i * component k s w i * z i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖v i-w i‖^2) *
        (Real.sqrt (∑ i ∈ s, ‖v i‖^2) + Real.sqrt (∑ i ∈ s, ‖w i‖^2)) := by
  let d := fun i => v i-w i
  let size (f : ι → ℂ) := Real.sqrt (∑ i ∈ s, ‖f i‖^2)
  have pair (a b : ι → ℂ) (h k : Bool) :
      ‖∑ i ∈ s, component h s a i * component k s b i * z i‖ ≤ size a * size b := by
    apply (norm_sum_le ..).trans
    calc
      _ = ∑ i ∈ s, ‖component h s a i‖ * ‖component k s b i‖ := by
        exact sum_congr rfl fun i hi => by simp only [norm_mul, hz i hi, mul_one]
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
        (mul_le_mul (Real.sqrt_le_sqrt (energy_le h s a))
          (Real.sqrt_le_sqrt (energy_le k s b)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have diff :
      (∑ i ∈ s, component h s v i * component k s v i * z i) -
        (∑ i ∈ s, component h s w i * component k s w i * z i) =
      (∑ i ∈ s, component h s d i * component k s v i * z i) +
        ∑ i ∈ s, component h s w i * component k s d i * z i := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [d]
    rw [component_sub, component_sub]
    ring
  rw [diff]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ size d * size v + size w * size d := add_le_add (pair d v h k) (pair w d h k)
    _ = size d * (size v + size w) := by ring

end
end GoldbachB22Projection

namespace GoldbachB22CoprimeArcs
open MeasureTheory Finset GoldbachTransitionSquare GoldbachBandExponent GoldbachB22Projection
noncomputable section

def numerators (q : ℕ) : Finset ℕ := (range q).filter (fun r => r.Coprime q)

def selectedDenominators (n : ℕ) : Finset ℕ :=
  (Ioc (cutoffB n) (ceilingDenom n)).filter (fun q => q.Coprime n ∧ ¬q.Prime)

def arcComponent (i j : Bool) (n q : ℕ) : ℂ :=
  let radius := (height n : ℝ)/((q : ℝ)*n)
  ∫ β in -radius..radius, ∑ r ∈ numerators q,
    let point := fun a : ℕ => (a : ℝ)/(q : ℝ) + β
    let values := fun a : ℕ => fourierSum n (weight n) (point a)
    component i (numerators q) values r * component j (numerators q) values r *
      phase (-(n : ℝ)*point r)

theorem unique_arc {D : ℕ} {R : ℝ} (hR : 0 ≤ R) (sep : 2*(D:ℝ)*R < 1)
    {q s r u : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hqD : q ≤ D) (hsD : s ≤ D)
    (hr : r ≤ q) (hu : u ≤ s) (hrq : r.Coprime q) (hus : u.Coprime s)
    {t : ℝ} (ht : |t - r/(q:ℝ)| ≤ R/q) (ht' : |t-u/(s:ℝ)| ≤ R/s) :
    (q,r) = (s,u) := by
  have off {a b : ℕ} (hb : 1 ≤ b) (h : |t-a/(b:ℝ)| ≤ R/b) :
      TypeTwoDiagonal.offset (b,a) t ≤ R := by
    have bp : 0 < (b:ℝ) := by exact_mod_cast hb
    have he : (b:ℝ)*t - a = (t-a/b)*b := by field_simp
    dsimp [TypeTwoDiagonal.offset]
    rw [he, abs_mul, abs_of_pos bp]
    exact (le_div_iff₀ bp).mp h
  exact TypeTwoDiagonal.separated_center hR sep
    (TypeTwoDiagonal.center_mem hq hqD hr hrq) (TypeTwoDiagonal.center_mem hs hsD hu hus)
    (off hq ht) (off hs ht')

end
end GoldbachB22CoprimeArcs

/-!
### 与目标互素的复合分母上的非主特征项

设 e(t)=exp(2πit)，b=⌊n^(1/3)⌋，D=⌊n^(5/12)⌋，H 为冻结命题中的高度。
对每个 b<q≤D，在单位群 U(q) 上令 P₀ 为对分子 r 取平均，P₁=I−P₀。
在宽度 |β|≤H/(qn) 内将两份原指数和 S(r/q+β) 分别替换为 PᵢS、PⱼS，
保留 e(−nr/q−nβ)，对 r 求和并对 β 积分，记为 Iᵢⱼ(q)。以下推导得到，
对任意由 (q,n)=1 的分母构成的子集 M，以及 i,j∈{0,1}，都有

  Σ_{q∈M} |Iᵢⱼ(q)| ≪ε n^(23/24+ε)。

常数与偶数目标和 M 无关。取 M 为所有与 n 互素的复合分母即为本次子问题。
r/q 的间距至少为 1/(qq′)。因 2HD<n，各分母的区间彼此分离，并与旧弧分离。q>1 时 1≤r≤q−1，且 H<n，故新区间都在 (0,1) 内。
下列论证保留平方中的两个正向指数和，因而保留了分子求和中的振荡。

取长变量为质数 p>√n 的部分。其短系数 α(a)=Σ_{d|a,d>U} μ(d)
满足 |α(a)|≤τ(a)，短因子满足 ⌊n^(1/4)⌋<a≤b，乘积满足 ap≤n。
从 b 开始把整数上端点向下二分，得到 O(log n) 个区间 (A/2,A]，并与原区间相交，令 P=⌊2n/A⌋，
故 AP≤2n、P≪n^(3/4)。对于固定 β 和 a，令 x=min(P,⌊n/a⌋)。
长变量上的精确分离公式为

  1_{1≤p≤x} e(βap) = ∫₀¹ Kₐ(t)e(pt)dt，
  Kₐ(t) = Σ_{1≤j≤x} e(βaj)e(−jt)，     1≤p≤P。

由分部求和和几何级数，|Kₐ(t)|≤(1+2π|β|AP) L_P(t)，其中同一非负
函数 L_P 对所有 a 有效，且 ∫₀¹ L_P ≪ log(2P)。例如可取 B13 中的
prefixMajorant。令 d(t)=(1+2π|β|AP)L_P(t)，把 Kₐ(t)/d(t) 并入 α(a)。
因 n|β|≤H/b≪log² n，每侧 t 积分的总因子 ≪log³ n。这样各 q
共用同一长序列 B_p=(log p)e(pt)（仅保留 √n<p≤P 的质数），且 Σ|B_p|²≪P log²n。对充分大的 n 有 2D<√n，故整块 (Q,2Q] 都可使用这一个质数序列。

固定 Q<q≤2Q 以及 β,t。保留满足半宽条件的 q 即可，下面的非负界允许任意子集。
对每个 q 以 g=(a,q) 分层，写 s=q/g，u=a/g，则 (u,s)=1 且 u≤A/g<s。
相位 e(rap/q)=e(rup/s)。对 U(s) 作乘法傅里叶展开。若 χ 的原始特征为 ψ、
导子为 f，则相应系数为 τ_s(χ̄)/φ(s)，且 |τ_s(χ̄)|≤√f。因为 p>√n>q，
长和 B(ψ)=Σ B_p ψ(p) 与提升层 s 无关。短和 A_g(χ)=Σ_u α(gu)K_{gu}(t)χ(u)/d(t)
只取本层的 u。χ 从 U(s) 拉回 U(q)；单位群满射保证主、非主投影与原分层相容。
因此两份指数和可分别保留所需的投影。它们乘积的分子迹为

  Σ_{r∈U(q)} e(−nr/q)θ(r)，

其中 θ 是两份提升的乘积，即使两份非主特征互逆，这个表达式仍有效。
因 (n,q)=1，迹的模至多 √cond(θ)≤√q。于是两块之积的分子和的模 ≤√q X₁(q)X₂(q)，其中

  X(q)=Σ_{g|q,g≤A} (1/φ(s)) Σ_{χ mod s} √cond(χ) |A_g(χ)| |B(ψ)|。

以 n^o(1) 吸收因子函数和固定次对数。对短和用特征正交性；因 u≤A/g<s，
每个剩余类至多出现一次，故 Σχ |A_g(χ)|² ≤ φ(s)(A/g)n^o(1)。
两次柯西不等式及 s/φ(s)≤τ(s) 给出，令 E(f)=Σ_{ψ 原始 mod f}|B(ψ)|²，

  X(q)² ≤ n^o(1)(A/Q) Σ_{g|q} Σ_{f|q/g} f E(f)。

计数 gf|q，并对 g 求调和和，得到
Σ_{Q<q≤2Q} Σ_{g|q} Σ_{f|q/g} f E(f) ≤ 2Q(1+log(2Q)) Σ_{f≤2Q} E(f)。
乘法大筛随后给出 Σ_f E(f) ≪ (P+Q²)P log²n，包括导子 1。
于是 Σ_q X(q)² ≪ n^o(1) A(P+Q²)P。对两个不同短块、两个不同 t，
在 q 上用柯西不等式，再对长度最多 2H/(nQ) 的 β 区间积分。
因 AᵢPᵢ≤2n，每个块对的界为

  ≪ n^o(1) H (n^(3/4)/√Q + Q^(3/2))。

所有 t 积分和 dyadic 块只产生 n^o(1) 因子。Q 从 b 开始，至多 D。首块有 n^(1/3)≤2b，因此取整在第一项仅付出常数。
两项分别 ≪ n^(11/12+o(1)) 与 n^(23/24+o(1))。

最后恢复原来的 von Mangoldt 权。删去的短质数只产生 m≤b√n。其余删去的
高次质数幂至多给出 b·O(√n log n) 个不同 m，因为对 j≥2 只需枚举 p^j≤n。
所有系数的绝对值 ≤τ(m)² log n，m=0 的系数为零。由帕塞瓦尔等式，
原和及保留部分的 L² 范数 ≪n^(1/2+o(1))，差的 L² 范数 ≪n^(5/12+o(1))。
每个 (q,β) 上的 P₀,P₁ 都是 ℓ²(U(q)) 压缩映射。各小弧互不重叠，
故用柯西不等式恢复任意一侧的成本总计 ≪n^(11/12+o(1))。这一步同样覆盖混合项。

下文形式化傅里叶分离、短和正交性、分子迹、大筛及端点估计，再按分母与 n 的公因子合并各层。
-/

open MeasureTheory Finset
namespace GoldbachB22RowCompletion
open B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve B13NondividingResidueReductionProof.DyadicMixedB4Fourier B13NondividingResidueReductionProof.DyadicMixedB4Geometric
noncomputable section

def rowKernel (w : ℕ → ℂ) (x : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range x, w j * star (mode ((j : ℤ) + 1) t)

theorem common_twist (w a : ℕ → ℂ) {x P : ℕ} (hx : x ≤ P) :
    (∑ j ∈ range x, w j * a j) =
    ∫ t in (0 : ℝ)..1, rowKernel w x t * finiteTwistedSum P a t := by
  let entry (j k : ℕ) (t : ℝ) := (w j * a k) * mode ((k : ℤ) - j) t
  have cont (j k : ℕ) : Continuous (entry j k) := continuous_const.mul (continuous_mode _)
  symm
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ range x, ∑ k ∈ range P, entry j k t := by
      apply intervalIntegral.integral_congr
      intro t _
      change rowKernel w x t * finiteTwistedSum P a t =
        ∑ j ∈ range x, ∑ k ∈ range P, entry j k t
      unfold rowKernel finiteTwistedSum
      rw [sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      dsimp [entry]
      rw [← show (k : ℤ) + 1 - ((j : ℤ) + 1) = k-j by ring,
        ← mode_mul_conj]
      change (w j * star (mode ((j:ℤ)+1) t)) * (a k * mode ((k:ℤ)+1) t) =
        (w j * a k) * (mode ((k:ℤ)+1) t * star (mode ((j:ℤ)+1) t))
      ac_rfl
    _ = ∑ j ∈ range x, ∑ k ∈ range P, ∫ t in (0 : ℝ)..1, entry j k t := by
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        (continuous_finsetSum _ fun k _ => cont j k).intervalIntegrable 0 1)]
      exact sum_congr rfl fun j _ => intervalIntegral.integral_finsetSum
        (fun k _ => (cont j k).intervalIntegrable 0 1)
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [sum_eq_single_of_mem j (mem_range.mpr ((mem_range.mp hj).trans_le hx))]
      · simp [entry, intervalIntegral.integral_const_mul, mode_integral]
      · intro k _ hne
        have diff : (k : ℤ) - j ≠ 0 := by omega
        simp [entry, intervalIntegral.integral_const_mul, mode_integral, diff]

theorem rowKernel_le (z : ℂ) (hz : ‖z‖ = 1) {x P : ℕ} (hx : x ≤ P)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖rowKernel (fun j => z^(j+1)) x t‖ ≤ prefixMajorant P t * (1 + (P:ℝ) * ‖z-1‖) := by
  cases x with
  | zero =>
    simp only [rowKernel, range_zero, sum_empty, norm_zero]
    exact mul_nonneg (prefixMajorant_positive _ _).le (by positivity)
  | succ v =>
    have h := OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
      (fun j => star (mode ((j:ℤ)+1) t)) (fun j => z^(j+1)) v (prefixMajorant P t) (by
        intro k hk
        rw [← star_sum, ← wave_one_eq_mode_sum, norm_star]
        exact wave_one_le_prefixMajorant (hk.trans hx) ht)
    have gap (j : ℕ) : ‖z^(j+1+1) - z^(j+1)‖ = ‖z-1‖ := by
      rw [pow_succ _ (j+1), ← mul_sub_one, norm_mul, norm_pow, hz, one_pow, one_mul]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (prefixMajorant_positive _ _).le)
    simp only [norm_pow, hz, one_pow, gap, sum_const, card_range, nsmul_eq_mul]
    gcongr
    exact Nat.le_trans (Nat.le_succ _) hx

theorem signed_block {ι : Type*} (qs : Finset ι) (v : ι → ℂ) (x y : ι → ℝ)
    {C E F : ℝ} (hC : 0 ≤ C) (row : ∀ q ∈ qs, ‖v q‖ ≤ C * (x q*y q))
    (hE : ∑ q ∈ qs, (x q)^2 ≤ E) (hF : ∑ q ∈ qs, (y q)^2 ≤ F) :
    ‖∑ q ∈ qs, v q‖ ≤ C * (Real.sqrt E * Real.sqrt F) := by
  refine (norm_sum_le ..).trans ((sum_le_sum row).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (Real.sum_mul_le_sqrt_mul_sqrt qs x y).trans
  exact mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem rounded_endpoint {X Q : ℝ} (hX : 1 ≤ X) (hq : 0 < Q)
    (lo : X^(1/3:ℝ) ≤ 4*Q) (hi : Q ≤ X^(5/12:ℝ)) :
    X^(1/3:ℝ) * (X^(3/4:ℝ)/Real.sqrt Q + Q^(3/2:ℝ)) ≤ 3 * X^(23/24:ℝ) := by
  have hpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have root : X^(1/6:ℝ) ≤ 2*Real.sqrt Q := by
    calc
      _ = Real.sqrt (X^(1/3:ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
        norm_num
      _ ≤ Real.sqrt (4*Q) := Real.sqrt_le_sqrt lo
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have first : X^(1/3:ℝ) * (X^(3/4:ℝ)/Real.sqrt Q) ≤ 2*X^(11/12:ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hq)]
    calc
      _ = X^(11/12:ℝ)*X^(1/6:ℝ) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
      _ ≤ X^(11/12:ℝ)*(2*Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left root (Real.rpow_nonneg hpos.le _)
      _ = _ := by ring
  have second : X^(1/3:ℝ) * Q^(3/2:ℝ) ≤ X^(23/24:ℝ) := by
    calc
      _ ≤ X^(1/3:ℝ) * (X^(5/12:ℝ))^(3/2:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; norm_num
  have cmp : X^(11/12:ℝ) ≤ X^(23/24:ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  rw [mul_add]
  linarith

end
end GoldbachB22RowCompletion

namespace B13NondividingResidueReductionProof.B22CoprimeShort
noncomputable section
open Finset
open B13NondividingResidueReductionProof

def shortSum {s : ℕ} (T : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ s) : ℂ :=
  ∑ m ∈ T, a m * χ (m : ZMod s)

theorem residues_injective {s : ℕ} {T : Finset ℕ} (hT : T ⊆ Ioc 0 s) :
    Set.InjOn (fun m : ℕ => (m : ZMod s)) T := by
  intro m hm n hn h
  obtain ⟨hm0,hms⟩ := mem_Ioc.mp (hT hm)
  obtain ⟨hn0,hns⟩ := mem_Ioc.mp (hT hn)
  change (m:ZMod s) = (n:ZMod s) at h
  have e : ((m-1:ℕ) : ZMod s) = ((n-1:ℕ) : ZMod s) := by
    rw [Nat.cast_sub hm0, Nat.cast_sub hn0, h]
  have ve := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at ve
  omega

/-- The original short indices with the prescribed gcd, written in reduced coordinates. -/
def reducedSupport (S : Finset ℕ) (q g : ℕ) : Finset ℕ :=
  (S.filter fun a => a.gcd q = g).image (fun a => a/g)

theorem reducedSupport_range {q g A : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioc 0 A)
    (hg : 0 < g) :
    reducedSupport S q g ⊆ Ioc 0 (A/g) := by
  intro m hm
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
  obtain ⟨haS, haG⟩ := mem_filter.mp ha
  have dv : g ∣ a := haG ▸ Nat.gcd_dvd_left a q
  obtain ⟨ap,amax⟩ := mem_Ioc.mp (hS haS)
  have ga := Nat.le_of_dvd ap dv
  exact mem_Ioc.mpr ⟨(Nat.div_pos ga hg), Nat.div_le_div_right amax⟩

theorem reducedSupport_coprime {q g : ℕ} (S : Finset ℕ) (hg : 0 < g)
    {m : ℕ} (hm : m ∈ reducedSupport S q g) : m.Coprime (q/g) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
  have haG := (mem_filter.mp ha).2
  rw [←haG]
  exact Nat.coprime_div_gcd_div_gcd (haG.symm ▸ hg)

theorem shortSum_reindex {q g s : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ s) :
    shortSum (reducedSupport S q g) (fun m => w (m*g)) χ =
      ∑ a ∈ S.filter (fun a => a.gcd q=g), w a * χ ((a/g:ℕ):ZMod s) := by
  let F := S.filter (fun a => a.gcd q=g)
  have back {a : ℕ} (ha : a ∈ F) : a/g*g=a := by
    have h := (mem_filter.mp ha).2
    exact Nat.div_mul_cancel (h ▸ Nat.gcd_dvd_left a q)
  have hi : Set.InjOn (fun a : ℕ => a/g) F := by
    intro a ha b hb e
    exact (back ha).symm.trans ((congrArg (fun t : ℕ => t*g) e).trans (back hb))
  unfold shortSum reducedSupport
  rw [sum_image hi]
  exact sum_congr rfl fun a ha => by simp only [back ha]

theorem short_parseval {s : ℕ} [NeZero s] (T : Finset ℕ) (a : ℕ → ℂ)
    (hinj : Set.InjOn (fun m : ℕ => (m : ZMod s)) T)
    (hunit : ∀ m ∈ T, IsUnit (m : ZMod s)) :
    (∑ χ : DirichletCharacter ℂ s, ‖shortSum T a χ‖^2) =
      (s.totient:ℝ) * ∑ m ∈ T, ‖a m‖^2 := by
  classical
  have ortho {m n : ℕ} (hm : m ∈ T) (hn : n ∈ T) :
      (∑ χ : DirichletCharacter ℂ s, star (χ (m:ZMod s))*χ (n:ZMod s)) =
        if m=n then (s.totient:ℂ) else 0 := by
    have h := B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve.characterOrthogonalityOnUnits
      ((hunit m hm).unit) ((hunit n hn).unit)
    simp only [IsUnit.unit_spec] at h
    have eq : (hunit m hm).unit = (hunit n hn).unit ↔ m=n := by
      constructor
      · intro hh
        apply hinj hm hn
        simpa only [IsUnit.unit_spec] using congrArg (fun u : (ZMod s)ˣ => (u:ZMod s)) hh
      · rintro rfl; rfl
    simpa only [eq] using h
  have identity : (∑ χ : DirichletCharacter ℂ s, star (shortSum T a χ) * shortSum T a χ) =
      (s.totient:ℂ) * ∑ m ∈ T, star (a m)*a m := by
    unfold shortSum
    simp_rw [star_sum, star_mul, Finset.sum_mul_sum]
    rw [sum_comm]
    conv_lhs =>
      enter [2, m]
      rw [sum_comm]
    have arr (χ : DirichletCharacter ℂ s) (m n : ℕ) :
        star (χ (m:ZMod s)) * star (a m) * (a n * χ (n:ZMod s)) =
        (star (a m)*a n) * (star (χ (m:ZMod s)) * χ (n:ZMod s)) := by ring
    simp_rw [arr, ← mul_sum]
    calc
      _ = ∑ m ∈ T, ∑ n ∈ T, (star (a m)*a n)*(if m=n then (s.totient:ℂ) else 0) := by
        refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
        rw [ortho hm hn]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        simp [mul_ite, hm]
        ring
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using identity

theorem short_energy {s : ℕ} [NeZero s] (T : Finset ℕ) (a : ℕ → ℂ)
    (hT : T ⊆ Ioc 0 s) (C : Finset (DirichletCharacter ℂ s)) :
    (∑ χ ∈ C, ‖shortSum T a χ‖^2) ≤
      (s.totient:ℝ)*(∑ m ∈ T, ‖a m‖^2) := by
  classical
  let U : Finset ℕ := T.filter fun (m : ℕ) => IsUnit (m : ZMod s)
  have same (χ : DirichletCharacter ℂ s) : shortSum U a χ = shortSum T a χ := by
    apply sum_subset (filter_subset ..)
    intro m hm hnot
    have hz : ¬ IsUnit (m : ZMod s) := fun h => hnot (mem_filter.mpr ⟨hm,h⟩)
    simp [MulChar.map_nonunit χ hz]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ s, ‖shortSum T a χ‖^2 :=
      sum_le_univ_sum_of_nonneg fun χ => sq_nonneg _
    _ = ∑ χ : DirichletCharacter ℂ s, ‖shortSum U a χ‖^2 := by simp_rw [same]
    _ = _ := short_parseval U a (residues_injective ((filter_subset ..).trans hT))
      (fun m hm => (mem_filter.mp hm).2)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)) (by positivity)
end
end B13NondividingResidueReductionProof.B22CoprimeShort

namespace B13NondividingResidueReductionProof.B22CoprimeShort
noncomputable section
open Finset
open B13NondividingResidueReductionProof

def row {s : ℕ} (T : Finset ℕ) (a : ℕ → ℂ) (C : Finset (DirichletCharacter ℂ s))
    (B : DirichletCharacter ℂ s → ℂ) :=
  (∑ χ ∈ C, ‖shortSum T a χ‖ * (Real.sqrt χ.conductor * ‖B χ‖)) / s.totient

def longMass {s : ℕ} (C : Finset (DirichletCharacter ℂ s)) (B : DirichletCharacter ℂ s → ℂ) :=
  ∑ χ ∈ C, (χ.conductor:ℝ) * ‖B χ‖^2

theorem row_square {s : ℕ} [NeZero s] (T : Finset ℕ) (a : ℕ → ℂ)
    (C : Finset (DirichletCharacter ℂ s)) (B : DirichletCharacter ℂ s → ℂ)
    (hT : T ⊆ Ioc 0 s) :
    (row T a C B)^2 ≤ ((∑ m ∈ T, ‖a m‖^2) / s.totient) * longMass C B := by
  have hφ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  have mass : 0 ≤ longMass C B := sum_nonneg fun _ _ => by positivity
  have sq (χ : DirichletCharacter ℂ s) :
      (Real.sqrt χ.conductor * ‖B χ‖)^2 = χ.conductor * ‖B χ‖^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have cauchy := sum_mul_sq_le_sq_mul_sq C (fun χ => ‖shortSum T a χ‖)
      (fun χ => Real.sqrt χ.conductor * ‖B χ‖)
  simp_rw [sq] at cauchy
  unfold row
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hφ)).mpr
  exact (cauchy.trans (mul_le_mul_of_nonneg_right (short_energy T a hT C) mass)).trans_eq (by
    unfold longMass
    field_simp)

theorem layer_square {s q g A : ℕ} [NeZero s] (hq : 0 < q) (hgs : g*s=q)
    (T : Finset ℕ) (a : ℕ → ℂ) (C : Finset (DirichletCharacter ℂ s))
    (B : DirichletCharacter ℂ s → ℂ) {U : ℝ} (hb : A ≤ q)
    (support : T ⊆ Ioc 0 (A/g)) (size : ∀ m ∈ T, ‖a m‖ ≤ U) :
    (row T a C B)^2 ≤ ((A:ℝ)/(q:ℝ) * q.divisors.card * U^2) * longMass C B := by
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hgs ▸ hq)
  have hs := NeZero.pos s
  have hφ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  have qs : (g:ℝ)*(s:ℝ)=q := by exact_mod_cast hgs
  have div : A/g ≤ s := Nat.div_le_of_le_mul (hb.trans_eq hgs.symm)
  have card : T.card ≤ A/g := (card_le_card support).trans_eq (by simp)
  have cap : (∑ m ∈ T, ‖a m‖^2) ≤ ((A:ℝ)/g)*U^2 := calc
    _ ≤ ∑ _m ∈ T, U^2 := sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (size m hm) _
    _ = (T.card:ℝ)*U^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr card).trans (Nat.cast_div_le (m := A) (n := g))) (sq_nonneg _)
  have sdq : s ∣ q := ⟨g,by simpa [Nat.mul_comm] using hgs.symm⟩
  have counts : (s.divisors.card:ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hq.ne' sdq)
  refine (row_square T a C B (support.trans (Ioc_subset_Ioc_right div))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
  rw [div_eq_mul_one_div]
  calc
    _ ≤ (((A:ℝ)/g)*U^2)*(s.divisors.card/s:ℝ) := mul_le_mul cap
      (B13NondividingResidueReductionProof.DyadicMixedB4WeightBudgets.inverse_totient_le_divisor_count s hs) (by positivity) (by positivity)
    _ ≤ (((A:ℝ)/g)*U^2)*(q.divisors.card/s:ℝ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right counts sp.le) (by positivity)
    _ = _ := by rw [←qs]; field_simp


/-- The conductor-weighted bound on an actual gcd slice of the original integer support. -/
theorem gcd_layer_square {s q g A : ℕ} [NeZero s] (hq : 0 < q) (hgs : g*s=q)
    (S : Finset ℕ) (w : ℕ → ℂ) (C : Finset (DirichletCharacter ℂ s))
    (B : DirichletCharacter ℂ s → ℂ) {U : ℝ} (hb : A ≤ q)
    (support : S ⊆ Ioc 0 A) (size : ∀ m ∈ S, ‖w m‖ ≤ U) :
    (row (reducedSupport S q g) (fun m => w (m*g)) C B)^2 ≤
      ((A:ℝ)/(q:ℝ) * q.divisors.card * U^2) * longMass C B := by
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hgs ▸ hq)
  apply layer_square hq hgs _ _ _ _ hb (reducedSupport_range S support hg)
  intro m hm
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
  obtain ⟨haS, haG⟩ := mem_filter.mp ha
  have dv : g ∣ a := haG ▸ Nat.gcd_dvd_left a q
  simpa only [Nat.div_mul_cancel dv] using size a haS

theorem sum_layers_square {q A : ℕ} (G : Finset ℕ) (hG : G ⊆ q.divisors)
    (x E : ℕ → ℝ) (U : ℝ)
    (hrows : ∀ g ∈ G, (x g)^2 ≤ ((A:ℝ)/(q:ℝ) * q.divisors.card * U^2)*E g) :
    (∑ g ∈ G, x g)^2 ≤ (A:ℝ)/(q:ℝ)*(q.divisors.card:ℝ)^2*U^2 * ∑ g ∈ G, E g := by
  calc
    _ ≤ (G.card:ℝ)*∑ g ∈ G, (x g)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (q.divisors.card:ℝ)*∑ g ∈ G, ((A:ℝ)/(q:ℝ)*q.divisors.card*U^2)*E g :=
      mul_le_mul (by exact_mod_cast card_le_card hG) (sum_le_sum hrows)
        (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [←mul_sum]; ring
end
end B13NondividingResidueReductionProof.B22CoprimeShort

namespace GoldbachB22CoprimeCharacter
noncomputable section
open Finset B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.DyadicMixedB4RamanujanCharacters B13NondividingResidueReductionProof.DyadicMixedB4CharacterFactorBound
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve

noncomputable local instance unitFintype (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

def inducedPair {q r s : ℕ} (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) : DirichletCharacter ℂ q :=
  DirichletCharacter.changeLevel hr χ * DirichletCharacter.changeLevel hs ψ

def productTrace {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s] (hr : r ∣ q) (hs : s ∣ q)
    (n : ℕ) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) : ℂ :=
  ∑ u : (ZMod q)ˣ, (χ (ZMod.unitsMap hr u : ZMod r) * ψ (ZMod.unitsMap hs u : ZMod s)) *
    ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))

theorem productTrace_eq_gauss {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (n : ℕ) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    productTrace hr hs n χ ψ =
      gaussSum (inducedPair hr hs χ ψ) (ZMod.stdAddChar.mulShift (-(n : ZMod q))) := by
  have level {t : ℕ} (ht : t ∣ q) (θ : DirichletCharacter ℂ t) (u : (ZMod q)ˣ) :
      θ (ZMod.unitsMap ht u : ZMod t) = DirichletCharacter.changeLevel ht θ (u : ZMod q) := by
    rw [ZMod.unitsMap_val, ← DirichletCharacter.changeLevel_eq_cast_of_dvd]
  unfold productTrace
  simp_rw [level]
  exact sum_units_eq_sum_residues (inducedPair hr hs χ ψ)
    (fun u : ZMod q => ZMod.stdAddChar ((-(n : ZMod q)) * u))

theorem norm_productTrace_le_conductor {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (n : ℕ) (hcop : n.Coprime q)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    ‖productTrace hr hs n χ ψ‖ ≤ Real.sqrt (inducedPair hr hs χ ψ).conductor := by
  let θ := inducedPair hr hs χ ψ
  let a : (ZMod q)ˣ := -(ZMod.unitOfCoprime n hcop)
  have ha : (a : ZMod q) = -(n : ZMod q) := by simp [a]
  rw [productTrace_eq_gauss, ← ha, gaussSum_mulShift_eq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
    (norm_dirichlet_gauss_standard θ)

theorem norm_productTrace_le {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (n : ℕ) (hcop : n.Coprime q)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    ‖productTrace hr hs n χ ψ‖ ≤ Real.sqrt q := by
  apply (norm_productTrace_le_conductor hr hs n hcop χ ψ).trans
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (inducedPair hr hs χ ψ).conductor_dvd_level

def modeCoeff {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : ℂ :=
  gaussSum χ⁻¹ ZMod.stdAddChar / (r.totient : ℂ)

theorem norm_modeCoeff_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖modeCoeff χ‖ ≤ Real.sqrt χ.conductor / (r.totient : ℝ) := by
  unfold modeCoeff
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [DirichletCharacter.conductor_inv] using norm_dirichlet_gauss_standard χ⁻¹

theorem unit_phase_expansion {r : ℕ} [NeZero r] (a u b : (ZMod r)ˣ) :
    ZMod.stdAddChar ((a : ZMod r) * (u : ZMod r) * (b : ZMod r)) =
      ∑ χ : DirichletCharacter ℂ r, modeCoeff χ * χ (a : ZMod r) * χ (b : ZMod r) * χ (u : ZMod r) := by
  calc
    _ = (∑ χ : DirichletCharacter ℂ r,
        (∑ x : (ZMod r)ˣ, star (χ (x : ZMod r)) *
          ZMod.stdAddChar ((a : ZMod r) * (x : ZMod r) * (b : ZMod r))) * χ (u : ZMod r)) /
          (r.totient : ℂ) := unit_character_expansion _ u
    _ = _ := by
      simp_rw [unit_twisted_gauss, sum_div]
      exact sum_congr rfl fun χ _ => by unfold modeCoeff; ring

def modeMixture {q r : ℕ} (hr : r ∣ q) (C : Finset (DirichletCharacter ℂ r))
    (w : DirichletCharacter ℂ r → ℂ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ C, w χ * χ (ZMod.unitsMap hr u : ZMod r)

theorem pair_expand {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (n : ℕ)
    (C : Finset (DirichletCharacter ℂ r)) (D : Finset (DirichletCharacter ℂ s))
    (w : DirichletCharacter ℂ r → ℂ) (v : DirichletCharacter ℂ s → ℂ) :
    (∑ u : (ZMod q)ˣ, modeMixture hr C w u * modeMixture hs D v u *
      ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))) =
      ∑ χ ∈ C, ∑ ψ ∈ D, (w χ * v ψ) * productTrace hr hs n χ ψ := by
  classical
  let t (u : (ZMod q)ˣ) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :=
    (w χ * v ψ) * ((χ (ZMod.unitsMap hr u : ZMod r) * ψ (ZMod.unitsMap hs u : ZMod s)) *
      ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q)))
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ χ ∈ C, ∑ ψ ∈ D, t u χ ψ := by
      refine sum_congr rfl fun u _ => ?_
      simp only [modeMixture, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
      dsimp [t]
      ring
    _ = ∑ χ ∈ C, ∑ u : (ZMod q)ˣ, ∑ ψ ∈ D, t u χ ψ := sum_comm
    _ = ∑ χ ∈ C, ∑ ψ ∈ D, ∑ u : (ZMod q)ˣ, t u χ ψ := by
      exact sum_congr rfl fun χ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
      rw [productTrace, mul_sum]

theorem norm_pair_le {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (n : ℕ) (hcop : n.Coprime q)
    (C : Finset (DirichletCharacter ℂ r)) (D : Finset (DirichletCharacter ℂ s))
    (w : DirichletCharacter ℂ r → ℂ) (v : DirichletCharacter ℂ s → ℂ) :
    ‖∑ u : (ZMod q)ˣ, modeMixture hr C w u * modeMixture hs D v u *
      ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))‖ ≤
      (∑ χ ∈ C, ‖w χ‖) * (∑ ψ ∈ D, ‖v ψ‖) * Real.sqrt q := by
  rw [pair_expand]
  calc
    _ ≤ ∑ χ ∈ C, ∑ ψ ∈ D, ‖(w χ * v ψ) * productTrace hr hs n χ ψ‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun χ _ => norm_sum_le _ _)
    _ ≤ ∑ χ ∈ C, ∑ ψ ∈ D, (‖w χ‖ * ‖v ψ‖) * Real.sqrt q := by
      refine sum_le_sum fun χ _ => sum_le_sum fun ψ _ => ?_
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_productTrace_le hr hs n hcop χ ψ) (by positivity)
    _ = _ := by
      simp only [sum_mul, mul_sum]
      exact sum_comm

theorem unit_box_expansion {r : ℕ} [NeZero r] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (a : ι → (ZMod r)ˣ) (b : κ → (ZMod r)ˣ)
    (w : ι → ℂ) (v : κ → ℂ) (u : (ZMod r)ˣ) :
    (∑ i ∈ I, ∑ j ∈ J, (w i * v j) *
      ZMod.stdAddChar ((a i : ZMod r) * (u : ZMod r) * (b j : ZMod r))) =
    ∑ χ : DirichletCharacter ℂ r, modeCoeff χ *
       (∑ i ∈ I, w i * χ (a i : ZMod r)) * (∑ j ∈ J, v j * χ (b j : ZMod r)) * χ (u : ZMod r) := by
  let t (i : ι) (j : κ) (χ : DirichletCharacter ℂ r) :=
    (w i * v j) * (modeCoeff χ * χ (a i : ZMod r) * χ (b j : ZMod r) * χ (u : ZMod r))
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ χ : DirichletCharacter ℂ r, t i j χ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [unit_phase_expansion, mul_sum]
    _ = ∑ i ∈ I, ∑ χ : DirichletCharacter ℂ r, ∑ j ∈ J, t i j χ :=
      sum_congr rfl fun i _ => sum_comm
    _ = ∑ χ : DirichletCharacter ℂ r, ∑ i ∈ I, ∑ j ∈ J, t i j χ := sum_comm
    _ = _ := by
      refine sum_congr rfl fun χ _ => ?_
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by dsimp [t]; ring

theorem scaled_phase_eq {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (g : ℕ) (scale : q = g*r) (u : (ZMod q)ˣ) (a b : ℕ) :
    ZMod.stdAddChar (((g*a*b : ℕ) : ZMod q) * (u : ZMod q)) =
      ZMod.stdAddChar ((a : ZMod r) * (ZMod.unitsMap hr u : ZMod r) * (b : ZMod r)) := by
  let z := (u : ZMod q).val
  have zq : (z : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
  have zr : (z : ZMod r) = (ZMod.unitsMap hr u : ZMod r) := by
    rw [ZMod.unitsMap_val, ← zq, ZMod.cast_natCast hr]
  have eq₁ : ((g*a*b : ℕ) : ZMod q) * (u : ZMod q) =
      ((g*(a*z*b) : ℕ) : ZMod q) := by rw [← zq]; push_cast; ring
  have eq₂ : (a : ZMod r) * (ZMod.unitsMap hr u : ZMod r) * (b : ZMod r) =
      ((a*z*b : ℕ) : ZMod r) := by rw [← zr]; push_cast; rfl
  rw [eq₁, eq₂, B13NondividingResidueReductionProof.DyadicMixedB4RamanujanUnits.stdAddChar_rescale g (a*z*b) scale]

/-- On a fixed gcd stratum the untwisted rectangle in the numerator has these exact
character coefficients. The finite supports allow incomplete long sums. -/
theorem scaled_box_expansion {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (g : ℕ) (scale : q = g*r) (u : (ZMod q)ˣ) (I J : Finset ℕ)
    (hi : ∀ i ∈ I, i.Coprime r) (hj : ∀ j ∈ J, j.Coprime r)
    (w v : ℕ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, (w i * v j) *
      ZMod.stdAddChar (((g*i*j : ℕ) : ZMod q) * (u : ZMod q))) =
    ∑ χ : DirichletCharacter ℂ r, modeCoeff χ *
      (∑ i ∈ I, w i * χ (i : ZMod r)) * (∑ j ∈ J, v j * χ (j : ZMod r)) *
        χ (ZMod.unitsMap hr u : ZMod r) := by
  classical
  let a (i : ℕ) : (ZMod r)ˣ := if h : i.Coprime r then ZMod.unitOfCoprime i h else 1
  have val {i : ℕ} (h : i.Coprime r) : (a i : ZMod r) = (i : ZMod r) := by
    simp only [a, dite_eq_left h, ZMod.coe_unitOfCoprime]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, (w i * v j) *
      ZMod.stdAddChar ((a i : ZMod r) * (ZMod.unitsMap hr u : ZMod r) * (a j : ZMod r)) := by
        exact sum_congr rfl fun i hi' => sum_congr rfl fun j hj' => by
          rw [scaled_phase_eq hr g scale, val (hi i hi'), val (hj j hj')]
    _ = _ := by
      rw [unit_box_expansion]
      refine sum_congr rfl fun χ _ => ?_
      have L : (∑ i ∈ I, w i * χ (a i : ZMod r)) = ∑ i ∈ I, w i * χ (i : ZMod r) :=
        sum_congr rfl fun i hi' => by rw [val (hi i hi')]
      have R : (∑ j ∈ J, v j * χ (a j : ZMod r)) = ∑ j ∈ J, v j * χ (j : ZMod r) :=
        sum_congr rfl fun j hj' => by rw [val (hj j hj')]
      rw [L,R]

open scoped Classical in
def numeratorMean {q : ℕ} (F : (ZMod q)ˣ → ℂ) : ℂ :=
  (∑ u : (ZMod q)ˣ, F u) / (q.totient : ℂ)

theorem mean_modeMixture {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (w : DirichletCharacter ℂ r → ℂ) :
    numeratorMean (modeMixture hr univ w) = w 1 := by
  classical
  have pulled (χ : DirichletCharacter ℂ r) :
      (∑ u : (ZMod q)ˣ, χ (ZMod.unitsMap hr u : ZMod r)) =
        if χ = 1 then (q.totient : ℂ) else 0 := by
    by_cases h : χ=1
    · subst χ
      simp [ZMod.card_units_eq_totient]
    · rw [ite_eq_right h]
      let θ := DirichletCharacter.changeLevel hr χ
      have lv (u : (ZMod q)ˣ) : χ (ZMod.unitsMap hr u : ZMod r) = θ (u : ZMod q) := by
        rw [ZMod.unitsMap_val, ← DirichletCharacter.changeLevel_eq_cast_of_dvd]
      simp_rw [lv]
      calc
        _ = ∑ x : ZMod q, θ x := by
          simpa only [mul_one] using sum_units_eq_sum_residues θ (fun _ => 1)
        _ = 0 := MulChar.sum_eq_zero_of_ne_one (fun hh => h ((DirichletCharacter.changeLevel_eq_one_iff hr).mp hh))
  have φ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold numeratorMean modeMixture
  rw [sum_comm]
  simp_rw [←mul_sum, pulled]
  simp [mul_ite, φ]

open scoped Classical in
theorem nonprincipal_modeMixture {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (w : DirichletCharacter ℂ r → ℂ) (u : (ZMod q)ˣ) :
    modeMixture hr univ w u - numeratorMean (modeMixture hr univ w) =
      modeMixture hr (univ.erase 1) w u := by
  classical
  rw [mean_modeMixture, sub_eq_iff_eq_add]
  unfold modeMixture
  have h := sum_erase_add (s := (univ : Finset (DirichletCharacter ℂ r)))
    (fun χ => w χ * χ (ZMod.unitsMap hr u : ZMod r)) (mem_univ 1)
  simpa only [MulChar.one_apply_coe, mul_one] using h.symm

end
end GoldbachB22CoprimeCharacter

namespace B22CoprimeSieve
open Finset B13NondividingResidueReductionProof
noncomputable section
open scoped Classical

/-- Count all lifts of primitive conductors through the moduli q/g in one block. -/
theorem conductor_multiplicity (Q : ℕ) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ q ∈ Ioc Q (2*Q), ∑ g ∈ q.divisors, ∑ f ∈ (q/g).divisors, (f:ℝ)*w f) ≤
    (2*(Q:ℝ)) * (1+Real.log (2*(Q:ℝ))) * ∑ f ∈ Icc 1 (2*Q), w f := by
  let S := Icc 1 (2*Q)
  let R := Ioc Q (2*Q)
  let a (g f q : ℕ) : ℝ := if g*f ∣ q then (f:ℝ)*w f else 0
  have row (q : ℕ) (hq : q ∈ R) :
      (∑ g ∈ q.divisors, ∑ f ∈ (q/g).divisors, (f:ℝ)*w f) ≤
      ∑ g ∈ S, ∑ f ∈ S, a g f q := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hq
    have pos : 0 < q := by omega
    have inside (t : ℕ) (ht : t ∈ q.divisors) : t ∈ S :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ht,(Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors ht)).trans hi⟩
    have nonneg (g f : ℕ) : 0 ≤ a g f q := by
      dsimp [a]; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (hw f)
      · exact le_rfl
    calc
      _ ≤ ∑ g ∈ q.divisors, ∑ f ∈ S, a g f q := by
        apply sum_le_sum
        intro g hg
        have dv := Nat.dvd_of_mem_divisors hg
        have subset : (q/g).divisors ⊆ S := fun f hf =>
          mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hf,
            (Nat.divisor_le hf).trans ((Nat.div_le_self ..).trans hi)⟩
        calc
          _ = ∑ f ∈ (q/g).divisors, a g f q := by
            apply sum_congr rfl
            intro f hf
            have hf' := Nat.mul_dvd_of_dvd_div dv (Nat.dvd_of_mem_divisors hf)
            simp [a,hf']
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset fun f _ _ => nonneg g f
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ ht => inside _ ht)
        (fun g _ _ => sum_nonneg fun f _ => nonneg g f)
  have count (g f : ℕ) : (R.filter (fun q => g*f ∣ q)).card ≤ 2*Q/(g*f) := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro q hq
    obtain ⟨qr,qd⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp qr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,qd⟩
  have col (g : ℕ) (hg : g ∈ S) (f : ℕ) :
      (∑ q ∈ R, a g f q) ≤ ((2*(Q:ℝ))*(g:ℝ)⁻¹)*w f := by
    have gp : 0 < (g:ℝ) := by exact_mod_cast (mem_Icc.mp hg).1
    have mc : (R.filter (fun q => g*f ∣ q)).card * (g*f) ≤ 2*Q :=
      (Nat.mul_le_mul_right _ (count g f)).trans (Nat.div_mul_le_self ..)
    have mc' : ((R.filter (fun q => g*f ∣ q)).card:ℝ)*(g*f) ≤ 2*(Q:ℝ) := by exact_mod_cast mc
    have mc'' : ((R.filter (fun q => g*f ∣ q)).card:ℝ)*f ≤ 2*(Q:ℝ)/g := by
      apply (le_div_iff₀ gp).mpr
      convert mc' using 1; ring
    calc
      _ = ((R.filter (fun q => g*f ∣ q)).card:ℝ)*f*w f := by
        unfold a
        rw [← sum_filter, sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right mc'' (hw f)
  have rearr :
      (∑ q ∈ R, ∑ g ∈ S, ∑ f ∈ S, a g f q) = ∑ g ∈ S, ∑ f ∈ S, ∑ q ∈ R, a g f q := by
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_comm
  have harm := B13NondividingResidueReductionProof.DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le (2*Q)
  push_cast at harm
  calc
    _ ≤ ∑ q ∈ R, ∑ g ∈ S, ∑ f ∈ S, a g f q := sum_le_sum row
    _ = _ := rearr
    _ ≤ ∑ g ∈ S, ∑ f ∈ S, ((2*(Q:ℝ))*(g:ℝ)⁻¹)*w f :=
      sum_le_sum fun g hg => sum_le_sum fun f _ => col g hg f
    _ = ((2*(Q:ℝ))*(∑ g ∈ S, (g:ℝ)⁻¹)) * ∑ f ∈ S, w f := by
      simp_rw [← mul_sum]; rw [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harm (by positivity))
      (sum_nonneg fun f _ => hw f)

open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve

def primitiveEnergy (M : ℤ) (N f : ℕ) (b : ℤ → ℂ) : ℝ :=
  ∑ χ ∈ primitiveCharacters f, ‖intervalCharacterSum b M N f χ‖^2

/-- Uniform in the integer origin, with conductor one included. -/
theorem lifted_primitive_large_sieve (Q : ℕ) (hQ : 0 < Q) (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    (∑ q ∈ Ioc Q (2*Q), ∑ g ∈ q.divisors, ∑ f ∈ (q/g).divisors,
      (f:ℝ)*primitiveEnergy M N f b) ≤
    128*(Q:ℝ)*(1+Real.log (2*(Q:ℝ)))*((N:ℝ)+(2*(Q:ℝ))^2)*
      ∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  have pos (f : ℕ) : 0 ≤ primitiveEnergy M N f b := sum_nonneg fun _ _ => sq_nonneg _
  have drop : (∑ f ∈ Icc 1 (2*Q), primitiveEnergy M N f b) ≤
      ∑ f ∈ Icc 1 (2*Q), ((f:ℝ)/f.totient)*primitiveEnergy M N f b := by
    apply sum_le_sum
    intro f hf
    have fpos := (mem_Icc.mp hf).1
    have fp : 0 < (f.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr fpos
    have wt : (1:ℝ) ≤ f/f.totient := (one_le_div fp).mpr (by exact_mod_cast Nat.totient_le f)
    exact le_mul_of_one_le_left (pos f) wt
  have sieve := characterLargeSieveNat M N (2*Q) b (by omega)
  push_cast at sieve
  have mass := drop.trans sieve
  have q1 : (1:ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast (show 1≤2*Q by omega)
  have logpos := Real.log_nonneg q1
  have cpos : 0 ≤ (2*(Q:ℝ))*(1+Real.log (2*(Q:ℝ))) := by positivity
  refine (conductor_multiplicity Q _ pos).trans ((mul_le_mul_of_nonneg_left mass cpos).trans_eq ?_)
  ring

/-- Group actual characters of a quotient modulus by conductor. Coefficients may be
supported on any common set of integers prime to that modulus. -/
theorem character_energy_at_level (r : ℕ) [NeZero r] (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hb : ∀ t ∈ Ioc M (M + (N : ℤ)), b t ≠ 0 → IsCoprime t (r : ℤ)) :
    (∑ χ : DirichletCharacter ℂ r,
      (χ.conductor : ℝ) * ‖intervalCharacterSum b M N r χ‖^2) =
    ∑ f ∈ r.divisors, (f : ℝ) * primitiveEnergy M N f b := by
  classical
  rw [B13NondividingResidueReductionProof.DyadicMixedB4ConductorPartition.sum_conductor_partition,
    ← sum_attach r.divisors (fun f => (f : ℝ) * primitiveEnergy M N f b)]
  refine sum_congr rfl fun d _ => ?_
  unfold primitiveEnergy
  rw [mul_sum]
  refine sum_congr rfl fun χ χmem => ?_
  have hprim : χ.conductor = d.1 := (mem_filter.mp χmem).2
  have hd := (Nat.mem_divisors.mp d.2).1
  have tr : intervalCharacterSum b M N r (DirichletCharacter.changeLevel hd χ) =
      intervalCharacterSum b M N d.1 χ := by
    unfold intervalCharacterSum
    refine sum_congr rfl fun t ht => ?_
    by_cases hbt : b t = 0
    · simp [hbt]
    · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd (hb t ht hbt)]
  rw [DirichletCharacter.conductor_changeLevel, hprim, tr]

/-- Sum over the actual full groups, including the principal character, on a common
interval whose occupied integers are invertible at all moduli in this block. -/
theorem lifted_character_large_sieve (Q : ℕ) (hQ : 0 < Q) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hb : ∀ r : ℕ, 0 < r → r ≤ 2*Q →
      ∀ t ∈ Ioc M (M + (N : ℤ)), b t ≠ 0 → IsCoprime t (r : ℤ)) :
    (∑ q ∈ Ioc Q (2*Q), ∑ g ∈ q.divisors,
      ∑ χ : DirichletCharacter ℂ (q/g),
        (χ.conductor : ℝ) * ‖intervalCharacterSum b M N (q/g) χ‖^2) ≤
    128*(Q:ℝ)*(1+Real.log (2*(Q:ℝ)))*((N:ℝ)+(2*(Q:ℝ))^2)*
      ∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  refine Eq.trans_le ?_ (lifted_primitive_large_sieve Q hQ M N b)
  refine sum_congr rfl fun q hq => sum_congr rfl fun g hg => ?_
  have gd := Nat.dvd_of_mem_divisors hg
  have gp := Nat.pos_of_mem_divisors hg
  have qp : 0 < q := lt_trans hQ (mem_Ioc.mp hq).1
  have rp := Nat.div_pos (Nat.le_of_dvd qp gd) gp
  let : NeZero (q/g) := ⟨rp.ne'⟩
  exact character_energy_at_level (q/g) M N b
    (hb (q/g) rp ((Nat.div_le_self q g).trans (mem_Ioc.mp hq).2))

/-- Reindex any functional of the conductor and all integer values of its primitive
character. This needs no coprimality restriction on the evaluation points. -/
theorem sum_primitive_functional {A : Type*} [AddCommMonoid A] (r : ℕ) [NeZero r]
    (F : ℕ → (ℤ → ℂ) → A) :
    (∑ χ : DirichletCharacter ℂ r,
        F χ.conductor (fun t => χ.primitiveCharacter (t : ZMod χ.conductor))) =
      ∑ f ∈ r.divisors, ∑ ψ ∈ primitiveCharacters f, F f (fun t => ψ (t : ZMod f)) := by
  classical
  rw [B13NondividingResidueReductionProof.DyadicMixedB4ConductorPartition.sum_conductor_partition,
    ← sum_attach r.divisors (fun f => ∑ ψ ∈ primitiveCharacters f, F f (fun t => ψ (t : ZMod f)))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun ψ hψ => ?_
  have hd := (Nat.mem_divisors.mp d.2).1
  have prim : ψ.conductor = d.1 := (mem_filter.mp hψ).2
  have intValues :
      (fun t : ℤ => (DirichletCharacter.changeLevel hd ψ).primitiveCharacter
        (t : ZMod (DirichletCharacter.changeLevel hd ψ).conductor)) =
      (fun t : ℤ => ψ (t : ZMod d.1)) := by
    funext t
    rw [DirichletCharacter.primitiveCharacter_changeLevel_apply hd ψ t]
    by_cases ht : IsCoprime t (d.1 : ℤ)
    · exact ψ.primitiveCharacter_apply_of_isCoprime ht
    · have ht' : ¬IsCoprime t (ψ.conductor : ℤ) := by simpa only [prim] using ht
      rw [(DirichletCharacter.apply_eq_zero_iff ψ.primitiveCharacter t).mpr ht',
        (DirichletCharacter.apply_eq_zero_iff ψ t).mpr ht]
  rw [intValues, DirichletCharacter.conductor_changeLevel, prim]

theorem primitive_character_energy_at_level (r : ℕ) [NeZero r] (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    (∑ χ : DirichletCharacter ℂ r, (χ.conductor : ℝ) *
      ‖intervalCharacterSum b M N χ.conductor χ.primitiveCharacter‖^2) =
    ∑ f ∈ r.divisors, (f : ℝ) * primitiveEnergy M N f b := by
  have eqn := sum_primitive_functional r
    (fun f u => (f : ℝ) * ‖∑ t ∈ Ioc M (M+(N:ℤ)), b t * u t‖^2)
  simpa only [primitiveEnergy, intervalCharacterSum, mul_sum] using eqn

/-- The long sum formed from each actual character's primitive part. No unit-support
assumption on the common coefficients or on evaluated integers is required. -/
theorem primitive_character_large_sieve (Q : ℕ) (hQ : 0 < Q) (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    (∑ q ∈ Ioc Q (2*Q), ∑ g ∈ q.divisors,
      ∑ χ : DirichletCharacter ℂ (q/g), (χ.conductor : ℝ) *
        ‖intervalCharacterSum b M N χ.conductor χ.primitiveCharacter‖^2) ≤
    128*(Q:ℝ)*(1+Real.log (2*(Q:ℝ)))*((N:ℝ)+(2*(Q:ℝ))^2)*
      ∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  refine Eq.trans_le ?_ (lifted_primitive_large_sieve Q hQ M N b)
  refine sum_congr rfl fun q hq => sum_congr rfl fun g hg => ?_
  have rp := Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)
  let : NeZero (q/g) := ⟨rp.ne'⟩
  exact primitive_character_energy_at_level (q/g) M N b

end
end B22CoprimeSieve

namespace B22CoprimeSieve
open Finset

theorem unit_support_of_large_primes (Q : ℕ) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (h : ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 →
      ∃ p : ℕ, t=(p:ℤ) ∧ p.Prime ∧ 2*Q<p) :
    ∀ r : ℕ, 0 < r → r ≤ 2*Q →
      ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 → IsCoprime t (r:ℤ) := by
  intro r hr hupper t ht hb
  obtain ⟨p,rfl,hp,hpQ⟩ := h t ht hb
  apply Nat.isCoprime_iff_coprime.mpr
  exact hp.coprime_iff_not_dvd.mpr (fun hpr => (not_le_of_gt (hupper.trans_lt hpQ)) (Nat.le_of_dvd hr hpr))

theorem interval_energy_le_of_norm (M : ℤ) (N : ℕ) (b : ℤ → ℂ) (U : ℝ)
    (hb : ∀ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖ ≤ U) :
    (∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2) ≤ (N:ℝ)*U^2 := by
  calc
    _ ≤ ∑ _t ∈ Ioc M (M+(N:ℤ)), U^2 :=
      sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
    _ = _ := by simp

noncomputable def primeLogTwist (R : ℕ) (e : ℤ → ℂ) (t : ℤ) : ℂ :=
  if 0 ≤ t ∧ R < t.toNat ∧ t.toNat.Prime then (Real.log t.toNat : ℂ) * e t else 0

theorem primeLogTwist_unit_support (Q R : ℕ) (hR : 2*Q ≤ R) (P : ℕ) (e : ℤ → ℂ) :
    ∀ r : ℕ, 0 < r → r ≤ 2*Q →
      ∀ t ∈ Ioc (0:ℤ) (0+(P:ℤ)), primeLogTwist R e t ≠ 0 → IsCoprime t (r:ℤ) := by
  apply unit_support_of_large_primes
  intro t _ ht
  by_cases p : 0 ≤ t ∧ R < t.toNat ∧ t.toNat.Prime
  · exact ⟨t.toNat, (Int.toNat_of_nonneg p.1).symm, p.2.2, hR.trans_lt p.2.1⟩
  · exact False.elim (ht (by unfold primeLogTwist; rw [ite_eq_right p]))

theorem primeLogTwist_energy (R P n : ℕ) (hPn : P ≤ n) (e : ℤ → ℂ)
    (he : ∀ t, ‖e t‖=1) :
    (∑ t ∈ Ioc (0:ℤ) (0+(P:ℤ)), ‖primeLogTwist R e t‖^2) ≤
      (P:ℝ)*(Real.log n)^2 := by
  apply interval_energy_le_of_norm
  intro t ht
  obtain ⟨tl,tu⟩ := mem_Ioc.mp ht
  have hi : t.toNat ≤ P := by omega
  have hp : 0 < t.toNat := by omega
  have nn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast ((show 1 ≤ t.toNat from hp).trans (hi.trans hPn))
  unfold primeLogTwist
  split_ifs
  · simp only [norm_mul, Complex.norm_real, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp))]
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hi.trans hPn)
  · simpa only [norm_zero] using Real.log_nonneg nn

end B22CoprimeSieve

namespace B22CoprimeSieve
noncomputable section
open Finset B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.B22CoprimeShort
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve

def dyadicRowSum (S : Finset ℕ) (a : ℕ → ℂ)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g)))
    (M : ℤ) (N : ℕ) (b : ℤ → ℂ) (q : ℕ) : ℝ :=
  ∑ g ∈ q.divisors, row (reducedSupport S q g) (fun m => a (m*g)) (C q g)
    (intervalCharacterSum b M N (q/g))

/-- One-side dyadic second moment for the actual gcd slices with arbitrary character
masks on each slice and an arbitrary subset of active denominators. -/
theorem one_side_dyadic (Q A : ℕ) (hQ : 0 < Q) (hA : A ≤ Q)
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q)) (T U : ℝ)
    (htau : ∀ q ∈ K, (q.divisors.card:ℝ) ≤ T)
    (S : Finset ℕ) (a : ℕ → ℂ) (hS : S ⊆ Ioc 0 A) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g)))
    (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hb : ∀ r : ℕ, 0 < r → r ≤ 2*Q →
      ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 → IsCoprime t (r:ℤ)) :
    (∑ q ∈ K, (dyadicRowSum S a C M N b q)^2) ≤
      128*(A:ℝ)*T^2*U^2*(1+Real.log (2*(Q:ℝ)))*((N:ℝ)+(2*(Q:ℝ))^2)*
        ∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  classical
  let mass (q g : ℕ) : ℝ := longMass univ (intervalCharacterSum b M N (q/g))
  have mass_pos (q g : ℕ) : 0 ≤ mass q g := sum_nonneg fun _ _ => by positivity
  have Qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have coef : 0 ≤ (A:ℝ)/Q*T^2*U^2 := by positivity
  have per_q (q : ℕ) (hq : q ∈ K) :
      (dyadicRowSum S a C M N b q)^2 ≤ ((A:ℝ)/Q*T^2*U^2)*∑ g ∈ q.divisors, mass q g := by
    have Qq := (mem_Ioc.mp (hK hq)).1
    have qp := hQ.trans Qq
    have cap : (A:ℝ)/q ≤ (A:ℝ)/Q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg A) Qp (by exact_mod_cast Qq.le)
    have dcap := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q.divisors.card) (htau q hq) 2
    have layers := sum_layers_square (q:=q) (A:=A) q.divisors Subset.rfl
      (fun g => row (reducedSupport S q g) (fun m => a (m*g)) (C q g)
        (intervalCharacterSum b M N (q/g))) (mass q) U (by
        intro g hg
        have rp := Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)
        let : NeZero (q/g) := ⟨rp.ne'⟩
        have layer := gcd_layer_square (s:=q/g) (g:=g) qp
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)) S a (C q g)
          (intervalCharacterSum b M N (q/g)) (hA.trans Qq.le) hS ha
        refine layer.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact sum_le_univ_sum_of_nonneg fun χ => by positivity)
    exact layers.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul cap dcap (sq_nonneg _) (by positivity)) (sq_nonneg _))
      (sum_nonneg fun g _ => mass_pos q g))
  have sieve := lifted_character_large_sieve Q hQ M N b hb
  calc
    _ ≤ ∑ q ∈ K, ((A:ℝ)/Q*T^2*U^2)*∑ g ∈ q.divisors, mass q g := sum_le_sum per_q
    _ = ((A:ℝ)/Q*T^2*U^2)*∑ q ∈ K, ∑ g ∈ q.divisors, mass q g := (mul_sum ..).symm
    _ ≤ ((A:ℝ)/Q*T^2*U^2)*∑ q ∈ Ioc Q (2*Q), ∑ g ∈ q.divisors, mass q g :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hK
        (fun q _ _ => sum_nonneg fun g _ => mass_pos q g)) coef
    _ ≤ _ := (mul_le_mul_of_nonneg_left sieve coef).trans_eq (by field_simp [Qp.ne'])
end
end B22CoprimeSieve

namespace B22CoprimeSieve
noncomputable section
open Finset

/-- The actual long coefficients log(p)e(p) above the prime cutoff. -/
theorem one_side_prime_dyadic (Q A : ℕ) (hQ : 0 < Q) (hA : A ≤ Q)
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q)) (T U : ℝ)
    (htau : ∀ q ∈ K, (q.divisors.card:ℝ) ≤ T)
    (S : Finset ℕ) (a : ℕ → ℂ) (hS : S ⊆ Ioc 0 A) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g)))
    (R P n : ℕ) (hR : 2*Q ≤ R) (hP : P ≤ n) (e : ℤ → ℂ) (he : ∀ t, ‖e t‖=1) :
    (∑ q ∈ K, (dyadicRowSum S a C 0 P (primeLogTwist R e) q)^2) ≤
      128*(A:ℝ)*T^2*U^2*(1+Real.log (2*(Q:ℝ)))*((P:ℝ)+(2*(Q:ℝ))^2)*
        ((P:ℝ)*(Real.log n)^2) := by
  have lg : 0 ≤ Real.log (2*(Q:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*Q by omega))
  refine (one_side_dyadic Q A hQ hA K hK T U htau S a hS ha C 0 P (primeLogTwist R e)
    (primeLogTwist_unit_support Q R hR P e)).trans ?_
  exact mul_le_mul_of_nonneg_left (primeLogTwist_energy R P n hP e he) (by positivity)

end
end B22CoprimeSieve

namespace GoldbachB22CoprimeCharacter
noncomputable section
open Finset B13NondividingResidueReductionProof.B22CoprimeShort
local instance joinUnitFintype (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

/-- A reduced gcd layer with its own character mask and short and long coefficients. -/
structure TraceLayer (q : ℕ) where
  level : ℕ
  dvdLevel : level ∣ q
  support : Finset ℕ
  shortWeight : ℕ → ℂ
  mask : Finset (DirichletCharacter ℂ level)
  longSum : DirichletCharacter ℂ level → ℂ

namespace TraceLayer
variable {q : ℕ} [NeZero q]

instance levelNeZero (L : TraceLayer q) : NeZero L.level :=
  ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) L.dvdLevel⟩

def coefficient (L : TraceLayer q) (χ : DirichletCharacter ℂ L.level) : ℂ :=
  modeCoeff χ * shortSum L.support L.shortWeight χ * L.longSum χ

def value (L : TraceLayer q) (u : (ZMod q)ˣ) : ℂ :=
  modeMixture L.dvdLevel L.mask L.coefficient u

def majorant (L : TraceLayer q) : ℝ :=
  B13NondividingResidueReductionProof.B22CoprimeShort.row L.support L.shortWeight L.mask L.longSum

theorem coefficient_sum_le (L : TraceLayer q) :
    (∑ χ ∈ L.mask, ‖L.coefficient χ‖) ≤ L.majorant := by
  unfold coefficient majorant B13NondividingResidueReductionProof.B22CoprimeShort.row
  rw [sum_div]
  refine sum_le_sum fun χ _ => ?_
  simp only [norm_mul]
  calc
    _ ≤ (Real.sqrt χ.conductor / L.level.totient) *
         ‖shortSum L.support L.shortWeight χ‖ * ‖L.longSum χ‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_modeCoeff_le χ) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem majorant_nonneg (L : TraceLayer q) : 0 ≤ L.majorant := by
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans L.coefficient_sum_le

theorem norm_two_layers_le (L R : TraceLayer q) (n : ℕ) (hn : n.Coprime q) :
    ‖∑ u : (ZMod q)ˣ, L.value u * R.value u *
       ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))‖ ≤
       L.majorant * R.majorant * Real.sqrt q := by
  refine (norm_pair_le L.dvdLevel R.dvdLevel n hn L.mask R.mask L.coefficient R.coefficient).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul L.coefficient_sum_le R.coefficient_sum_le
    (sum_nonneg fun _ _ => norm_nonneg _) L.majorant_nonneg

end TraceLayer

/-- Both finite families may use unrelated reduced levels, short supports, long sums,
and masks. In particular each side may retain only its nonprincipal characters. -/
theorem layered_trace_bound {q : ℕ} [NeZero q] (n : ℕ) (hn : n.Coprime q)
    {ι κ : Type*} (G : Finset ι) (H : Finset κ) (L : ι → TraceLayer q) (R : κ → TraceLayer q) :
    ‖∑ u : (ZMod q)ˣ, (∑ i ∈ G, (L i).value u) * (∑ j ∈ H, (R j).value u) *
      ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))‖ ≤
      Real.sqrt q * (∑ i ∈ G, (L i).majorant) * (∑ j ∈ H, (R j).majorant) := by
  let K (u : (ZMod q)ˣ) := ZMod.stdAddChar ((-(n : ZMod q)) * (u : ZMod q))
  let t (u : (ZMod q)ˣ) (i : ι) (j : κ) := (L i).value u * (R j).value u * K u
  have expand :
      (∑ u : (ZMod q)ˣ, (∑ i ∈ G, (L i).value u) * (∑ j ∈ H, (R j).value u) * K u) =
         ∑ i ∈ G, ∑ j ∈ H, ∑ u : (ZMod q)ˣ, t u i j := by
    calc
      _ = ∑ u : (ZMod q)ˣ, ∑ i ∈ G, ∑ j ∈ H, t u i j := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul_sum]
        simp only [sum_mul, t]
      _ = ∑ i ∈ G, ∑ u : (ZMod q)ˣ, ∑ j ∈ H, t u i j := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  change ‖∑ u : (ZMod q)ˣ, _ * _ * K u‖ ≤ _
  rw [expand]
  calc
    _ ≤ ∑ i ∈ G, ∑ j ∈ H, ‖∑ u : (ZMod q)ˣ, t u i j‖ :=
      (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)
    _ ≤ ∑ i ∈ G, ∑ j ∈ H, (L i).majorant * (R j).majorant * Real.sqrt q :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => (L i).norm_two_layers_le (R j) n hn
    _ = _ := by
      rw [mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring

end
end GoldbachB22CoprimeCharacter

end

section
/-!
### 目标与分母有公因子时的新增弧

沿用前文 e,b,D,H 和长质数核心。写 q∼Q 表示 Q<q≤2Q，令
d=(n,q)，h=q/d，g=(a,q)，s=q/g。记 U(m) 为模 m 单位群，
U=⌊n^(1/16)⌋ 为短系数的截断。下述 n^o(1) 只吸收固定次的对数、
整数 ≤O(n) 的约数个数以及有限多个这类因子的乘积。界对单个 n 成立。

**q|n 的互逆特征项。** 设 C_λ(β) 是真实指数和 S(r/q+β) 在 U(q)
上关于 λ 的系数，归一化使 S=Σλ C_λλ(r)。两侧是普通乘积。
当 q|n，分子迹是 φ(q)·1_{λμ=1}，所以需要控制的和恰是
φ(q)Σλ C_λ C_{λ⁻¹}。任意删去若干逆对后，其模仍不超过
φ(q)Σλ |C_λ|²=Σ_{r∈U(q)}|S(r/q+β)|²。于是只须估计单个分母的二阶矩。

先取短块 A/2<a≤A，A≤b，长质数 √n<p≤P=⌊2n/A⌋，保留 ap≤n。
这次在 a 变量使用 common_twist。对每个 p 取 x=min(A,⌊n/p⌋)，
把 1_{1≤a≤x}e(βap) 精确写成 ∫₀¹ K_p(t)e(at)dt；同一包络
D(t)≥|K_p(t)| 满足 ∫D(t)dt≪(1+|β|AP)log(2A)≪log³n。
原短块和下界由 α(a) 的支撑保留。归一化后短权为 α(a)e(at)，长权
为 b_p=(log p)K_p(t)/D(t)，与 q 无关且 Σ|b_p|²≪P log²n。

令 χ 为模 s 特征、f 为其导子。对任何长 ≤s 的整数区间 J 和实频率 θ，
有 √f |Σ_{u∈J}χ(u)e(θu)|≪s n^o(1)。在模 s 的离散频率处，
先把区间示性函数作 Fourier 展开，系数绝对值和 O(log(2s))。
所有频率 k，包括零，都满足 √f |G_s(χ,k)|≤s τ(s)：从原始导子
提升时作 Möbius 反演，每个非零项至多 (s/f)√f，项数至多 τ(s)。
任意 θ 与 ⌊sθ⌋/s 的差 ≤1/s，再分部求和仅产生常数。
因 gu>1，α(gu)=−Σ_{j≤U,j|gu}μ(j)。每一项令 k=j/(j,g)，再写
u=kv。χ(kv)=χ(k)χ(v)，余下仍是长 ≤s 的区间和，频率可随 k 改变。
于是 √f |A_g(χ)|≪Us n^o(1)，包括主特征和来自非单位短因子的所有层。

对每个 s 的长和 Bχ=Σ_p b_pχ(p)，按剩余类作正交，再用柯西，
有 Σχ|Bχ|²≤(P+s)Σ_p|b_p|²≪P² n^o(1)。因为 φ(s)⁻¹≪n^o(1)/s
且加法展开系数的模至多 √f/φ(s)，每层的谱系数平方和 ≪U²P² n^o(1)。
从 U(s) 向 U(q) 提升是特征上的单射。合并各 g 至多损失 τ(q)²；
再用 U(q) 上的 Parseval、t 上的三角不等式并合并短块，分子二阶矩
对所有 q、所有 |β|≤H/(qn) 均 ≪q U²(n^(3/4))² n^o(1)。
乘实际弧宽 2H/(qn)，单个 q 的核心弧能量 ≪n^(23/24+o(1))。
q|n 只有 τ(n) 个。原权与核心之差在全圆的 L² 范数 ≪n^(5/12+o(1))，
二者各自 ≪n^(1/2+o(1))；各弧不交，分子上的特征投影为收缩，故对所选分母
合计的双线性恢复误差 ≪n^(11/12+o(1))。这证明了原权的整除层估计。

**中间公因子层。** 设 K 为 U(q)→U(h) 的核。相位 e(−nr/q)
只依赖模 h 的像。乘积特征在 K 上非平凡时分子迹为零；否则乘积来自模 h，
其迹至多 d√h。事实上约化映射的每个纤维大小相同且 ≤d，而 (n/d,h)=1。
使用上界 τ(n)√(qd) 也足够。这里必须先保留在 K 上互逆的配对。

在这一部分使用前文相反方向的 Fourier 分离，在 p 上完成截断，使长权
对各 q 共用，短权只需绝对值 ≤n^o(1)。固定短块 A 和一个核特征 ξ；
把模 s 特征中限制为 ξ 的子集记为 C。若 C 非空，取 χ₀∈C，它是
χ₀ 乘以从模 k=(s,h) 提升的所有特征的陪集。确因两特征之商在 K 上平凡，
其提升同时来自 s 与 h，故导子整除 (s,h)。反向包含由提升的复合性得到。
在单位支撑 u≤A/g 上，模 k 的每个剩余类至多出现 1+A/(gk) 次。
对该陪集用特征正交及柯西，故

  Σ_{χ∈C}|A_g(χ)|² ≤ φ(k)(1+A/(gk))(A/g)n^o(1)。

设 X_i(q,ξ) 是第 i 侧在这些特征上、各 g 层的系数绝对值总和。
χ 的导子为 f，在各 s 上的长和相同，因为 p>√n>2Q，写成 B_i(ψ)，
其中 ψ 是模 f 的原始特征。设 E_i(f)=Σ_{ψ 原始}|B_i(ψ)|²。
由 gk=h(d,g)，对每层用上式和 |G_s(χ,1)|≤√f，再对 g 用柯西，得到

  Σξ X_i(q,ξ)² ≪ n^o(1) (A_i h/q²)
      Σ_{g|q} ((d,g)+A_i/h) Σ_{f|q/g} f E_i(f)。

真正需要的分母重数为 f Σ_{q∼Q:f|q} Σ_{g|q/f}(d,g) ≪ Q n^o(1)。
写 q=fv，内和 ≤τ(v)(d,v)，而 Σ_{v≤X}(d,v)≤Σ_{j|d} j⌊X/j⌋≤Xτ(d)。
不带 (d,g) 的同一界也成立。因此在固定 d 的分母子集（可按 β 再删减）上，

  Σ_{q,ξ} X_i(q,ξ)² ≪ n^o(1) (A_i/d)(1+A_i d/Q)(P_i+Q²)P_i。

这里用了乘法大筛 Σ_{f≤2Q}E_i(f)≪(P_i+Q²)P_i n^o(1)，包括导子 1。
每个 q 的分子迹只配对 ξ 与 ξ⁻¹，所以对 (q,ξ) 用柯西即可处理两侧
不同的 A_i 和 Fourier 参数。再乘 β 区间长度 2H/(nQ)，每一对短块的
贡献 ≤√(V₁V₂)，其中

  V_i ≪ n^o(1) H/(n√(Qd)) · A_i(1+A_i d/Q)(P_i+Q²)P_i。

所有 t 积分只产生固定次对数。现有 frozen_iff_transition 已将待证区间
缩至 b<q≤⌈b(1+log n)^8⌉；对充分大 n，这些弧彼此分离，也与其余分母的弧分离。
因此 Q=n^(1/3+o(1))，P_i≥n^(2/3+o(1))，A_iP_i≪n，且 A_i≤b。
上式成为 V_i≪n^o(1)(n^(11/12)/√d+n^(5/6)√d)。
取 d≤n^(11/36)，得 ≪n^(71/72+o(1))。对 d>n^(11/36) 则回用前面的
单分母估计；每个 d|n 的倍数在块中至多 2Q/d 个，所得指数为
23/24+1/3−11/36=71/72。d 只有 τ(n) 个。恢复原权仍只损
n^(11/12+o(1))，故过渡弧的总贡献为 o(n)。外侧已有 O(n/(1+log n)) 界。
下文依次形式化这些估计，并在末尾对题面给定的积分应用所得结果。
-/
end

section
open Finset
namespace GoldbachB22ResonantTrace
noncomputable section
open GoldbachB22CoprimeCharacter
open B13NondividingResidueReductionProof.DyadicMixedB4CharacterFactorBound

theorem trace_at_divisor {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) {n : ℕ} (hn : q ∣ n)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    productTrace hr hs n χ ψ =
      if inducedPair hr hs χ ψ = 1 then (q.totient : ℂ) else 0 := by
  have zero : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hn
  rw [productTrace_eq_gauss, zero, neg_zero, AddChar.mulShift_zero]
  split_ifs with h
  · rw [h, gaussSum_one_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · exact gaussSum_one_right h

theorem trace_factors {q r s d h v : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (qh : q = d*h)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (nz : productTrace hr hs (d*v) χ ψ ≠ 0) :
    (inducedPair hr hs χ ψ).FactorsThrough h := by
  have hd : h ∣ q := ⟨d, by simpa [Nat.mul_comm] using qh⟩
  rw [productTrace_eq_gauss] at nz
  refine factorsThrough_of_gaussSum_ne_zero _ hd ?_ nz
  rw [AddChar.mulShift_mulShift]
  have zero : (-(↑(d*v : ℕ) : ZMod q)) * (h : ZMod q) = 0 := by
    rw [neg_mul, ← Nat.cast_mul, Nat.mul_right_comm d, ← qh, Nat.cast_mul, ZMod.natCast_self, zero_mul, neg_zero]
  rw [zero, AddChar.mulShift_zero]

theorem trace_gcd_bound {q r s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) {n : ℕ} (hn : 0 < n)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    ‖productTrace hr hs n χ ψ‖ ≤ (n.divisors.card : ℝ)*Real.sqrt ((q:ℝ)*n.gcd q) := by
  let θ := inducedPair hr hs χ ψ
  let c := θ.conductor
  let D := n.divisors.filter (fun e => c*e ∣ q)
  have gauss := norm_dirichlet_gauss_induced (dvd_refl q) θ n hn
  rw [DirichletCharacter.changeLevel_self] at gauss
  rw [productTrace_eq_gauss]
  refine ((norm_gauss_neg_shift_le θ _).trans gauss).trans ?_
  change Real.sqrt (c:ℝ)*(∑ e ∈ D, (e:ℝ)) ≤ _
  rw [mul_sum]
  have cap (e : ℕ) (he : e ∈ D) : Real.sqrt (c:ℝ)*e ≤ Real.sqrt ((q:ℝ)*n.gcd q) := by
    obtain ⟨hen,hce⟩ := mem_filter.mp he
    have eqd : e ∣ q := dvd_trans (dvd_mul_left e c) hce
    have hce' : ((c:ℝ)*e) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hce
    have hed : (e:ℝ) ≤ n.gcd q := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hn) (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hen) eqd)
    calc
      _ = Real.sqrt (((c:ℝ)*e)*e) := by
        rw [mul_assoc,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul_self (Nat.cast_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul hce' hed (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine (sum_le_sum cap).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) (Real.sqrt_nonneg _)

theorem divisor_arc_budget {ι : Type*} (mods : Finset ι) (area : ι → ℝ) (n : ℕ)
    (hcard : mods.card ≤ n.divisors.card) (B : ℝ) (hB : 0 ≤ B)
    (rows : ∀ q ∈ mods, area q ≤ B) : (∑ q ∈ mods, area q) ≤ (n.divisors.card:ℝ)*B := by
  refine (sum_le_sum rows).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

end
end GoldbachB22ResonantTrace
end

section
open Finset
namespace GoldbachB22ResonantSums
noncomputable section
open scoped Classical

def mass {ι κ : Type*} (S : Finset ι) (label : ι → κ) (w : ι → ℝ) (a : κ) :=
  ∑ i ∈ S.filter (fun i => label i=a), w i

theorem matched_sum {ι ι' κ : Type*} (S : Finset ι) (T : Finset ι')
    (labels : Finset κ) (a : ι → κ) (b : ι' → κ) (x : ι → ℝ) (y : ι' → ℝ)
    (F : ι → ι' → ℂ) (hx : ∀ i ∈ S, a i ∈ labels)
    {C : ℝ} (zero : ∀ i ∈ S, ∀ j ∈ T, a i ≠ b j → F i j = 0)
    (bound : ∀ i ∈ S, ∀ j ∈ T, a i = b j → ‖F i j‖ ≤ C*(x i*y j)) :
    ‖∑ i ∈ S, ∑ j ∈ T, F i j‖ ≤ C * (∑ l ∈ labels, mass S a x l * mass T b y l) := by
  classical
  have sub (i : ι) (hi : i ∈ S) :
      (∑ j ∈ T, F i j) = ∑ j ∈ T.filter (fun j => b j=a i), F i j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hm
    apply zero i hi j hj
    exact fun e => hm (mem_filter.mpr ⟨hj,e.symm⟩)
  have eqn : (∑ i ∈ S, ∑ j ∈ T, F i j) =
      ∑ l ∈ labels, ∑ i ∈ S.filter (fun i => a i=l), ∑ j ∈ T.filter (fun j => b j=l), F i j := by
    rw [← sum_fiberwise_of_maps_to hx (fun i => ∑ j ∈ T, F i j)]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i hi => by
      rw [sub i (mem_filter.mp hi).1,(mem_filter.mp hi).2]
  rw [eqn,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun l hl => ?_)
  dsimp only [mass]
  rw [sum_mul_sum,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  exact bound i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem matched_cauchy {ι : Type*} {κ : ι → Type*} (qs : Finset ι) (tags : (q : ι) → Finset (κ q))
    (x y : (q : ι) → κ q → ℝ) (F : ι → ℂ) {C E E' : ℝ} (hC : 0≤C)
    (row : ∀ q ∈ qs, ‖F q‖ ≤ C*∑ l ∈ tags q, x q l * y q l)
    (left : ∑ q ∈ qs, ∑ l ∈ tags q, (x q l)^2 ≤ E)
    (right : ∑ q ∈ qs, ∑ l ∈ tags q, (y q l)^2 ≤ E') :
    (∑ q ∈ qs, ‖F q‖) ≤ C*(Real.sqrt E * Real.sqrt E') := by
  refine (sum_le_sum row).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  let V := qs.sigma tags
  have cs := Real.sum_mul_le_sqrt_mul_sqrt V (fun i => x i.1 i.2) (fun i => y i.1 i.2)
  simp only [V,sum_sigma] at cs
  exact cs.trans (mul_le_mul (Real.sqrt_le_sqrt left) (Real.sqrt_le_sqrt right)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end GoldbachB22ResonantSums
end

section
open Finset
namespace GoldbachB22ResonantDyads
noncomputable section

def slice (S : Finset ℕ) (j : ℕ) := S.filter fun m => Nat.log 2 (m-1)=j

theorem slice_bounds {S : Finset ℕ} {m j : ℕ} (mem : m∈slice S j) (hm : 1 < m) :
    2^j < m ∧ m ≤ 2*(2^j) := by
  have index := (mem_filter.mp mem).2
  have low := Nat.pow_log_le_self 2 (show m-1≠0 by omega)
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (m-1)
  rw [index] at low high
  rw [pow_succ,Nat.mul_comm _ 2] at high
  omega

theorem slice_sum {Z : Type*} [AddCommMonoid Z] (S : Finset ℕ) (M : ℕ)
    (cap : ∀ m ∈ S, m≤M) (F : ℕ→Z) :
    (∑ m ∈ S, F m) = ∑ j ∈ range (Nat.log 2 M + 1), ∑ m ∈ slice S j, F m := by
  symm
  apply sum_fiberwise_of_maps_to
  intro m hm
  apply mem_range.mpr
  have less : m-1≤M := (Nat.sub_le m 1).trans (cap m hm)
  exact Nat.lt_succ_of_le (Nat.log_mono_right less)

def lo (L j : ℕ) := max L (2^j)
def hi (B j : ℕ) := min B (2*(2^j))

theorem interval_slice {L B : ℕ} (hl : 1≤L) (j : ℕ) :
    slice (Ioc L B) j = Ioc (lo L j) (hi B j) := by
  ext m
  constructor
  · intro hm
    have bounds := mem_Ioc.mp (mem_filter.mp hm).1
    have dy := slice_bounds hm (hl.trans_lt bounds.1)
    exact mem_Ioc.mpr ⟨max_lt bounds.1 dy.1, le_min bounds.2 dy.2⟩
  · intro hm
    obtain ⟨lower,upper⟩ := mem_Ioc.mp hm
    have le1 := (max_lt_iff.mp lower).1
    have le2 := (max_lt_iff.mp lower).2
    have hi1 := (le_min_iff.mp upper).1
    have hi2 := (le_min_iff.mp upper).2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨le1,hi1⟩,?_⟩
    have hp : 0 < m - 1 := by omega
    apply Nat.le_antisymm
    · by_contra! h
      have ex : 2^(j+1) ≤ 2^(Nat.log 2 (m-1)) := Nat.pow_le_pow_right (by decide) h
      have up := Nat.pow_log_le_self 2 hp.ne'
      rw [pow_succ,Nat.mul_comm _ 2] at ex
      omega
    · exact (Nat.le_log_iff_pow_le (by decide) hp.ne').mpr (by omega)

theorem rectangle_size (n L B j : ℕ) :
    hi B j * (n/(lo L j+1)) ≤ 2*n := by
  have cap : hi B j ≤ 2*(lo L j+1) :=
    (min_le_right ..).trans (Nat.mul_le_mul_left 2 ((le_max_right ..).trans (Nat.le_succ _)))
  calc
    _ ≤ (2*(lo L j+1))*(n/(lo L j+1)) := Nat.mul_le_mul_right _ cap
    _ = 2*((n/(lo L j+1))*(lo L j+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

end
end GoldbachB22ResonantDyads
end

section
open Finset MeasureTheory
namespace GoldbachB22ResonantGeometry
noncomputable section
open TypeTwoDiagonal GoldbachTransitionSquare

def nodes (B D : ℕ) := (centers D).filter fun c => B < c.1
def center (c : ℕ × ℕ) := (c.2:ℝ)/c.1
def radius (R : ℝ) (c : ℕ × ℕ) := R/(c.1:ℝ)
def cell (R : ℝ) (c : ℕ × ℕ) := Set.Icc (center c-radius R c) (center c+radius R c)

theorem mem_cell {c : ℕ×ℕ} (hc : 0<c.1) {R x : ℝ} :
    x ∈ cell R c ↔ offset c x ≤ R := by
  have hp : 0 < (c.1:ℝ) := by exact_mod_cast hc
  have iden : (c.1:ℝ)*x - c.2 = (x-center c)*c.1 := by unfold center; field_simp
  simp only [cell,Set.mem_Icc,offset,iden,abs_mul,abs_of_pos hp,←le_div_iff₀ hp,abs_le]
  unfold radius
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem wide_nodes (n H D : ℕ) {x : ℝ} :
    x ∈ wide n D H ↔ ∃ c ∈ centers D, x ∈ cell ((H:ℝ)/n) c := by
  have eqn (q : ℕ) : ((H:ℝ)/n)/q = H/((q:ℝ)*n) := by rw [div_div, mul_comm]
  constructor
  · rintro ⟨q,a,hq,hD,ha,hcop,hx⟩
    refine ⟨(q,a),center_mem hq hD ha hcop,?_⟩
    have h := abs_le.mp hx
    change (a:ℝ)/q - ((H:ℝ)/n)/q ≤ x ∧ x ≤ (a:ℝ)/q + ((H:ℝ)/n)/q
    rw [eqn]
    constructor <;> linarith [h.1,h.2]
  · rintro ⟨⟨q,a⟩,hc,hx⟩
    obtain ⟨hq,hD,ha,hcop⟩ := center_info hc
    refine ⟨q,a,hq,hD,ha,hcop,abs_le.mpr ?_⟩
    change (a:ℝ)/q - ((H:ℝ)/n)/q ≤ x ∧ x ≤ (a:ℝ)/q + ((H:ℝ)/n)/q at hx
    rw [eqn] at hx
    constructor <;> linarith [hx.1,hx.2]

theorem cell_disjoint {D : ℕ} {R : ℝ} (h0 : 0 ≤ R) (sep : 2*(D:ℝ)*R < 1)
    {c e : ℕ×ℕ} (hc : c ∈ centers D) (he : e ∈ centers D) (hne : c ≠ e) :
    Disjoint (cell R c) (cell R e) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (separated_center h0 sep hc he
    ((mem_cell (center_info hc).1).mp hx) ((mem_cell (center_info he).1).mp hy))

theorem shell_cells {n H B D : ℕ} (bd : B ≤ D)
    (sep : 2*(D:ℝ)*((H:ℝ)/n)<1) :
    wide n D H \ wide n B H = ⋃ c ∈ nodes B D, cell ((H:ℝ)/n) c := by
  ext x
  simp only [Set.mem_sdiff,Set.mem_iUnion,wide_nodes]
  constructor
  · rintro ⟨⟨c,hc,hx⟩,old⟩
    refine ⟨c,mem_filter.mpr ⟨hc,?_⟩,hx⟩
    by_contra! h
    obtain ⟨hp,_,hr,hcop⟩ := center_info hc
    exact old ⟨c,center_mem hp h hr hcop,hx⟩
  · rintro ⟨c,hc,hx⟩
    obtain ⟨hc,hgt⟩ := mem_filter.mp hc
    refine ⟨⟨c,hc,hx⟩,?_⟩
    rintro ⟨e,he,hy⟩
    obtain ⟨hp,hs,hr,hcop⟩ := center_info he
    have eqn := separated_center (by positivity) sep hc (center_mem hp (hs.trans bd) hr hcop)
      ((mem_cell (center_info hc).1).mp hx) ((mem_cell hp).mp hy)
    have den := congrArg Prod.fst eqn
    exact (not_lt_of_ge hs) (den ▸ hgt)

theorem cell_inside {B D : ℕ} (hb : 1≤B) {c : ℕ×ℕ} (hc : c∈nodes B D)
    {R : ℝ} (hR : R<1) : cell R c ⊆ Set.Ioc 0 1 := by
  obtain ⟨hc,gt⟩ := mem_filter.mp hc
  obtain ⟨hq,_,ha,hcop⟩ := center_info hc
  have q : 1<c.1 := hb.trans_lt gt
  have pos : 1 ≤ c.2 := by
    by_contra! bad
    have zero : c.2=0 := by omega
    simp [zero] at hcop
    omega
  have upper : c.2+1≤c.1 := by
    by_contra! bad
    have eqn : c.2=c.1 := by omega
    simp [eqn] at hcop
    omega
  have qp : 0<(c.1:ℝ) := by exact_mod_cast hq
  intro x hx
  have near := (mem_cell (by omega)).mp hx
  change |(c.1:ℝ)*x-c.2|≤R at near
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have lower : 0 < (c.1:ℝ)*x := by
    have one : (1:ℝ) ≤ c.2 := by exact_mod_cast pos
    linarith
  have higher : (c.1:ℝ)*x ≤ (c.1:ℝ)*1 := by
    have : (c.2:ℝ)+1 ≤ c.1 := by exact_mod_cast upper
    linarith
  exact ⟨pos_of_mul_pos_right lower qp.le,(mul_le_mul_iff_right₀ qp).mp higher⟩

theorem shell_integral {n H B D : ℕ} (hb : 1≤B) (bd : B≤D) (size : (H:ℝ)/n<1)
    (sep : 2*(D:ℝ)*((H:ℝ)/n)<1) (F : ℝ→ℂ) (hF : Continuous F) :
    (∫ t in (0:ℝ)..1, (wide n D H \ wide n B H).indicator F t) =
    ∑ c ∈ nodes B D, ∫ β in -radius ((H:ℝ)/n) c..radius ((H:ℝ)/n) c, F (β+center c) := by
  let R := (H:ℝ)/n
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hm : MeasurableSet (wide n D H \ wide n B H) := (wide_measurable ..).diff (wide_measurable ..)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hm, shell_cells bd sep]
  have sub : (⋃ c ∈ nodes B D, cell R c) ⊆ Set.Ioc 0 1 := by
    intro x hx
    obtain ⟨c,hm,hx⟩ := Set.mem_iUnion₂.mp hx
    exact cell_inside hb hm size hx
  rw [Set.inter_eq_right.mpr sub, integral_biUnion_finset]
  · apply sum_congr rfl
    intro c hc
    have rc : 0 ≤ radius R c := div_nonneg hr (Nat.cast_nonneg _)
    rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith : -radius R c + center c ≤ radius R c + center c)]
    rw [← integral_Icc_eq_integral_Ioc]
    simp only [cell, sub_eq_add_neg, add_comm]
  · exact fun _ _ => measurableSet_Icc
  · intro c hc e he hne
    exact cell_disjoint hr sep (mem_filter.mp hc).1 (mem_filter.mp he).1 hne
  · exact fun _ _ => hF.continuousOn.integrableOn_Icc

end
end GoldbachB22ResonantGeometry
end

section
open Finset MeasureTheory
namespace GoldbachB22ResonantIntegration
noncomputable section

theorem moving_width_sum {ι : Type*} (S : Finset ι) (r : ι→ℝ) {R C : ℝ} (Rp : 0≤R)
    (hr : ∀ i∈S, 0≤r i ∧ r i≤R) (F : ι→ℝ→ℂ) (hc : ∀ i∈S, Continuous (F i))
    (mass : ∀ β ∈ Set.Icc (-R) R, (∑ i∈S, ‖F i β‖) ≤ C) :
    (∑ i∈S, ‖∫ β in -r i..r i, F i β‖) ≤ 2*R*C := by
  calc
    _ ≤ ∑ i∈S, ∫ β in -R..R, ‖F i β‖ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,up⟩ := hr i hi
      apply (intervalIntegral.norm_integral_le_integral_norm (neg_le_self p)).trans
      exact intervalIntegral.integral_mono_interval (neg_le_neg up) (neg_le_self p) up
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ((hc i hi).norm.intervalIntegrable _ _)
    _ = ∫ β in -R..R, ∑ i∈S, ‖F i β‖ := (intervalIntegral.integral_finsetSum
      (fun i hi => (hc i hi).norm.intervalIntegrable _ _)).symm
    _ ≤ ∫ _ in -R..R, C := intervalIntegral.integral_mono_on (neg_le_self Rp)
      ((continuous_finsetSum _ (fun i hi => (hc i hi).norm)).intervalIntegrable _ _)
      intervalIntegrable_const mass
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

def row {ι : Type*} (S : Finset ι) (w x y : ι→ℂ) : ℂ := ∑ i∈S,w i*x i*y i

theorem row_int {ι : Type*} (S : Finset ι) (w y : ι→ℂ) (x : ι→ℝ→ℂ)
    (hx : ∀ i∈S, Continuous (x i)) :
    row S w (fun i => ∫ t in (0:ℝ)..1,x i t) y =
      ∫ t in (0:ℝ)..1, row S w (fun i => x i t) y := by
  unfold row
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  · exact fun i hi => ((continuous_const.mul (hx i hi)).mul continuous_const).intervalIntegrable _ _

private theorem norm_sum_integrals {ι : Type*} (Q : Finset ι) (F : ι→ℝ→ℂ) (w : ℝ→ℝ)
    (hc : ∀ i∈Q, Continuous (F i)) (hw : Continuous w) {C : ℝ}
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i∈Q, ‖F i t‖) ≤ C*w t) :
    (∑ i∈Q, ‖∫ t in (0:ℝ)..1, F i t‖) ≤ C*(∫ t in (0:ℝ)..1, w t) := by
  calc
    _ ≤ ∑ i∈Q, ∫ t in (0:ℝ)..1, ‖F i t‖ :=
      sum_le_sum fun _ _ => intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ t in (0:ℝ)..1, ∑ i∈Q, ‖F i t‖ := (intervalIntegral.integral_finsetSum
      (fun i hi => (hc i hi).norm.intervalIntegrable _ _)).symm
    _ ≤ ∫ t in (0:ℝ)..1, C*w t := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_finsetSum _ (fun i hi => (hc i hi).norm)).intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _) bound
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem weight_both {ι : Type*} {κ : ι→Type*} (Q : Finset ι) (S : (q : ι)→Finset (κ q))
    (w : (q : ι)→κ q→ℂ) (x y : (q : ι)→κ q→ℝ→ℂ) (W V : ℝ→ℝ)
    (hx : ∀ q∈Q, ∀ i∈S q, Continuous (x q i)) (hy : ∀ q∈Q, ∀ i∈S q, Continuous (y q i))
    (hW : Continuous W) (hV : Continuous V) (C : ℝ)
    (point : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      (∑ q∈Q, ‖row (S q) (w q) (fun i => x q i t) (fun i => y q i u)‖) ≤ C*V u*W t) :
    (∑ q∈Q, ‖row (S q) (w q) (fun i => ∫ t in (0:ℝ)..1, x q i t)
      (fun i => ∫ u in (0:ℝ)..1, y q i u)‖) ≤ C*(∫ t in (0:ℝ)..1,W t)*(∫ u in (0:ℝ)..1,V u) := by
  let X (q : ι) (i : κ q) := ∫ t in (0:ℝ)..1, x q i t
  have mid (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
      (∑ q∈Q, ‖row (S q) (w q) (X q) (fun i => y q i u)‖) ≤ (C*(∫ t in (0:ℝ)..1,W t))*V u := by
    have iden (q : ι) (hq : q∈Q) := row_int (S q) (w q) (fun i => y q i u) (x q) (hx q hq)
    change (∑ q∈Q, ‖row (S q) (w q) (fun i => ∫ t in (0:ℝ)..1,x q i t) _‖) ≤ _
    refine (sum_congr rfl (fun q hq => congrArg norm (iden q hq))).trans_le ?_
    refine (norm_sum_integrals Q _ W (fun q hq => continuous_finsetSum _ (fun i hi =>
      (continuous_const.mul (hx q hq i hi)).mul continuous_const)) hW
      (fun t ht => point t ht u hu)).trans_eq ?_
    ring
  have iden (q : ι) (hq : q∈Q) :
      row (S q) (w q) (X q) (fun i => ∫ u in (0:ℝ)..1,y q i u) =
      ∫ u in (0:ℝ)..1,row (S q) (w q) (X q) (fun i => y q i u) := by
    unfold row
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm
    · exact fun i hi => (continuous_const.mul (hy q hq i hi)).intervalIntegrable _ _
  refine (sum_congr rfl (fun q hq => congrArg norm (iden q hq))).trans_le ?_
  exact norm_sum_integrals Q _ V (fun q hq => continuous_finsetSum _ (fun i hi =>
    continuous_const.mul (hy q hq i hi))) hV mid

end
end GoldbachB22ResonantIntegration
end

section
namespace GoldbachB22ResonantBudget
noncomputable section

/-- t represents the seventy-second root of the target; L contains the logarithmic factors. -/
theorem smaller_gcd {t L H Q A P d : ℝ} (t1 : 1≤t) (l1 : 1≤L)
    (small : 0≤H) (height : H≤t^24*L) (qpos : 0<Q)
    (q1 : t^24≤2*Q) (q2 : Q≤t^24*L)
    (a0 : 0≤A) (a1 : A≤t^24) (p0 : 0≤P) (p1 : P≤2*t^54)
    (product : A*P≤2*t^72) (d1 : 1≤d) (d2 : d≤t^22) :
    H/(t^72*Real.sqrt (Q*d)) * (A*(1+A*d/Q)*(P+Q^2)*P) ≤
      40*L^3*t^71 := by
  have t0 := zero_lt_one.trans_le t1
  have l0 := zero_lt_one.trans_le l1
  have d0 := zero_lt_one.trans_le d1
  have rootq := Real.sqrt_pos.mpr qpos
  have rootd := Real.sqrt_pos.mpr d0
  have lowroot : t^12 ≤ 2*Real.sqrt Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt qpos.le, ←pow_mul]
    norm_num
    linarith
  have highroot : Real.sqrt d ≤ t^11 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt d0.le, ←pow_mul]; exact d2
  have oneroot : 1≤Real.sqrt d := by simpa using Real.sqrt_le_sqrt d1
  have first : H*(P+Q^2) ≤ 3*L^3*t^78 := by
    have qp := pow_le_pow_left₀ qpos.le q2 2
    rw [mul_pow,←pow_mul] at qp
    have pp : P+Q^2 ≤ 3*t^54*L^2 := by
      have t48 : t^(24*2) ≤ t^54 := pow_le_pow_right₀ t1 (by decide)
      have ltwo : 1≤L^2 := one_le_pow₀ l1
      nlinarith only [p1,qp,mul_le_mul_of_nonneg_right t48 (sq_nonneg L),
        mul_le_mul_of_nonneg_left ltwo (pow_nonneg t0.le 54)]
    calc
      _ ≤ (t^24*L)*(3*t^54*L^2) := mul_le_mul height pp (by positivity) (by positivity)
      _ = _ := by ring
  have term1 : H/(Real.sqrt Q*Real.sqrt d)*(P+Q^2) ≤ 6*L^3*t^66 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos rootq rootd)]
    calc
      _ ≤ 3*L^3*t^78 := first
      _ = (3*L^3*t^66)*t^12 := by ring
      _ ≤ (3*L^3*t^66)*(2*Real.sqrt Q) := by gcongr
      _ ≤ _ := by
        have extra := mul_le_mul_of_nonneg_left oneroot (show 0≤6*L^3*t^66*Real.sqrt Q by positivity)
        nlinarith only [extra]
  have inner : A*(P+Q^2) ≤ 3*L^2*t^72 := by
    have qq := pow_le_pow_left₀ qpos.le q2 2
    have prod : A*Q^2 ≤ t^24*(t^24*L)^2 := mul_le_mul a1 qq (sq_nonneg _) (by positivity)
    have ltwo := one_le_pow₀ l1 (n:=2)
    nlinarith only [product,prod,mul_le_mul_of_nonneg_right ltwo (pow_nonneg t0.le 72)]
  have term2 : H/(Real.sqrt Q*Real.sqrt d)*(A*d/Q)*(P+Q^2) ≤ 12*L^3*t^71 := by
    have den : t^36 ≤ 4*(Q*Real.sqrt Q) := by
      calc
        _ = t^24*t^12 := by ring
        _ ≤ (2*Q)*(2*Real.sqrt Q) := mul_le_mul q1 lowroot (by positivity) (by positivity)
        _ = _ := by ring
    have num : H*(A*(P+Q^2))*Real.sqrt d ≤ 3*L^3*t^107 := by
      calc
        _ ≤ (t^24*L)*(3*L^2*t^72)*t^11 := by gcongr
        _ = _ := by ring
    have reduced : H*(A*(P+Q^2))*Real.sqrt d/(Q*Real.sqrt Q) ≤ 12*L^3*t^71 := by
      rw [div_le_iff₀ (mul_pos qpos rootq)]
      calc
        _ ≤ _ := num
        _ = 3*L^3*t^71*t^36 := by ring
        _ ≤ 3*L^3*t^71*(4*(Q*Real.sqrt Q)) := by gcongr
        _ = _ := by ring
    convert reduced using 1
    field_simp [ne_of_gt qpos,ne_of_gt rootq,ne_of_gt rootd]
    ring_nf
    rw [Real.sq_sqrt d0.le]
  have main : H/(Real.sqrt Q*Real.sqrt d)*((1+A*d/Q)*(P+Q^2)) ≤ 18*L^3*t^71 := by
    have step : t^66≤t^71 := pow_le_pow_right₀ t1 (by decide)
    nlinarith only [term1,term2,mul_le_mul_of_nonneg_left step (show 0≤6*L^3 by positivity)]
  rw [Real.sqrt_mul qpos.le]
  calc
    _ = (A*P/t^72)*(H/(Real.sqrt Q*Real.sqrt d)*((1+A*d/Q)*(P+Q^2))) := by ring
    _ ≤ 2*(18*L^3*t^71) := by
      apply mul_le_mul ((div_le_iff₀ (by positivity)).mpr product) main (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [show 0≤L^3*t^71 by positivity]

theorem larger_gcd {t L Q d : ℝ} (t1 : 1≤t) (l1 : 1≤L)
    (q2 : Q≤t^24*L) (large : t^22≤d) :
    (2*Q/d)*t^69 ≤ 2*L*t^71 := by
  have tp := zero_lt_one.trans_le t1
  rw [div_mul_eq_mul_div,div_le_iff₀ ((pow_pos tp 22).trans_le large)]
  calc
    _ ≤ 2*(t^24*L)*t^69 := by gcongr
    _ = 2*L*t^71*t^22 := by ring
    _ ≤ _ := by gcongr

end
end GoldbachB22ResonantBudget
end

section
namespace GoldbachB22ResonantLong
open Finset
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
open B13NondividingResidueReductionProof.DyadicMixedB4DualCharacter
noncomputable section

theorem dual_interval_shift {s : ℕ} [NeZero s] (M : ℤ) (P : ℕ)
    (K : Finset (DirichletCharacter ℂ s)) (c : DirichletCharacter ℂ s → ℂ) :
    (∑ p ∈ Ioc M (M+(P:ℤ)), ‖∑ χ ∈ K, c χ * χ (p:ZMod s)‖^2) ≤
      ((P:ℝ)+s)*∑ χ ∈ K, ‖c χ‖^2 := by
  classical
  let F (z : ZMod s) : ℝ := ‖∑ χ ∈ K, c χ * χ z‖^2
  let k : ZMod s := (M:ZMod s) + 1
  have shift : (∑ z : ZMod s, F (k+z)) = ∑ z : ZMod s, F z :=
    Equiv.sum_comp (Equiv.addLeft k) F
  have size : ((P/s+1:ℕ):ℝ)*(s.totient:ℝ) ≤ (P:ℝ)+s := by
    exact_mod_cast (show (P/s+1)*s.totient ≤ P+s from calc
      _ ≤ (P/s+1)*s := Nat.mul_le_mul_left _ (Nat.totient_le s)
      _ = P/s*s+s := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self P s) s)
  change (∑ p ∈ Ioc M (M+(P:ℤ)), F (p:ZMod s)) ≤ _
  rw [sum_int_Ioc_eq_sum_range]
  have cv (u : ℕ) : ((M+(u:ℤ)+1:ℤ):ZMod s) = k+(u:ZMod s) := by
    dsimp [k]
    push_cast
    ring
  simp_rw [cv]
  refine (sum_natCast_le_cover P (fun z : ZMod s => F (k+z)) (fun z => sq_nonneg _)).trans ?_
  rw [shift, show (∑ z : ZMod s, F z) = _ from dual_parseval K c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right size (sum_nonneg fun i _ => sq_nonneg _)

theorem one_modulus {s : ℕ} [NeZero s] (M : ℤ) (P : ℕ)
    (a : ℤ → ℂ) (K : Finset (DirichletCharacter ℂ s)) :
    (∑ χ ∈ K, ‖intervalCharacterSum a M P s χ‖^2) ≤
      ((P:ℝ)+s) * ∑ p ∈ Ioc M (M+(P:ℤ)), ‖a p‖^2 := by
  classical
  let I := Ioc M (M+(P:ℤ))
  let B := intervalCharacterSum a M P s
  let E := ∑ χ ∈ K, ‖B χ‖^2
  let T (p : ℤ) : ℂ := ∑ χ ∈ K, star (B χ) * χ (p:ZMod s)
  let W := ∑ p ∈ I, ‖a p‖^2
  have eqn : (E:ℂ) = ∑ p ∈ I, a p * T p := by
    dsimp only [E,T]
    push_cast
    simp_rw [← Complex.mul_conj']
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    change (B χ) * star (B χ) = _
    unfold B intervalCharacterSum
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    ring
  have Epos : 0 ≤ E := sum_nonneg fun χ _ => sq_nonneg _
  have step : E ≤ ∑ p ∈ I, ‖a p‖*‖T p‖ := by
    have h := congrArg norm eqn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Epos] at h
    exact h.trans_le ((norm_sum_le ..).trans_eq (sum_congr rfl fun _ _ => norm_mul ..))
  have cs := sum_mul_sq_le_sq_mul_sq I (fun p => ‖a p‖) (fun p => ‖T p‖)
  have dual : (∑ p ∈ I, ‖T p‖^2) ≤ ((P:ℝ)+s)*E := by
    simpa only [I, T, E, norm_star] using dual_interval_shift M P K (fun χ => star (B χ))
  change E ≤ ((P:ℝ)+s)*W
  have sq : E*E ≤ W*(((P:ℝ)+s)*E) := by
    rw [← sq]
    exact ((pow_le_pow_left₀ Epos step 2).trans cs).trans
      (mul_le_mul_of_nonneg_left dual (sum_nonneg fun p _ => sq_nonneg _))
  by_cases hz : E=0
  · rw [hz]; exact mul_nonneg (by positivity) (sum_nonneg fun p _ => sq_nonneg _)
  · have hp := lt_of_le_of_ne Epos (Ne.symm hz)
    exact (le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using sq) hp)

theorem short_gauss_budget {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s)
    (a : ℂ) (U : ℝ) (ha : ‖a‖ ≤ U * Real.sqrt χ.conductor) :
    (χ.conductor:ℝ)*‖a‖^2 ≤ U^2*(s:ℝ)^2 := by
  have fin : χ.conductor ≤ s := Nat.le_of_dvd (NeZero.pos s) χ.conductor_dvd_level
  have a2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at a2
  calc
    _ ≤ (χ.conductor:ℝ)*(U^2*(χ.conductor:ℝ)) :=
      mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
    _ = U^2*(χ.conductor:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast fin) 2) (sq_nonneg _)

theorem weighted_layer {s : ℕ} [NeZero s] (M : ℤ) (P : ℕ) (a : ℤ → ℂ)
    (K : Finset (DirichletCharacter ℂ s)) (A : DirichletCharacter ℂ s → ℂ) (U : ℝ)
    (short : ∀ χ ∈ K, (χ.conductor:ℝ) * ‖A χ‖^2 ≤ U^2 * (s:ℝ)^2) :
    (∑ χ ∈ K, ‖GoldbachB22CoprimeCharacter.modeCoeff χ * A χ *
      intervalCharacterSum a M P s χ‖^2) ≤
    ((U^2 * (s:ℝ)^2)/(s.totient:ℝ)^2) *
      (((P:ℝ)+s) * ∑ p ∈ Ioc M (M+(P:ℤ)), ‖a p‖^2) := by
  have φ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  let B := intervalCharacterSum a M P s
  have per (χ : DirichletCharacter ℂ s) (hχ : χ∈K) :
      ‖GoldbachB22CoprimeCharacter.modeCoeff χ * A χ * B χ‖^2 ≤
      (U^2 * (s:ℝ)^2 / (s.totient:ℝ)^2) * ‖B χ‖^2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have gauss := pow_le_pow_left₀ (norm_nonneg _) (GoldbachB22CoprimeCharacter.norm_modeCoeff_le χ) 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at gauss
    exact (mul_le_mul_of_nonneg_right gauss (sq_nonneg _)).trans (by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (short χ hχ) (sq_nonneg _))
  exact (sum_le_sum per).trans ((mul_sum ..).symm.trans_le
    (mul_le_mul_of_nonneg_left (one_modulus M P a K) (by positivity)))

end
end GoldbachB22ResonantLong
end

section
namespace GoldbachB22ResonantDivisor
open Finset
open OAI.LargePrimeGaps
noncomputable section

theorem gauss_all_frequencies {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s)
    (u : ZMod s) :
    Real.sqrt χ.conductor * ‖gaussSum χ (ZMod.stdAddChar.mulShift u)‖ ≤
      (s : ℝ) * s.divisors.card := by
  let k := u.val+s
  have hp : 0 < k := Nat.add_pos_right _ (NeZero.pos s)
  let S := k.divisors.filter (fun t => χ.conductor*t ∣ s)
  have hb := B13NondividingResidueReductionProof.DyadicMixedB4CharacterFactorBound.norm_dirichlet_gauss_induced
    (dvd_refl s) χ k hp
  have hk : (k : ZMod s) = u := by simp [k]
  rw [DirichletCharacter.changeLevel_self, hk] at hb
  have sub : S ⊆ s.divisors := by
    intro t ht
    apply Nat.mem_divisors.mpr
    exact ⟨(dvd_mul_left t χ.conductor).trans (mem_filter.mp ht).2,NeZero.ne s⟩
  calc
    _ ≤ Real.sqrt χ.conductor * (Real.sqrt χ.conductor * ∑ t ∈ S, (t:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = ∑ t ∈ S, (χ.conductor:ℝ)*t := by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_sum]
    _ ≤ ∑ _t ∈ S, (s:ℝ) := sum_le_sum fun t ht => by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos s) (mem_filter.mp ht).2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) (Nat.cast_nonneg _)

def discreteTwist {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) (h x : ZMod s) : ℂ :=
  ZMod.stdAddChar (h*x)*χ x

theorem dft_discreteTwist {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) (h m : ZMod s) :
    ZMod.dft (discreteTwist χ h) m = gaussSum χ (ZMod.stdAddChar.mulShift (h-m)) := by
  unfold discreteTwist gaussSum
  rw [ZMod.dft_apply]
  refine sum_congr rfl fun x _ => ?_
  simp only [smul_eq_mul,AddChar.mulShift_apply]
  rw [show (h-m)*x=h*x+ -(x*m) by ring, AddChar.map_add_eq_mul]
  ring

theorem kernel_sum_bound {s : ℕ} [NeZero s] (N : ℕ) (hN : N ≤ s) :
    (∑ m : ZMod s, ‖∑ j ∈ range N, ZMod.stdAddChar (m*(j:ZMod s))‖)
    ≤ (s:ℝ)*(1+(harmonic s:ℝ)) := by
  let θ : ZMod s→ℝ := fun x => (x.val:ℝ)/s
  have sep := exponential_kernel_offdiagonal_bound univ θ (NeZero.pos s)
    (fun i _ j _ hij m => residue_frequency_separation hij m) N (mem_univ (0:ZMod s))
  have convert (m : ZMod s) : (∑ j ∈ range N, ZMod.stdAddChar (m*(j:ZMod s))) =
      ∑ j ∈ range N, bvExp ((j:ℝ) * (θ m - θ 0)) := by
    simp only [θ,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero]
    rw [← modularFourierSum_one]
    unfold modularFourierSum
    simp only [one_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ZMod.stdAddChar (m*(j:ZMod s))) N]
    simp only [mul_comm m]
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod s))]
  simp_rw [convert]
  simp only [sub_self,mul_zero,bvExp,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    sum_const,card_range,nsmul_eq_mul,mul_one,Complex.norm_natCast] at *
  have cast : (N:ℝ) ≤ s := by exact_mod_cast hN
  linarith

def gaussBudget (s : ℕ) := (s:ℝ)*(s.divisors.card:ℝ)*(1+(harmonic s:ℝ))

theorem lattice_interval {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) (h : ZMod s)
    (N : ℕ) (hN : N ≤ s) :
    Real.sqrt χ.conductor * ‖∑ j ∈ range N, discreteTwist χ h (j:ZMod s)‖ ≤ gaussBudget s := by
  let F := discreteTwist χ h
  let D := ZMod.dft F
  have inv (x : ZMod s) : F x = (s:ℂ)⁻¹ * ∑ m : ZMod s, ZMod.stdAddChar (m*x)*D m := by
    have v := congrFun (ZMod.dft.symm_apply_apply F) x
    simpa only [ZMod.invDFT_apply,smul_eq_mul,D] using v.symm
  let K (m : ZMod s) := ∑ j ∈ range N, ZMod.stdAddChar (m*(j:ZMod s))
  have expr : (∑ j ∈ range N, F (j:ZMod s)) = (s:ℂ)⁻¹ * ∑ m : ZMod s, K m*D m := by
    simp_rw [inv, ← mul_sum]
    rw [sum_comm]
    simp [K,sum_mul]
  change Real.sqrt χ.conductor * ‖∑ j ∈ range N, F (j:ZMod s)‖ ≤ _
  rw [expr,norm_mul,norm_inv,Complex.norm_natCast,← mul_assoc,mul_comm (Real.sqrt _),mul_assoc]
  have sp : 0 < (s:ℝ) := by exact_mod_cast (NeZero.pos s)
  have hn (m : ZMod s) : Real.sqrt χ.conductor * ‖D m‖ ≤ (s:ℝ)*s.divisors.card := by
    change _ * ‖ZMod.dft (discreteTwist χ h) m‖ ≤ _
    rw [dft_discreteTwist]
    exact gauss_all_frequencies χ _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.sqrt_nonneg _)) (inv_nonneg.mpr sp.le))
  rw [mul_sum]
  calc
    _ ≤ (s:ℝ)⁻¹ * ∑ m : ZMod s, ‖K m‖ * ((s:ℝ)*s.divisors.card) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr sp.le)
      apply sum_le_sum
      intro m _
      rw [norm_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hn m) (norm_nonneg _)
    _ = (s:ℝ)⁻¹ * ((∑ m : ZMod s, ‖K m‖) * ((s:ℝ)*s.divisors.card)) := by rw [sum_mul]
    _ ≤ (s:ℝ)⁻¹ * ((s*(1+(harmonic s:ℝ))) * ((s:ℝ)*s.divisors.card)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr sp.le)
      exact mul_le_mul_of_nonneg_right (kernel_sum_bound N hN) (by positivity)
    _ = _ := by unfold gaussBudget; field_simp

private theorem sqrt_cond_pos {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) :
    0 < Real.sqrt (χ.conductor:ℝ) := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.pos_of_ne_zero (fun h => NeZero.ne s
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp h))

theorem grid_character {s : ℕ} [NeZero s] (k : ℤ) (j : ℕ) :
    ZMod.stdAddChar ((k:ZMod s)*(j:ZMod s)) = bvExp ((j:ℝ)*((k:ℝ)/s)) := by
  have h := ZMod.stdAddChar_coe (N:=s) (k*(j:ℤ))
  simp only [Int.cast_mul,Int.cast_natCast] at h
  rw [h]
  unfold bvExp
  push_cast
  congr 1
  ring

theorem hybrid_initial {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) (t : ℝ)
    (N : ℕ) (hN : N ≤ s) :
    ‖∑ j ∈ range N, bvExp ((j:ℝ)*t)*χ (j:ZMod s)‖ ≤
      (gaussBudget s / Real.sqrt χ.conductor)*(1+2*Real.pi) := by
  let k : ℤ := ⌊(s:ℝ)*t⌋
  let δ := t-(k:ℝ)/s
  have sp : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  have hp := sqrt_cond_pos χ
  have lo : (k:ℝ) ≤ s*t := Int.floor_le _
  have hi : (s:ℝ)*t < (k:ℝ)+1 := Int.lt_floor_add_one _
  have δ0 : 0 ≤ δ := sub_nonneg.mpr ((div_le_iff₀ sp).mpr (by linarith))
  have ds : δ*(s:ℝ) ≤ 1 := by
    dsimp [δ]
    rw [sub_mul,div_mul_cancel₀ _ sp.ne']
    linarith
  have major (i : ℕ) (h : i ≤ s) :
      ‖∑ j ∈ range i, discreteTwist χ (k:ZMod s) (j:ZMod s)‖ ≤
      gaussBudget s / Real.sqrt χ.conductor :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact lattice_interval χ _ i h)
  have B0 : 0 ≤ gaussBudget s / Real.sqrt χ.conductor := (norm_nonneg _).trans (major 0 (Nat.zero_le _))
  cases N with
  | zero => exact (by simpa using mul_nonneg B0 (show 0 ≤ 1+2*Real.pi by positivity))
  | succ m =>
    let a (j : ℕ) := discreteTwist χ (k:ZMod s) (j:ZMod s)
    let b (j : ℕ) := bvExp ((j:ℝ)*δ)
    have step (j : ℕ) : ‖b (j+1)-b j‖ ≤ 2*Real.pi*δ := by
      have d : (((j+1:ℕ):ℝ)*δ) = (j:ℝ)*δ+δ := by push_cast; ring
      have hx := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*δ)
      change ‖bvExp (_*δ) - bvExp ((j:ℝ)*δ)‖ ≤ _
      rw [d,bvExp_add,← mul_sub_one,norm_mul,norm_bvExp,one_mul]
      exact hx.trans_eq (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)])
    have h := OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
      a b m (gaussBudget s / Real.sqrt χ.conductor) (fun i hi => major i (hi.trans hN))
    have eqn (j : ℕ) : bvExp ((j:ℝ)*t)*χ (j:ZMod s) = b j * a j := by
      dsimp only [a,b,discreteTwist]
      rw [grid_character,← mul_assoc,←bvExp_add]
      congr 2
      dsimp [δ]
      ring
    simp_rw [eqn]
    apply h.trans (mul_le_mul_of_nonneg_left _ B0)
    change ‖bvExp ((m:ℝ)*δ)‖ + _ ≤ _
    rw [norm_bvExp]
    apply add_le_add_right
    calc
      _ ≤ ∑ _j ∈ range m, 2*Real.pi*δ := sum_le_sum fun j _ => step j
      _ = (2*Real.pi)*((m:ℝ)*δ) := by simp; ring
      _ ≤ _ := by
        have mn : (m:ℝ) ≤ s := by exact_mod_cast (Nat.le_trans (Nat.le_succ _) hN)
        have md : (m:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right mn δ0).trans (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left md (by positivity : 0 ≤ 2*Real.pi)

theorem hybrid_interval {s : ℕ} [NeZero s] (χ : DirichletCharacter ℂ s) (t : ℝ)
    (L R : ℕ) (hR : R < s) :
    ‖∑ j ∈ Ioc L R, bvExp ((j:ℝ)*t)*χ (j:ZMod s)‖ ≤
      2*((gaussBudget s / Real.sqrt χ.conductor)*(1+2*Real.pi)) := by
  have nonneg := (norm_nonneg _).trans (hybrid_initial χ t 0 (Nat.zero_le _))
  by_cases h : L ≤ R
  · have I : Ioc L R = Ico (L+1) (R+1) := by ext j; simp
    rw [I,sum_Ico_eq_sub _ (by omega)]
    refine (norm_sub_le ..).trans ?_
    linarith [hybrid_initial χ t (L+1) (by omega),hybrid_initial χ t (R+1) (by omega)]
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty,norm_zero]
    linarith

def hybridTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (m : ℕ) : ℂ :=
  bvExp ((m:ℝ)*t) * χ (m:ZMod q)

theorem multiple_interval_sum {q k : ℕ} (χ : DirichletCharacter ℂ q) (hk : 0 < k)
    (t : ℝ) (L R : ℕ) :
    (∑ m ∈ (Ioc L R).filter (fun m => k ∣ m), hybridTerm χ t m) =
      χ (k : ZMod q) * ∑ j ∈ Ioc (L/k) (R/k), hybridTerm χ (k*t) j := by
  classical
  have bounds (j : ℕ) : (L/k < j ∧ j ≤ R/k) ↔ (L < k*j ∧ k*j ≤ R) := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.le_div_iff_mul_le hk, Nat.mul_comm k j]
  have indices : (Ioc L R).filter (fun m => k ∣ m) =
      (Ioc (L/k) (R/k)).image (fun j => k*j) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨hLR, j, rfl⟩
      exact ⟨j,(bounds j).mpr hLR,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(bounds j).mp hj,dvd_mul_right k j⟩
  rw [indices, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h), mul_sum]
  apply sum_congr rfl
  intro j _
  unfold hybridTerm
  simp only [Nat.cast_mul, map_mul]
  rw [show ((k:ℝ)*j)*t=(j:ℝ)*(k*t) by ring]
  ring

theorem divisor_interval_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (g L R : ℕ) (hR : R < q)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℂ)
    {P : ℝ} (hP : ∀ u : ℝ, ∀ x y : ℕ, y < q → ‖∑ j ∈ Ioc x y, hybridTerm χ u j‖ ≤ P) :
    ‖∑ m ∈ Ioc L R, (∑ d ∈ D.filter (fun d => d ∣ g*m), w d) * hybridTerm χ t m‖ ≤
      (∑ d ∈ D, ‖w d‖) * P := by
  classical
  have expand (m d : ℕ) : (if d ∣ g*m then w d else 0) * hybridTerm χ t m =
      if d ∣ g*m then w d * hybridTerm χ t m else 0 := by split <;> simp_all
  simp_rw [sum_filter, sum_mul, expand]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  let k := d / d.gcd g
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (hD d hd) (Nat.gcd_dvd_left d g))
    (Nat.gcd_pos_of_pos_left g (hD d hd))
  have test (m : ℕ) : d ∣ g*m ↔ k ∣ m := GoldbachB22ShortCharacter.cancel_divisor g m (hD d hd)
  simp_rw [test]
  rw [← sum_filter, ← mul_sum, multiple_interval_sum χ hk t, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ 1 * ‖∑ j ∈ Ioc (L/k) (R/k), hybridTerm χ (k*t) j‖ :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hP (k*t) (L/k) (R/k) ((Nat.div_le_self ..).trans_lt hR)

theorem truncated_moebius_interval_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (g U L R : ℕ) (hR : R < q) (hsize : ∀ m ∈ Ioc L R, 1 < g*m)
    {P : ℝ} (hP : ∀ u : ℝ, ∀ x y : ℕ, y < q → ‖∑ j ∈ Ioc x y, hybridTerm χ u j‖ ≤ P) :
    ‖∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * hybridTerm χ t m‖ ≤ U * P := by
  classical
  let w (d : ℕ) : ℂ := (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)
  have trunc (m : ℕ) (hm : m ∈ Ioc L R) :
      ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) =
        -∑ d ∈ (Icc 1 U).filter (fun d => d ∣ g*m), w d := by
    have hp := hsize m hm
    have hn : g*m ≠ 0 := by omega
    have indices : (g*m).divisors.filter (fun d => d ≤ U) =
        (Icc 1 U).filter (fun d => d ∣ g*m) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd,_⟩,hU⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hU⟩,hd⟩
      · rintro ⟨⟨_,hU⟩,hd⟩
        exact ⟨⟨hd,hn⟩,hU⟩
    have h := Conjectures.Goldbach.Type2CornerMoebiusTruncation (g*m) U hp
    dsimp only at h
    rw [h, indices, Complex.ofReal_neg, Complex.ofReal_sum]
  have replace : (∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * hybridTerm χ t m) =
      -(∑ m ∈ Ioc L R, (∑ d ∈ (Icc 1 U).filter (fun d => d ∣ g*m), w d) *
        hybridTerm χ t m) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m hm => by rw [trunc m hm, neg_mul]
  have hnorm (d : ℕ) : ‖w d‖ ≤ 1 := by
    dsimp only [w]
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have coef : (∑ d ∈ Icc 1 U, ‖w d‖) ≤ U := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 U, (1 : ℝ) := sum_le_sum fun d _ => hnorm d
      _ = _ := by simp
  have nonneg : 0 ≤ P := (norm_nonneg _).trans (hP 0 0 0 ((Nat.zero_le R).trans_lt hR))
  rw [replace,norm_neg]
  exact (divisor_interval_bound χ t g L R hR (Icc 1 U) (fun d hd => (mem_Icc.mp hd).1)
    w hP).trans (mul_le_mul_of_nonneg_right coef nonneg)


theorem moebius_hybrid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (g U L R : ℕ) (hR : R < q) (hsize : ∀ m ∈ Ioc L R, 1 < g*m) :
    Real.sqrt χ.conductor * ‖∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * hybridTerm χ t m‖ ≤
      (U:ℝ)*2*gaussBudget q*(1+2*Real.pi) := by
  have H := truncated_moebius_interval_bound χ t g U L R hR hsize (hybrid_interval χ)
  apply (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans_eq
  field_simp [(sqrt_cond_pos χ).ne']

end
end GoldbachB22ResonantDivisor
end

section
namespace GoldbachB22ResonantDivisor
open Finset GoldbachB22CoprimeCharacter
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
noncomputable section

local instance unitFintype (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem lifted_second_moment {q s : ℕ} [NeZero q] [NeZero s] (hs : s ∣ q)
    (K : Finset (DirichletCharacter ℂ s)) (w : DirichletCharacter ℂ s → ℂ) :
    (∑ u : (ZMod q)ˣ, ‖modeMixture hs K w u‖^2) ≤
      (q.totient:ℝ) * ∑ χ ∈ K, ‖w χ‖^2 := by
  classical
  let L : DirichletCharacter ℂ s → DirichletCharacter ℂ q := DirichletCharacter.changeLevel hs
  let W := Function.extend L w (fun _ => 0)
  let Ws := K.image L
  let F (x : ZMod q) := ∑ χ ∈ Ws, W χ * χ x
  have hL : Function.Injective L := DirichletCharacter.changeLevel_injective hs
  have hW (χ : DirichletCharacter ℂ s) : W (L χ) = w χ := hL.extend_apply _ _ _
  have hF (u : (ZMod q)ˣ) : F (u:ZMod q) = modeMixture hs K w u := by
    dsimp only [F,Ws]
    rw [sum_image hL.injOn]
    unfold modeMixture
    refine sum_congr rfl fun χ _ => ?_
    rw [hW, ZMod.unitsMap_val]
    exact congrArg (fun z => w χ*z) (DirichletCharacter.changeLevel_eq_cast_of_dvd χ hs u)
  let unitRes := (univ : Finset (ZMod q)ˣ).image (fun u : (ZMod q)ˣ => (u:ZMod q))
  have weights : (∑ ψ ∈ Ws, ‖W ψ‖^2) = ∑ χ ∈ K, ‖w χ‖^2 := by
    dsimp only [Ws]; rw [sum_image hL.injOn]; simp only [hW]
  calc
    _ = ∑ x ∈ unitRes, ‖F x‖^2 := by
      dsimp only [unitRes]
      rw [sum_image Units.val_injective.injOn]
      simp only [hF]
    _ ≤ ∑ x : ZMod q, ‖F x‖^2 := sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
    _ = (q.totient:ℝ) * ∑ ψ ∈ Ws, ‖W ψ‖^2 :=
      B13NondividingResidueReductionProof.DyadicMixedB4DualCharacter.dual_parseval Ws W
    _ = _ := by rw [weights]

def shortLayer {s : ℕ} (g U L R : ℕ) (t : ℝ) (χ : DirichletCharacter ℂ s) : ℂ :=
  ∑ m ∈ Ioc L R, ((∑ d ∈ (g*m).divisors.filter (fun d => U < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℝ) : ℂ) * hybridTerm χ t m

def shortLoss (s U : ℕ) : ℝ :=
  (U:ℝ)*2*s.divisors.card*(1+(harmonic s:ℝ))*(1+2*Real.pi)

theorem true_layer_moment {q s : ℕ} [NeZero q] [NeZero s] (divides : s ∣ q)
    (K : Finset (DirichletCharacter ℂ s)) (g U L R : ℕ) (t : ℝ)
    (hR : R < s) (short : ∀ m ∈ Ioc L R, 1 < g*m)
    (M : ℤ) (P : ℕ) (b : ℤ → ℂ) :
    (∑ u : (ZMod q)ˣ, ‖modeMixture divides K (fun χ =>
      modeCoeff χ * shortLayer g U L R t χ * intervalCharacterSum b M P s χ) u‖^2) ≤
    (q.totient:ℝ) * ((shortLoss s U)^2*(s:ℝ)^2/(s.totient:ℝ)^2) *
      (((P:ℝ)+s)*∑ p ∈ Ioc M (M+(P:ℤ)), ‖b p‖^2) := by
  have bound (χ : DirichletCharacter ℂ s) : (χ.conductor:ℝ)*‖shortLayer g U L R t χ‖^2 ≤
      (shortLoss s U)^2*(s:ℝ)^2 := by
    have h := moebius_hybrid χ t g U L R hR short
    have v : Real.sqrt χ.conductor*‖shortLayer g U L R t χ‖ ≤ shortLoss s U*s := by
      apply h.trans_eq
      unfold shortLoss gaussBudget
      ring
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg χ.conductor)] using
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) v 2
  refine (lifted_second_moment divides K _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact GoldbachB22ResonantLong.weighted_layer M P b K _ (shortLoss s U) (fun χ _ => bound χ)

theorem mixed_layer_energy {ι : Type*} {q : ℕ} [NeZero q] (G : Finset ι)
    (Y : ι → (ZMod q)ˣ → ℂ) {C : ℝ} (h : ∀ g ∈ G, ∑ u, ‖Y g u‖^2 ≤ C) :
    (∑ u : (ZMod q)ˣ, ‖∑ g ∈ G, Y g u‖^2) ≤ (G.card:ℝ)^2*C := by
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, (G.card:ℝ)* ∑ g ∈ G, ‖Y g u‖^2 := by
      refine sum_le_sum fun u _ => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans sq_sum_le_card_mul_sum_sq
    _ = (G.card:ℝ) * ∑ g ∈ G, ∑ u : (ZMod q)ˣ, ‖Y g u‖^2 := by rw [← mul_sum,sum_comm]
    _ ≤ (G.card:ℝ) * ∑ _g ∈ G,C := mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

end
end GoldbachB22ResonantDivisor
end

section
namespace GoldbachB22ResonantDivisor
open Finset GoldbachB22CoprimeCharacter
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
noncomputable section

local instance unitsUniform (q:ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

private theorem harmonic_real_nonneg (a : ℕ) : 0 ≤ (harmonic a:ℝ) := by
  have h : 0 ≤ harmonic a := by unfold harmonic; positivity
  exact_mod_cast h

def uniformLoss (q U : ℕ) : ℝ :=
  (U:ℝ)*2*(q.divisors.card:ℝ)^2*(2+Real.log q)*(1+2*Real.pi)

theorem totient_loss {q s : ℕ} [NeZero q] [NeZero s] (hs : s ∣ q) (U : ℕ) :
    shortLoss s U*s/(s.totient:ℝ) ≤ uniformLoss q U := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  have phi : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  have cap : (s.divisors.card:ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hs)
  have inv := B13NondividingResidueReductionProof.DyadicMixedB4WeightBudgets.inverse_totient_le_divisor_count s (NeZero.pos s)
  have rat : (s:ℝ)/(s.totient:ℝ) ≤ q.divisors.card := by
    refine le_trans ?_ cap
    have h := (div_le_div_iff₀ phi sp).mp inv
    exact (div_le_iff₀ phi).mpr (by linarith)
  have lg := Real.log_le_log sp (by exact_mod_cast (Nat.le_of_dvd (NeZero.pos q) hs) : (s:ℝ) ≤ q)
  have hH : 1+(harmonic s:ℝ) ≤ 2+Real.log q := by linarith [harmonic_le_one_add_log s]
  have hn := harmonic_real_nonneg s
  calc
    _ = (U:ℝ)*2*((s.divisors.card:ℝ)*((s:ℝ)/s.totient))*(1+(harmonic s:ℝ))*(1+2*Real.pi) := by
      unfold shortLoss; ring
    _ ≤ (U:ℝ)*2*((q.divisors.card:ℝ)*(q.divisors.card:ℝ))*(2+Real.log q)*(1+2*Real.pi) := by
      gcongr
    _ = _ := by unfold uniformLoss; ring

theorem single_modulus_numerator {ι : Type*} {q : ℕ} [NeZero q] (G : Finset ι)
    (s : ι → ℕ) [∀ i, NeZero (s i)] (hs : ∀ i, s i ∣ q)
    (g L R : ι → ℕ) (t : ι → ℝ) (U : ℕ)
    (hR : ∀ i ∈ G, R i < s i) (hshort : ∀ i ∈ G, ∀ m ∈ Ioc (L i) (R i), 1 < g i*m)
    (K : (i:ι) → Finset (DirichletCharacter ℂ (s i)))
    (M : ℤ) (P : ℕ) (b : ℤ → ℂ) :
    (∑ u : (ZMod q)ˣ, ‖∑ i ∈ G, modeMixture (hs i) (K i) (fun χ =>
      modeCoeff χ * shortLayer (g i) U (L i) (R i) (t i) χ * intervalCharacterSum b M P (s i) χ) u‖^2) ≤
      (G.card:ℝ)^2 * ((q:ℝ)*(uniformLoss q U)^2*(((P:ℝ)+q)*∑ p ∈ Ioc M (M+(P:ℤ)), ‖b p‖^2)) := by
  apply mixed_layer_energy
  intro i hi
  have hH := harmonic_real_nonneg (s i)
  have tpos : 0 ≤ shortLoss (s i) U*(s i)/(Nat.totient (s i):ℝ) := by
    unfold shortLoss
    positivity
  have hl := pow_le_pow_left₀ tpos (totient_loss (hs i) U) 2
  rw [div_pow,mul_pow] at hl
  have sm := Nat.le_of_dvd (NeZero.pos q) (hs i)
  have qb : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hb := true_layer_moment (hs i) (K i) (g i) U (L i) (R i) (t i) (hR i hi)
    (hshort i hi) M P b
  refine hb.trans ?_
  gcongr

end
end GoldbachB22ResonantDivisor
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory OAI.LargePrimeGaps GoldbachB22RowCompletion
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve
open B13NondividingResidueReductionProof.DyadicMixedB4Fourier
noncomputable section

def productBlock (n A P : ℕ) (a b : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ range P, b (k+1) * ∑ j ∈ range (min A (n/(k+1))),
    a (j+1)*bvExp (((j+1:ℕ):ℝ)*(k+1:ℕ)*x)

def longWeight (n U p : ℕ) : ℂ :=
  if n.sqrt < p ∧ U < p ∧ p.Prime then (Real.log p:ℂ) else 0

def shortWeight (U L a : ℕ) : ℂ :=
  if L < a then (GoldbachTransitionSquare.lowMoebiusWeight U a:ℂ) else 0

def coreBlock (n U L A P : ℕ) (x : ℝ) : ℂ :=
  productBlock n A P (shortWeight U L) (longWeight n U) x

theorem full_rectangle (n A P : ℕ) (a b : ℕ → ℂ) (x : ℝ) :
    productBlock n A P a b x =
    ∑ k ∈ range P, ∑ j ∈ range A, if (j+1)*(k+1) ≤ n then
      b (k+1) * (a (j+1)*bvExp (((j+1:ℕ):ℝ)*(k+1:ℕ)*x)) else 0 := by
  unfold productBlock
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,← sum_filter]
  have eqn : (range A).filter (fun j => (j+1)*(k+1) ≤ n) = range (min A (n/(k+1))) := by
    ext j
    simp only [mem_filter,mem_range,lt_min_iff]
    rw [← Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    rfl
  rw [eqn]

theorem transpose_block (n A P : ℕ) (a b : ℕ → ℂ) (x : ℝ) :
    productBlock n A P a b x = productBlock n P A b a x := by
  rw [full_rectangle,full_rectangle,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [Nat.mul_comm (k+1) (j+1)]
  split
  · rw [mul_comm (((k+1:ℕ):ℝ)) ((j+1:ℕ):ℝ)]
    ring
  · rfl

def rationalPhase {q : ℕ} [NeZero q] (r a p : ℕ) : ℂ :=
  ZMod.stdAddChar ((r:ZMod q)*(a:ZMod q)*(p:ZMod q))

theorem rationalPhase_eq {q : ℕ} [NeZero q] (r a p : ℕ) :
    rationalPhase (q:=q) r a p = bvExp ((a:ℝ)*p*((r:ℝ)/q)) := by
  have h := ZMod.stdAddChar_coe (N:=q) ((r:ℤ)*a*p)
  simp only [Int.cast_mul,Int.cast_natCast] at h
  rw [rationalPhase,h]
  unfold bvExp
  push_cast
  congr 1
  ring

def waveWeight (v : ℕ) (β : ℝ) (j : ℕ) := bvExp (((j+1:ℕ):ℝ)*v*β)
def numeratorWeight {q : ℕ} [NeZero q] (r v : ℕ) (c : ℕ → ℂ) (j : ℕ) :=
  c (j+1)*rationalPhase (q:=q) r (j+1) v

theorem expanded_polynomial {q : ℕ} [NeZero q] (r v A : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    finiteTwistedSum A (numeratorWeight (q:=q) r v c) t =
      ∑ j ∈ range A, (c (j+1)*bvExp (((j+1:ℕ):ℝ)*t)) * rationalPhase (q:=q) r (j+1) v := by
  unfold finiteTwistedSum numeratorWeight
  refine sum_congr rfl fun j _ => ?_
  have same : mode ((j:ℤ)+1) t = bvExp (((j+1:ℕ):ℝ)*t) := by
    unfold mode frequency bvExp
    push_cast
    congr 1
    ring
  rw [same]
  ring

theorem complete_one_coordinate {q : ℕ} [NeZero q] (n A P r : ℕ) (a b : ℕ → ℂ) (β : ℝ) :
    productBlock n A P a b ((r:ℝ)/q+β) =
    ∫ t in (0:ℝ)..1, ∑ k ∈ range P, b (k+1) *
      (rowKernel (waveWeight (k+1) β) (min A (n/(k+1))) t *
        finiteTwistedSum A (numeratorWeight (q:=q) r (k+1) a) t) := by
  have cont (k : ℕ) :
      Continuous (fun t => rowKernel (waveWeight (k+1) β) (min A (n/(k+1))) t *
        finiteTwistedSum A (numeratorWeight (q:=q) r (k+1) a) t) := by
    apply Continuous.mul _ (continuous_finiteTwistedSum ..)
    unfold rowKernel
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_mode _).star)
  rw [intervalIntegral.integral_finsetSum]
  rotate_left
  · exact fun k _ => (continuous_const.mul (cont k)).intervalIntegrable 0 1
  unfold productBlock
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul,← common_twist _ _ (min_le_left A (n/(k+1)))]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [waveWeight,numeratorWeight,rationalPhase_eq,mul_add,bvExp_add]
  ring

theorem core_short_completion {q : ℕ} [NeZero q] (n U L A P r : ℕ) (β : ℝ) :
    coreBlock n U L A P ((r:ℝ)/q+β) =
    ∫ t in (0:ℝ)..1, ∑ k ∈ range P, longWeight n U (k+1) *
      (rowKernel (waveWeight (k+1) β) (min A (n/(k+1))) t *
        finiteTwistedSum A (numeratorWeight (q:=q) r (k+1) (shortWeight U L)) t) :=
  complete_one_coordinate n A P r _ _ β

theorem core_long_completion {q : ℕ} [NeZero q] (n U L A P r : ℕ) (β : ℝ) :
    coreBlock n U L A P ((r:ℝ)/q+β) =
    ∫ t in (0:ℝ)..1, ∑ j ∈ range A, shortWeight U L (j+1) *
      (rowKernel (waveWeight (j+1) β) (min P (n/(j+1))) t *
        finiteTwistedSum P (numeratorWeight (q:=q) r (j+1) (longWeight n U)) t) := by
  unfold coreBlock
  rw [transpose_block]
  exact complete_one_coordinate n P A r _ _ β

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset OAI.LargePrimeGaps GoldbachTransitionSquare
noncomputable section

theorem core_fourier (n U L A : ℕ) (x : ℝ) :
    fourierSum n (core n U L A) x = coreBlock n U L A n x := by
  classical
  have val (p a : ℕ) : primeRowCoeff n U L A p a =
      if (p,a) ∈ rowSupport n U L A then ((lowMoebiusWeight U a * Real.log p : ℝ):ℂ) else 0 := rfl
  have wave (p a : ℕ) : DyadicMixedB4Fourier.mode (a:ℤ) ((p:ℝ)*x) =
      bvExp ((a:ℝ)*p*x) := by
    unfold DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency bvExp
    push_cast
    congr 1
    ring
  rw [core_rows,coreBlock,full_rectangle,bigPrimes,sum_filter,sum_range_succ']
  simp only [Nat.not_lt_zero,false_and,ite_false,add_zero]
  refine sum_congr rfl fun k hk => ?_
  by_cases hp : n.sqrt < k+1 ∧ (k+1).Prime
  · rw [ite_eq_left hp,row,sum_range_succ']
    have hz : primeRowCoeff n U L A (k+1) 0=0 := by simp [val,rowSupport]
    rw [hz,zero_mul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hA : j+1 ≤ A := mem_range.mp hj
    have mem : (k+1,j+1) ∈ rowSupport n U L A ↔
        L<j+1 ∧ U<k+1 ∧ (j+1)*(k+1)≤n := by
      have kp : k+1 ≤ n := mem_range.mp hk
      simp [rowSupport,bigPrimes,hp.1,hp.2,hA,kp]
    rw [val, wave]
    unfold longWeight shortWeight
    by_cases hL : L<j+1 <;> by_cases hU : U<k+1 <;> by_cases hP : (j+1)*(k+1) ≤ n <;>
      simp [mem,hL,hU,hP,hp.1,hp.2] <;> ring
  · rw [ite_eq_right hp]
    symm
    apply sum_eq_zero
    intro j _
    have bad : ¬(n.sqrt<k+1 ∧ U<k+1 ∧ (k+1).Prime) := fun z => hp ⟨z.1,z.2.2⟩
    rw [longWeight,ite_eq_right bad]
    simp

theorem shorten_long (n U L A P : ℕ) (hLow : n/(L+1) ≤ P) (hHigh : P ≤ n) (x : ℝ) :
    coreBlock n U L A n x = coreBlock n U L A P x := by
  unfold coreBlock
  rw [full_rectangle,full_rectangle]
  symm
  apply sum_subset (range_mono hHigh)
  intro k _ hk
  apply sum_eq_zero
  intro j _
  by_cases h : (j+1)*(k+1)≤n
  · have tiny : ¬ L<j+1 := by
      intro hj
      have small : (k+1)*(L+1) ≤ n := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ hj).trans h
      exact hk (mem_range.mpr (((Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr small).trans hLow))
    simp [h,shortWeight,tiny]
  · simp [h]

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantRectangle
open Finset GoldbachB22CoprimeCharacter
open B13NondividingResidueReductionProof.B22CoprimeShort
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
noncomputable section

theorem sum_nat_Ioc {R : Type*} [AddCommMonoid R] (P : ℕ) (f : ℕ → R) :
    (∑ p ∈ Ioc 0 P, f p) = ∑ j ∈ range P, f (j+1) := by
  have ix : Ioc (0:ℕ) P = Ico 1 (1+P) := by ext p; simp only [mem_Ioc,mem_Ico]; omega
  rw [ix,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_congr rfl fun j _ => congrArg f (Nat.add_comm 1 j)

theorem long_interval_nat (P s : ℕ) (b : ℤ → ℂ) (χ : DirichletCharacter ℂ s) :
    intervalCharacterSum b 0 P s χ =
    ∑ p ∈ Ioc 0 P, b (p:ℤ) * χ (p:ZMod s) := by
  rw [intervalCharacterSum, sum_int_Ioc_eq_sum_range, sum_nat_Ioc]
  exact sum_congr rfl fun j _ => by simp only [zero_add, Nat.cast_add, Nat.cast_one,
    Int.cast_add, Int.cast_natCast, Int.cast_one]

def levelLayer (q g : ℕ) (hg : g ∣ q) (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ) (b : ℤ → ℂ) :
    TraceLayer q where
  level := q/g
  dvdLevel := Nat.div_dvd_of_dvd hg
  support := reducedSupport S q g
  shortWeight := fun m => a (m*g)
  mask := univ
  longSum := intervalCharacterSum b 0 P (q/g)

def rectangle {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ) (b : ℤ → ℂ)
    (u : (ZMod q)ˣ) : ℂ :=
  ∑ m ∈ S, ∑ p ∈ Ioc 0 P, (a m * b (p:ℤ)) *
    ZMod.stdAddChar (((m*p:ℕ):ZMod q)*(u:ZMod q))

theorem reduced_reindex (S : Finset ℕ) (q g : ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ reducedSupport S q g, F (m*g)) = ∑ a ∈ S.filter (fun a => a.gcd q=g), F a := by
  let V := S.filter (fun a => a.gcd q=g)
  have back {a : ℕ} (ha : a ∈ V) : a/g*g=a :=
    Nat.div_mul_cancel ((mem_filter.mp ha).2 ▸ Nat.gcd_dvd_left a q)
  have hi : Set.InjOn (fun a : ℕ => a/g) V := by
    intro a ha b hb e
    exact (back ha).symm.trans ((congrArg (fun t : ℕ => t*g) e).trans (back hb))
  unfold reducedSupport
  rw [sum_image hi]
  exact sum_congr rfl fun a ha => congrArg F (back ha)

theorem layer_value {q g : ℕ} [NeZero q] (hg : g ∈ q.divisors)
    (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ) (b : ℤ → ℂ) (u : (ZMod q)ˣ)
    (hb : ∀ p ∈ Ioc 0 P, b (p:ℤ) ≠ 0 → p.Coprime q) :
    (levelLayer q g (Nat.dvd_of_mem_divisors hg) S a P b).value u =
      rectangle (S.filter (fun m => m.gcd q=g)) a P b u := by
  classical
  let J := (Ioc 0 P).filter fun p : ℕ => p.Coprime q
  let s := q/g
  have gp := Nat.pos_of_mem_divisors hg
  have gd := Nat.dvd_of_mem_divisors hg
  let : NeZero s := ⟨(Nat.div_pos (Nat.divisor_le hg) gp).ne'⟩
  have sd : s ∣ q := Nat.div_dvd_of_dvd gd
  have scale : q=g*s := (Nat.mul_div_cancel' gd).symm
  have clip (F : ℕ → ℂ) : (∑ p ∈ J, b (p:ℤ)*F p) = ∑ p ∈ Ioc 0 P, b (p:ℤ)*F p := by
    refine sum_subset (filter_subset ..) ?_
    intro p hp hnot
    have zero : b (p:ℤ) = 0 := by
      by_contra hz
      exact hnot (mem_filter.mpr ⟨hp, hb p hp hz⟩)
    simp [zero]
  have long (χ : DirichletCharacter ℂ s) : (∑ p ∈ J, b (p:ℤ)*χ (p:ZMod s)) =
      intervalCharacterSum b 0 P s χ :=
    (clip _).trans (long_interval_nat ..).symm
  let I := reducedSupport S q g
  have expan := scaled_box_expansion sd g scale u I J (fun i h => reducedSupport_coprime S gp h)
    (fun p hp => (mem_filter.mp hp).2.coprime_dvd_right sd) (fun m => a (m*g)) (fun p => b (p:ℤ))
  simp_rw [long] at expan
  have join (m : ℕ) :
      (∑ p ∈ J, (a (m*g) * b (p:ℤ)) * ZMod.stdAddChar (((g*m*p:ℕ):ZMod q)*(u:ZMod q))) =
      (∑ p ∈ Ioc 0 P, (a (m*g) * b (p:ℤ)) * ZMod.stdAddChar ((((m*g)*p:ℕ):ZMod q)*(u:ZMod q))) := by
    rw [Nat.mul_comm g m]
    simp only [mul_assoc,←mul_sum]
    rw [clip]
  simp_rw [join] at expan
  unfold TraceLayer.value modeMixture TraceLayer.coefficient shortSum levelLayer
  dsimp only
  unfold rectangle
  exact expan.symm.trans (reduced_reindex S q g (fun m => ∑ p ∈ Ioc 0 P,
    (a m * b (p:ℤ)) * ZMod.stdAddChar (((m*p:ℕ):ZMod q)*(u:ZMod q))))

theorem rectangle_eq_layers {q : ℕ} [NeZero q]
    (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ) (b : ℤ → ℂ) (u : (ZMod q)ˣ)
    (hb : ∀ p ∈ Ioc 0 P, b (p:ℤ) ≠ 0 → p.Coprime q) :
    rectangle S a P b u = ∑ g ∈ q.divisors.attach,
      (levelLayer q g.1 (Nat.dvd_of_mem_divisors g.2) S a P b).value u := by
  let f := fun g : ℕ => rectangle (S.filter fun m => m.gcd q=g) a P b u
  calc
    _ = ∑ g ∈ q.divisors, f g := by
      symm
      unfold f rectangle
      apply sum_fiberwise_of_maps_to
      exact fun m _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m q, NeZero.ne q⟩
    _ = ∑ g ∈ q.divisors.attach, f g.1 := (sum_attach q.divisors f).symm
    _ = _ := sum_congr rfl fun g _ => (layer_value g.2 S a P b u hb).symm

theorem rectangle_range {q : ℕ} [NeZero q] (r A P : ℕ) (hr : r.Coprime q)
    (a : ℕ → ℂ) (b : ℤ → ℂ) :
    rectangle (Ioc 0 A) a P b (ZMod.unitOfCoprime r hr) =
    ∑ k ∈ range P, b ((k+1:ℕ):ℤ) *
      ∑ j ∈ range A, a (j+1) *
        ZMod.stdAddChar ((r:ZMod q)*((j+1:ℕ):ZMod q)*((k+1:ℕ):ZMod q)) := by
  unfold rectangle
  simp_rw [sum_nat_Ioc]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ZMod.coe_unitOfCoprime,Nat.cast_mul]
  rw [show (((j+1:ℕ):ZMod q)*((k+1:ℕ):ZMod q))*(r:ZMod q) =
    (r:ZMod q)*((j+1:ℕ):ZMod q)*((k+1:ℕ):ZMod q) by ring]
  ring

theorem supported_rectangle {q A : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Ioc 0 A)
    (a : ℕ → ℂ) (P : ℕ) (b : ℤ → ℂ) (u : (ZMod q)ˣ)
    (support : ∀ m ∈ Ioc 0 A, m ∉ S → a m = 0) :
    rectangle S a P b u = rectangle (Ioc 0 A) a P b u := by
  unfold rectangle
  exact sum_subset hS (fun m hm hn => by simp [support m hm hn])

theorem ordered_rectangle_eq_layers {q A : ℕ} [NeZero q] (r : ℕ) (hr : r.Coprime q)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 A) (a : ℕ → ℂ) (P : ℕ) (b : ℕ → ℂ)
    (ha : ∀ m ∈ Ioc 0 A, m ∉ S → a m = 0)
    (hb : ∀ p ∈ Ioc 0 P, b p ≠ 0 → p.Coprime q) :
    (∑ k ∈ range P, b (k+1) * ∑ j ∈ range A, a (j+1) *
       ZMod.stdAddChar ((r:ZMod q)*((j+1:ℕ):ZMod q)*((k+1:ℕ):ZMod q))) =
      ∑ g ∈ q.divisors.attach,
        (levelLayer q g.1 (Nat.dvd_of_mem_divisors g.2) S a P (fun t => b t.toNat)).value
          (ZMod.unitOfCoprime r hr) := by
  let w := fun t : ℤ => b t.toNat
  let u := ZMod.unitOfCoprime r hr
  have first := rectangle_range r A P hr a w
  have support : ∀ p ∈ Ioc 0 P, w (p:ℤ) ≠ 0 → p.Coprime q := by simpa only [w,Int.toNat_natCast] using hb
  calc
    _ = rectangle (Ioc 0 A) a P w u := by simpa only [w,u,Int.toNat_natCast] using first.symm
    _ = rectangle S a P w u := (supported_rectangle S hS a P w u ha).symm
    _ = _ := rectangle_eq_layers S a P w u support

end
end GoldbachB22ResonantRectangle
end

section
namespace GoldbachB22ResonantRectangle
open Finset MeasureTheory GoldbachB22ResonantCompletion GoldbachB22RowCompletion OAI.LargePrimeGaps
noncomputable section

def twistInput (a : ℕ → ℂ) (t : ℝ) (m : ℕ) := a m * bvExp ((m:ℝ)*t)

def windowInput (n X : ℕ) (β t : ℝ) (a : ℕ → ℂ) (m : ℕ) :=
  a m * rowKernel (waveWeight m β) (min X (n/m)) t

def layerTotal {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ)
    (b : ℕ → ℂ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ g ∈ q.divisors.attach,
    (levelLayer q g.1 (Nat.dvd_of_mem_divisors g.2) S a P (fun z => b z.toNat)).value u

theorem complete_short_layers {q : ℕ} [NeZero q] (n A P r : ℕ) (hr : r.Coprime q)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 A) (a b : ℕ → ℂ) (β : ℝ)
    (ha : ∀ m ∈ Ioc 0 A, m ∉ S → a m = 0)
    (hb : ∀ p ∈ Ioc 0 P, b p ≠ 0 → p.Coprime q) :
    productBlock n A P a b ((r:ℝ)/q+β) =
      ∫ t in (0:ℝ)..1, layerTotal S (twistInput a t) P (windowInput n A β t b)
        (ZMod.unitOfCoprime r hr) := by
  rw [complete_one_coordinate (q:=q)]
  apply intervalIntegral.integral_congr
  intro t _
  have support (m : ℕ) (hm : m ∈ Ioc 0 A) (hn : m ∉ S) : twistInput a t m = 0 := by
    simp [twistInput,ha m hm hn]
  have units (p : ℕ) (hp : p ∈ Ioc 0 P) (hn : windowInput n A β t b p ≠ 0) : p.Coprime q :=
    hb p hp (left_ne_zero_of_mul hn)
  let rows := ordered_rectangle_eq_layers r hr S hS (twistInput a t) P (windowInput n A β t b) support units
  apply Eq.trans _ rows
  refine sum_congr rfl fun k _ => ?_
  rw [expanded_polynomial]
  unfold windowInput twistInput rationalPhase
  rw [mul_assoc]

theorem complete_long_layers {q : ℕ} [NeZero q] (n A P r : ℕ) (hr : r.Coprime q)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 A) (a b : ℕ → ℂ) (β : ℝ)
    (ha : ∀ m ∈ Ioc 0 A, m ∉ S → a m = 0)
    (hb : ∀ p ∈ Ioc 0 P, b p ≠ 0 → p.Coprime q) :
    productBlock n A P a b ((r:ℝ)/q+β) =
      ∫ t in (0:ℝ)..1, layerTotal S (windowInput n P β t a) P (twistInput b t)
        (ZMod.unitOfCoprime r hr) := by
  rw [transpose_block,complete_one_coordinate (q:=q)]
  apply intervalIntegral.integral_congr
  intro t _
  have support (m : ℕ) (hm : m ∈ Ioc 0 A) (hn : m ∉ S) : windowInput n P β t a m = 0 := by
    simp [windowInput,ha m hm hn]
  have units (p : ℕ) (hp : p ∈ Ioc 0 P) (hn : twistInput b t p ≠ 0) : p.Coprime q :=
    hb p hp (left_ne_zero_of_mul hn)
  have rows := ordered_rectangle_eq_layers r hr S hS (windowInput n P β t a) P (twistInput b t) support units
  apply Eq.trans _ rows
  change (∑ j ∈ range A, _ * (_ * _)) = _
  simp_rw [expanded_polynomial, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  unfold windowInput twistInput rationalPhase
  rw [show (r:ZMod q)*((k+1:ℕ):ZMod q)*((j+1:ℕ):ZMod q) =
    (r:ZMod q)*((j+1:ℕ):ZMod q)*((k+1:ℕ):ZMod q) by ring]
  ring

end
end GoldbachB22ResonantRectangle
end

section
open Finset
namespace GoldbachB22GcdBridge
noncomputable section
open DirichletCharacter
open scoped Classical

def restricted {q s h : ℕ} (hs : s ∣ q) (hh : h ∣ q) (χ : DirichletCharacter ℂ s) :
    (ZMod.unitsMap hh).ker →* ℂˣ :=
  (changeLevel hs χ).toUnitHom.comp (ZMod.unitsMap hh).ker.subtype

private def unit_eval {q s : ℕ} (hs : s ∣ q) (u : (ZMod q)ˣ) :
    DirichletCharacter ℂ s →* ℂˣ where
  toFun χ := (changeLevel hs χ).toUnitHom u
  map_one' := by
    apply Units.ext
    simp
  map_mul' χ ψ := by
    rw [map_mul]
    exact MulChar.equivToUnitHom_mul_apply _ _ _

theorem restricted_eq_iff {q s h : ℕ} [NeZero q] (hs : s ∣ q) (hh : h ∣ q)
    (χ χ₀ : DirichletCharacter ℂ s) :
    restricted hs hh χ = restricted hs hh χ₀ ↔ (χ / χ₀).FactorsThrough (s.gcd h) := by
  let : NeZero s := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hs⟩
  have kerTest : restricted hs hh χ = restricted hs hh χ₀ ↔
      (changeLevel hs (χ/χ₀)).FactorsThrough h := by
    rw [factorsThrough_iff_ker_unitsMap hh]
    constructor
    · intro he u hu
      apply MonoidHom.mem_ker.mpr
      change unit_eval hs u (χ/χ₀) = 1
      rw [map_div, div_eq_one]
      exact DFunLike.congr_fun he ⟨u,hu⟩
    · intro hker
      ext1 u
      have hv := MonoidHom.mem_ker.mp (hker u.property)
      change unit_eval hs u.val (χ/χ₀) = 1 at hv
      rw [map_div, div_eq_one] at hv
      exact hv
  rw [kerTest]
  constructor
  · intro through
    apply (mem_conductorSet_iff_conductor_dvd _ (Nat.gcd_dvd_left s h)).mpr
    apply Nat.dvd_gcd (conductor_dvd_level _)
    rw [← conductor_changeLevel (χ/χ₀) hs]
    exact conductor_dvd_of_mem_conductorSet _ through
  · rintro ⟨hk, ψ, hψ⟩
    refine ⟨hh,changeLevel (Nat.gcd_dvd_right s h) ψ,?_⟩
    rw [hψ, ← changeLevel_trans, ← changeLevel_trans]

theorem restricted_fiber {q s h : ℕ} [NeZero q] (hs : s ∣ q) (hh : h ∣ q)
    (χ₀ : DirichletCharacter ℂ s) :
    (univ : Finset (DirichletCharacter ℂ s)).filter (fun χ =>
      restricted hs hh χ = restricted hs hh χ₀) =
    (univ : Finset (DirichletCharacter ℂ (s.gcd h))).image
      (fun ψ => χ₀ * changeLevel (Nat.gcd_dvd_left s h) ψ) := by
  classical
  ext χ
  simp only [mem_filter, mem_univ, true_and, mem_image, restricted_eq_iff]
  constructor
  · rintro ⟨_,ψ,he⟩
    exact ⟨ψ, by rw [← he, mul_comm]; simp⟩
  · rintro ⟨ψ,rfl⟩
    exact ⟨Nat.gcd_dvd_left s h, ψ, by rw [mul_comm χ₀]; simp⟩

theorem short_fiber_sum {q s h : ℕ} [NeZero q] (hs : s ∣ q) (hh : h ∣ q)
    (χ₀ : DirichletCharacter ℂ s) {M : Type*} [AddCommMonoid M] (F : DirichletCharacter ℂ s → M) :
    (∑ χ ∈ univ.filter (fun χ => restricted hs hh χ = restricted hs hh χ₀), F χ) =
    ∑ ψ : DirichletCharacter ℂ (s.gcd h), F (χ₀ * changeLevel (Nat.gcd_dvd_left s h) ψ) := by
  rw [restricted_fiber]
  apply Finset.sum_image
  intro ψ _ η _ e
  let : NeZero s := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hs⟩
  exact changeLevel_injective (Nat.gcd_dvd_left s h) (mul_left_cancel e)

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22ResonantCoset
open Finset
open B13NondividingResidueReductionProof.DyadicMixedB4DualCharacter
open B13NondividingResidueReductionProof.B22CoprimeShort
noncomputable section

theorem period_count {k : ℕ} [NeZero k] (X : ℕ) (T : Finset ℕ) (hT : T ⊆ Ioc 0 X)
    (F : ZMod k → ℝ) (hp : ∀ z, 0 ≤ F z) :
    (∑ p ∈ T, F (p:ZMod k)) ≤ ((X/k+1:ℕ):ℝ) * ∑ z : ZMod k, F z := by
  classical
  have shift : (∑ z : ZMod k, F (1+z)) = ∑ z : ZMod k, F z :=
    Equiv.sum_comp (Equiv.addLeft 1) F
  have ix : Ioc (0:ℕ) X = Ico 1 (1+X) := by ext p; simp only [mem_Ioc, mem_Ico]; omega
  refine (sum_le_sum_of_subset_of_nonneg hT (fun z _ _ => hp _)).trans ?_
  rw [ix, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
  refine (sum_natCast_le_cover X (fun z : ZMod k => F (1+z)) (fun z => hp _)).trans_eq ?_
  rw [shift]
  push_cast
  rfl

theorem collision_count {k : ℕ} [NeZero k] (X : ℕ) (T : Finset ℕ) (hT : T ⊆ Ioc 0 X)
    (r : ZMod k) :
    (T.filter (fun m : ℕ => (m:ZMod k)=r)).card ≤ X/k+1 := by
  classical
  have h := period_count X T hT (fun z : ZMod k => if z=r then (1:ℝ) else 0)
    (fun z => by split_ifs <;> norm_num)
  rw [← sum_filter] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
    mem_univ, ite_true] at h
  exact_mod_cast h

theorem dual_short_periods {k : ℕ} [NeZero k] (X : ℕ) (T : Finset ℕ) (hT : T ⊆ Ioc 0 X)
    (C : Finset (DirichletCharacter ℂ k)) (c : DirichletCharacter ℂ k → ℂ) :
    (∑ p ∈ T, ‖∑ χ ∈ C, c χ * χ (p : ZMod k)‖^2) ≤
    ((X / k + 1 : ℕ) : ℝ) * (k.totient:ℝ) * ∑ χ ∈ C, ‖c χ‖^2 := by
  refine (period_count X T hT (fun z : ZMod k => ‖∑ χ ∈ C, c χ * χ z‖^2)
    (fun z => sq_nonneg _)).trans_eq ?_
  rw [dual_parseval, mul_assoc]

theorem short_energy_periods {k : ℕ} [NeZero k] (X : ℕ) (T : Finset ℕ) (hT : T ⊆ Ioc 0 X)
    (C : Finset (DirichletCharacter ℂ k)) (a : ℕ → ℂ) :
    (∑ χ ∈ C, ‖shortSum T a χ‖^2) ≤
    ((X/k+1:ℕ):ℝ)*(k.totient:ℝ) * ∑ p ∈ T, ‖a p‖^2 := by
  classical
  let B := shortSum T a (s:=k)
  let E := ∑ χ ∈ C, ‖B χ‖^2
  let V (m : ℕ) : ℂ := ∑ χ ∈ C, star (B χ)*χ (m:ZMod k)
  let D : ℝ := ((X/k+1:ℕ):ℝ)*(k.totient:ℝ)
  let W := ∑ p ∈ T, ‖a p‖^2
  have eqn : (E:ℂ) = ∑ p ∈ T, a p * V p := by
    dsimp only [E,V]
    push_cast
    simp_rw [← Complex.mul_conj']
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    change B χ * star (B χ) = _
    unfold B shortSum
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    ring
  have Epos : 0 ≤ E := sum_nonneg fun χ _ => sq_nonneg _
  have step : E ≤ ∑ p ∈ T, ‖a p‖*‖V p‖ := by
    have h := congrArg norm eqn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Epos] at h
    exact h.trans_le ((norm_sum_le ..).trans_eq (sum_congr rfl fun _ _ => norm_mul ..))
  have cs := sum_mul_sq_le_sq_mul_sq T (fun p => ‖a p‖) (fun p => ‖V p‖)
  have dual : (∑ p ∈ T, ‖V p‖^2) ≤ D*E := by
    simpa only [V,E,D,norm_star] using dual_short_periods X T hT C (fun χ => star (B χ))
  change E ≤ D*W
  have sq : E*E ≤ W*(D*E) := by
    rw [← sq]
    exact ((pow_le_pow_left₀ Epos step 2).trans cs).trans
      (mul_le_mul_of_nonneg_left dual (sum_nonneg fun p _ => sq_nonneg _))
  by_cases hz : E=0
  · rw [hz]; exact mul_nonneg (by dsimp [D]; positivity) (sum_nonneg fun p _ => sq_nonneg _)
  · have hp := lt_of_le_of_ne Epos (Ne.symm hz)
    exact (le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using sq) hp)

theorem coset_short_energy {k s : ℕ} [NeZero k] [NeZero s] (hk : k ∣ s)
    (χ₀ : DirichletCharacter ℂ s) (X : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Ioc 0 X) (hunit : ∀ m ∈ T, IsUnit (m:ZMod s))
    (a : ℕ → ℂ) (C : Finset (DirichletCharacter ℂ k)) :
    (∑ χ ∈ C.image (fun ψ => χ₀ * DirichletCharacter.changeLevel hk ψ), ‖shortSum T a χ‖^2) ≤
    ((X/k+1:ℕ):ℝ)*(k.totient:ℝ) * ∑ m ∈ T, ‖a m‖^2 := by
  classical
  let w := fun m : ℕ => a m * χ₀ (m:ZMod s)
  have eqn (ψ : DirichletCharacter ℂ k) :
      shortSum T a (χ₀ * DirichletCharacter.changeLevel hk ψ) = shortSum T w ψ := by
    unfold shortSum
    refine sum_congr rfl fun m hm => ?_
    have hu := hunit m hm
    have ev := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hk hu.unit
    simp only [IsUnit.unit_spec, ZMod.cast_natCast hk] at ev
    rw [MulChar.mul_apply, ev]
    dsimp only [w]
    ring
  rw [sum_image (fun ψ _ η _ h => DirichletCharacter.changeLevel_injective hk (mul_left_cancel h))]
  simp_rw [eqn]
  refine (short_energy_periods X T hT C w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_mul ..).trans_le ((mul_le_mul_of_nonneg_left (χ₀.norm_le_one _) (norm_nonneg _)).trans_eq (mul_one _))

theorem gcd_coset_short_energy {q g A k : ℕ} [NeZero k] [NeZero (q/g)] (hg : 0 < g)
    (hk : k ∣ q/g) (χ₀ : DirichletCharacter ℂ (q/g)) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 A) (a : ℕ → ℂ) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (C : Finset (DirichletCharacter ℂ k)) :
    (∑ χ ∈ C.image (fun ψ => χ₀ * DirichletCharacter.changeLevel hk ψ),
      ‖shortSum (reducedSupport S q g) (fun m => a (m*g)) χ‖^2) ≤
      ((A/g/k+1:ℕ):ℝ)*(k.totient:ℝ)*(A/g:ℕ)*U^2 := by
  let T := reducedSupport S q g
  have hT : T ⊆ Ioc 0 (A/g) := reducedSupport_range S hS hg
  have bound := coset_short_energy hk χ₀ (A/g) T hT
    (fun m hm => (ZMod.isUnit_iff_coprime m (q/g)).mpr (reducedSupport_coprime S hg hm))
    (fun m => a (m*g)) C
  refine bound.trans ?_
  rw [mul_assoc _ ((A/g:ℕ):ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _m ∈ T, U^2 := by
      refine sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨hxs,hxg⟩ := mem_filter.mp hx
      have gd : g ∣ x := hxg ▸ Nat.gcd_dvd_left x q
      simpa only [Nat.div_mul_cancel gd] using ha x hxs
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card hT).trans (by simp)

end
end GoldbachB22ResonantCoset
end

section
namespace GoldbachB22ResonantCoset
open Finset
open B13NondividingResidueReductionProof.B22CoprimeShort GoldbachB22GcdBridge
noncomputable section

set_option maxHeartbeats 800000 in
theorem restricted_gcd_short_energy {q g A h : ℕ} [NeZero q] [NeZero (q/g)] (hg : g ∈ q.divisors)
    (hh : h ∣ q) (χ₀ : DirichletCharacter ℂ (q/g)) (S : Finset ℕ) (hS : S ⊆ Ioc 0 A)
    (a : ℕ → ℂ) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (C : Finset (DirichletCharacter ℂ (q/g)))
    (hC : ∀ χ ∈ C, restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh χ =
      restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh χ₀) :
    (∑ χ ∈ C, ‖shortSum (reducedSupport S q g) (fun m => a (m*g)) χ‖^2) ≤
    ((A/g/((q/g).gcd h)+1:ℕ):ℝ)*(((q/g).gcd h).totient:ℝ)*(A/g:ℕ)*U^2 := by
  classical
  have gp := Nat.pos_of_mem_divisors hg
  have sp := Nat.div_pos (Nat.divisor_le hg) gp
  let : NeZero ((q/g).gcd h) := ⟨(Nat.gcd_pos_of_pos_left h sp).ne'⟩
  let k := (q/g).gcd h
  have hk : k ∣ q/g := Nat.gcd_dvd_left _ _
  have hs : q/g ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)
  have sub : C ⊆ (univ : Finset (DirichletCharacter ℂ k)).image
      (fun ψ => χ₀ * DirichletCharacter.changeLevel hk ψ) := by
    intro χ hχ
    obtain ⟨_,ψ,heq⟩ := (restricted_eq_iff hs hh χ χ₀).mp (hC χ hχ)
    exact mem_image.mpr ⟨ψ, mem_univ _, by rw [← heq, mul_comm]; simp⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    (gcd_coset_short_energy gp hk χ₀ S hS a U ha univ)


end
end GoldbachB22ResonantCoset
end

section
namespace GoldbachB22ResonantCoset
open Finset B13NondividingResidueReductionProof.B22CoprimeShort
open GoldbachB22CoprimeCharacter GoldbachB22GcdBridge
noncomputable section

theorem masked_coefficient_square {s : ℕ} [NeZero s]
    (A B : DirichletCharacter ℂ s → ℂ) (C : Finset (DirichletCharacter ℂ s)) :
    (∑ χ ∈ C, ‖modeCoeff χ * A χ * B χ‖)^2 ≤
    ((∑ χ ∈ C, ‖A χ‖^2)/(s.totient:ℝ)^2)*longMass C B := by
  have tr : (∑ χ ∈ C, ‖modeCoeff χ*A χ*B χ‖) ≤
      (∑ χ ∈ C, ‖A χ‖*(Real.sqrt χ.conductor*‖B χ‖))/(s.totient:ℝ) := by
    rw [sum_div]
    refine sum_le_sum fun χ _ => ?_
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_modeCoeff_le χ) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) tr 2).trans ?_
  rw [div_pow]
  have cs := sum_mul_sq_le_sq_mul_sq C (fun χ => ‖A χ‖)
    (fun χ => Real.sqrt (χ.conductor:ℝ) * ‖B χ‖)
  have sqr (χ : DirichletCharacter ℂ s) :
      (Real.sqrt (χ.conductor:ℝ)*‖B χ‖)^2 = (χ.conductor:ℝ)*‖B χ‖^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [sqr] at cs
  exact (div_le_div_of_nonneg_right cs (sq_nonneg _)).trans_eq (by unfold longMass; ring)

theorem restricted_coefficient_square {q g A h : ℕ} [NeZero q] (hg : g ∈ q.divisors)
    [NeZero (q/g)] (hh : h ∣ q) (χ₀ : DirichletCharacter ℂ (q/g)) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 A) (a : ℕ → ℂ) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (B : DirichletCharacter ℂ (q/g) → ℂ)
    (C : Finset (DirichletCharacter ℂ (q/g)))
    (hC : ∀ χ ∈ C, restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh χ =
      restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh χ₀) :
    (∑ χ ∈ C, ‖modeCoeff χ * shortSum (reducedSupport S q g) (fun m => a (m*g)) χ * B χ‖)^2 ≤
      (((A/g/((q/g).gcd h)+1:ℕ):ℝ)*(((q/g).gcd h).totient:ℝ)*(A/g:ℕ)*U^2 /
        ((q/g).totient:ℝ)^2) * longMass C B := by
  refine (masked_coefficient_square _ _ _).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (sum_nonneg fun χ _ => by positivity))
  exact restricted_gcd_short_energy hg hh χ₀ S hS a U ha C hC

end
end GoldbachB22ResonantCoset
end

section
namespace GoldbachB22GcdBridge
open Finset

theorem sum_gcd_upto (d N : ℕ) (hd : 0 < d) :
    (∑ v ∈ Ioc 0 N, d.gcd v) ≤ N*d.divisors.card := by
  classical
  have row (v : ℕ) : d.gcd v ≤ ∑ j ∈ d.divisors.filter (fun j => j ∣ v), j := by
    apply single_le_sum (fun j _ => Nat.zero_le j)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hd.ne'⟩,
      Nat.gcd_dvd_right _ _⟩
  calc
    _ ≤ ∑ v ∈ Ioc 0 N, ∑ j ∈ d.divisors.filter (fun j => j ∣ v), j :=
      sum_le_sum (fun v _ => row v)
    _ = ∑ j ∈ d.divisors, (N/j)*j := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, Nat.cast_id]
    _ ≤ ∑ _j ∈ d.divisors, N := sum_le_sum (fun j _ => Nat.div_mul_le_self _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem divisor_gcd_column (d N T : ℕ) (hd : 0 < d)
    (ht : ∀ v ∈ Ioc 0 N, v.divisors.card ≤ T) :
    (∑ v ∈ Ioc 0 N, ∑ g ∈ v.divisors, d.gcd g) ≤ T*(N*d.divisors.card) := by
  calc
    _ ≤ ∑ v ∈ Ioc 0 N, T*d.gcd v := by
      refine sum_le_sum fun v hv => ?_
      calc
        _ ≤ ∑ _g ∈ v.divisors, d.gcd v := by
          refine sum_le_sum fun g hg => ?_
          exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd)
            (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right d g).trans (Nat.dvd_of_mem_divisors hg)))
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (d.gcd v) (ht v hv)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_gcd_upto d N hd)

theorem gcd_weighted_lifts {d f X T : ℕ} (hd : 0 < d) (hf : 0 < f)
    (K : Finset ℕ) (hK : K ⊆ Ioc 0 X)
    (ht : ∀ v ∈ Ioc 0 X, v.divisors.card ≤ T) :
    f*(∑ q ∈ K.filter (fun q => f ∣ q), ∑ g ∈ (q/f).divisors, d.gcd g) ≤
      X*T*d.divisors.card := by
  classical
  let V := Ioc 0 (X/f)
  have hV : (K.filter (fun q => f ∣ q)) ⊆ V.image (fun v => v*f) := by
    intro q hq
    obtain ⟨hq,hfQ⟩ := mem_filter.mp hq
    obtain ⟨low,high⟩ := mem_Ioc.mp (hK hq)
    exact mem_image.mpr ⟨q/f, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd low hfQ) hf,
      Nat.div_le_div_right high⟩, Nat.div_mul_cancel hfQ⟩
  calc
    _ ≤ f*(∑ q ∈ V.image (fun v => v*f), ∑ g ∈ (q/f).divisors, d.gcd g) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => Nat.zero_le _))
    _ = f*(∑ v ∈ V, ∑ g ∈ v.divisors, d.gcd g) := by
      rw [sum_image (fun v _ w _ he => Nat.eq_of_mul_eq_mul_right hf he)]
      simp [Nat.mul_div_cancel _ hf]
    _ ≤ f*(T*((X/f)*d.divisors.card)) := by
      apply Nat.mul_le_mul_left
      apply divisor_gcd_column d _ T hd
      intro v hv
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hv
      exact ht v (mem_Ioc.mpr ⟨lo,hi.trans (Nat.div_le_self ..)⟩)
    _ = (X/f*f)*T*d.divisors.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self X f))


theorem reduced_gcd_scale {q g d : ℕ} (hg : g ∣ q) (hd : d ∣ q) :
    g*((q/g).gcd (q/d)) = (q/d)*(d.gcd g) := by
  calc
    _ = (g*(q/g)).gcd (g*(q/d)) := (Nat.gcd_mul_left _ _ _).symm
    _ = ((q/d)*d).gcd ((q/d)*g) := by
      rw [Nat.mul_div_cancel' hg, Nat.div_mul_cancel hd, Nat.mul_comm g (q/d)]
    _ = _ := Nat.gcd_mul_left _ _ _

end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
open Finset
noncomputable section

theorem gcd_weighted_conductors {d X T : ℕ} (hd : 0 < d)
    (K : Finset ℕ) (hK : K ⊆ Ioc 0 X)
    (ht : ∀ v ∈ Ioc 0 X, v.divisors.card ≤ T) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ q ∈ K, ∑ g ∈ q.divisors, (d.gcd g : ℝ) *
       ∑ f ∈ (q/g).divisors, (f : ℝ)*w f) ≤
    (X*T*d.divisors.card : ℕ) * ∑ f ∈ Ioc 0 X, w f := by
  classical
  let S := Ioc 0 X
  let col (q f : ℕ) : ℝ :=
    if f ∣ q then (f : ℝ)*(∑ g ∈ (q/f).divisors, (d.gcd g : ℝ))*w f else 0
  have per_q (q : ℕ) (hq : q ∈ K) :
      (∑ g ∈ q.divisors, (d.gcd g : ℝ) * ∑ f ∈ (q/g).divisors, (f : ℝ)*w f) =
        ∑ f ∈ S, col q f := by
    obtain ⟨qp,qX⟩ := mem_Ioc.mp (hK hq)
    have expandG (g : ℕ) (hg : g ∈ q.divisors) :
        (q/g).divisors = S.filter (fun f => f ∣ q/g) := by
      have gp := Nat.pos_of_mem_divisors hg
      have sp := Nat.div_pos (Nat.divisor_le hg) gp
      ext f
      constructor
      · intro h
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.divisor_le h).trans ((Nat.div_le_self ..).trans qX)⟩, Nat.dvd_of_mem_divisors h⟩
      · intro h
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, sp.ne'⟩
    calc
      _ = ∑ g ∈ q.divisors, ∑ f ∈ S,
          if f ∣ q/g then (d.gcd g : ℝ)*((f:ℝ)*w f) else 0 := by
        refine sum_congr rfl fun g hg => ?_
        rw [expandG g hg, mul_sum, sum_filter]
      _ = ∑ f ∈ S, ∑ g ∈ q.divisors,
          if f ∣ q/g then (d.gcd g : ℝ)*((f:ℝ)*w f) else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl fun f hf => ?_
        rw [← sum_filter]
        by_cases fd : f ∣ q
        · have sf := Nat.div_pos (Nat.le_of_dvd qp fd) (mem_Ioc.mp hf).1
          have eqn : (q.divisors.filter (fun g => f ∣ q/g)) = (q/f).divisors := by
            ext g
            constructor
            · intro mem
              obtain ⟨hg,hf'⟩ := mem_filter.mp mem
              exact Nat.mem_divisors.mpr ⟨Nat.dvd_div_of_mul_dvd_right
                (Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hg) hf'), sf.ne'⟩
            · intro mem
              have mul := Nat.mul_dvd_of_dvd_div fd (Nat.dvd_of_mem_divisors mem)
              exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_mul_left g f).trans mul,qp.ne'⟩,
                Nat.dvd_div_of_mul_dvd_right mul⟩
          rw [eqn]
          simp only [col, ite_eq_left fd, ← sum_mul]
          ring
        · have empty : (q.divisors.filter (fun g => f ∣ q/g)) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro g hg
            obtain ⟨gd, fe⟩ := mem_filter.mp hg
            exact fd ((Nat.dvd_mul_left f g).trans
              (Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors gd) fe))
          simp [col, fd, empty]
  calc
    _ = ∑ f ∈ S, ∑ q ∈ K, col q f := (sum_congr rfl per_q).trans sum_comm
    _ ≤ ∑ f ∈ S, ((X*T*d.divisors.card:ℕ):ℝ)*w f := by
      apply sum_le_sum
      intro f hf
      have mulCol := gcd_weighted_lifts hd (mem_Ioc.mp hf).1 K hK ht
      have realCol : (f : ℝ) *
          (∑ q ∈ K.filter (fun q => f ∣ q), ∑ g ∈ (q/f).divisors, (d.gcd g : ℝ)) ≤
          ((X*T*d.divisors.card:ℕ):ℝ) := by exact_mod_cast mulCol
      dsimp only [col]
      rw [← sum_filter, ← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right realCol (hw f)
    _ = _ := (mul_sum ..).symm

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
open Finset
noncomputable section

theorem fiber_short_factor {q g d s h k A T : ℕ} (qp : 0 < q)
    (gd : g ∣ q) (dd : d ∣ q) (hs : s = q/g) (hh : h = q/d) (hk : k = s.gcd h)
    (ht : s.divisors.card ≤ T) (U : ℝ) :
    (((A/g/k+1:ℕ):ℝ)*(k.totient:ℝ)*(A/g:ℕ)*U^2) / (s.totient:ℝ)^2 ≤
      ((A:ℝ)*h/(q:ℝ)^2)*((d.gcd g:ℝ)+(A:ℝ)/h)*(T:ℝ)^2*U^2 := by
  have gn : 0 < g := Nat.pos_of_dvd_of_pos gd qp
  have dn : 0 < d := Nat.pos_of_dvd_of_pos dd qp
  have sn : 0 < s := hs ▸ Nat.div_pos (Nat.le_of_dvd qp gd) gn
  have hn : 0 < h := hh ▸ Nat.div_pos (Nat.le_of_dvd qp dd) dn
  have kn : 0 < k := hk ▸ Nat.gcd_pos_of_pos_left h sn
  have gp : 0 < (g:ℝ) := by exact_mod_cast gn
  have sp : 0 < (s:ℝ) := by exact_mod_cast sn
  have hp : 0 < (h:ℝ) := by exact_mod_cast hn
  have kp : 0 < (k:ℝ) := by exact_mod_cast kn
  have cardinal : (k.totient:ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  have qid : (g:ℝ)*s = q := by exact_mod_cast (hs ▸ Nat.mul_div_cancel' gd : g*s=q)
  have kid : (g:ℝ)*k = h*(d.gcd g:ℝ) := by
    exact_mod_cast (show g*k = h*d.gcd g by rw [hk,hs,hh]; exact reduced_gcd_scale gd dd)
  have ag : ((A/g:ℕ):ℝ) ≤ (A:ℝ)/g := (le_div_iff₀ gp).mpr (by exact_mod_cast Nat.div_mul_le_self A g)
  have agk : ((A/g/k:ℕ):ℝ) ≤ (A:ℝ)/g/k := by
    apply (le_div_iff₀ kp).mpr
    exact (show ((A/g/k:ℕ):ℝ)*k ≤ (A/g:ℕ) by exact_mod_cast Nat.div_mul_le_self (A/g) k).trans ag
  have inverse : 1/(s.totient:ℝ) ≤ (T:ℝ)/s :=
    (B13NondividingResidueReductionProof.DyadicMixedB4WeightBudgets.inverse_totient_le_divisor_count s sn).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast ht) sp.le)
  rw [div_eq_mul_inv, ←inv_pow, ←one_div]
  calc
    _ ≤ ((A:ℝ)/g/k+1)*(k:ℝ)*((A:ℝ)/g)*U^2*((T:ℝ)/s)^2 := by
      push_cast
      gcongr
    _ = _ := by
      have did : (d.gcd g:ℝ) = g*k/h := (eq_div_iff hp.ne').mpr (by linarith [kid])
      rw [did, ←qid]
      field_simp
      ring
end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open Finset B22CoprimeSieve
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve

theorem gcd_weighted_large_sieve {d X T : ℕ} (hd : 0 < d) (hX : 0 < X)
    (K : Finset ℕ) (hK : K ⊆ Ioc 0 X) (ht : ∀ v ∈ Ioc 0 X, v.divisors.card ≤ T)
    (M : ℤ) (N : ℕ) (b : ℤ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ s : ℕ, 0 < s → s ≤ X → ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 → IsCoprime t (s:ℤ)) :
    (∑ q ∈ K, ∑ g ∈ q.divisors, ((d.gcd g : ℝ)+B) *
        ∑ χ : DirichletCharacter ℂ (q/g), (χ.conductor:ℝ) *
          ‖intervalCharacterSum b M N (q/g) χ‖^2) ≤
      (1+B)*(X*T*d.divisors.card:ℕ)*(64*((N:ℝ)+(X:ℝ)^2)*
        ∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2) := by
  have good (f : ℕ) : 0 ≤ primitiveEnergy M N f b := sum_nonneg fun _ _ => sq_nonneg _
  have lift := gcd_weighted_conductors hd K hK ht _ good
  have drop : (∑ f ∈ Ioc 0 X, primitiveEnergy M N f b) ≤
      ∑ f ∈ Icc 1 X, ((f:ℝ)/f.totient)*primitiveEnergy M N f b := by
    have same : Ioc 0 X = Icc 1 X := by ext t; simp only [mem_Ioc,mem_Icc]; omega
    rw [same]
    apply sum_le_sum
    intro f hf
    have fp : 0 < (f.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hf).1
    have wt : (1:ℝ) ≤ f/f.totient := (one_le_div fp).mpr (by exact_mod_cast Nat.totient_le f)
    exact le_mul_of_one_le_left (good f) wt
  have ls := characterLargeSieveNat M N X b hX
  have mass := drop.trans ls
  calc
    _ ≤ ∑ q ∈ K, ∑ g ∈ q.divisors, (1+B)*((d.gcd g:ℝ) *
        ∑ f ∈ (q/g).divisors, (f:ℝ)*primitiveEnergy M N f b) := by
      refine sum_le_sum fun q hq => sum_le_sum fun g hg => ?_
      have sp := Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)
      let : NeZero (q/g) := ⟨sp.ne'⟩
      rw [character_energy_at_level (q/g) M N b
        (hb _ sp ((Nat.div_le_self q g).trans (mem_Ioc.mp (hK hq)).2))]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun f _ => mul_nonneg (Nat.cast_nonneg _) (good f))
      have gcd_one : 1 ≤ (d.gcd g : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left g hd
      nlinarith [mul_nonneg hB (sub_nonneg.mpr gcd_one)]
    _ = (1+B)*∑ q ∈ K, ∑ g ∈ q.divisors, (d.gcd g:ℝ)*
        ∑ f ∈ (q/g).divisors, (f:ℝ)*primitiveEnergy M N f b := by simp_rw [mul_sum]
    _ ≤ (1+B)*(((X*T*d.divisors.card:ℕ):ℝ)*∑ f ∈ Ioc 0 X, primitiveEnergy M N f b) :=
      mul_le_mul_of_nonneg_left lift (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left mass (by positivity)
end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open Finset
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve

theorem restricted_block_moment {Q d T : ℕ} (hp : 0 < Q) (hd : 0 < d)
    {I : ℕ → Type*} (indices : (q : ℕ) → Finset (I q)) (row : (q g : ℕ) → I q → ℝ)
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q))
    (ht : ∀ v ∈ Ioc 0 (2*Q), v.divisors.card ≤ T) (A : ℕ) (U : ℝ) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hb : ∀ s : ℕ, 0 < s → s ≤ 2*Q →
      ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 → IsCoprime t (s:ℤ))
    (layer : ∀ q ∈ K, ∀ g ∈ q.divisors,
      (∑ v ∈ indices q, (row q g v)^2) ≤
        ((A:ℝ)/((q:ℝ)*d))*(T:ℝ)^2*U^2*((d.gcd g:ℝ)+(A:ℝ)*d/q)*
          ∑ χ : DirichletCharacter ℂ (q/g), (χ.conductor:ℝ)*‖intervalCharacterSum b M N (q/g) χ‖^2) :
    (∑ q ∈ K, ∑ v ∈ indices q, (∑ g ∈ q.divisors, row q g v)^2) ≤
      128*((A:ℝ)/d)*(T:ℝ)^4*(d.divisors.card:ℝ)*U^2*(1+(A:ℝ)*d/Q)*
        ((N:ℝ)+(2*(Q:ℝ))^2)*∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  let mass (q g : ℕ) := ∑ χ : DirichletCharacter ℂ (q/g),
    (χ.conductor:ℝ)*‖intervalCharacterSum b M N (q/g) χ‖^2
  let Z := (A:ℝ)*d/Q
  let C := (A:ℝ)/((Q:ℝ)*d)*(T:ℝ)^2*U^2
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have Qp : 0 < (Q:ℝ) := by exact_mod_cast hp
  have nonneg (q g : ℕ) : 0 ≤ mass q g := sum_nonneg fun _ _ => by positivity
  have Zpos : 0 ≤ Z := by dsimp [Z]; positivity
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
  have K0 : K ⊆ Ioc 0 (2*Q) := fun q hq => by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (hK hq)
    exact mem_Ioc.mpr ⟨hp.trans lo, hi⟩
  have per (q : ℕ) (hq : q ∈ K) : (∑ v ∈ indices q, (∑ g ∈ q.divisors, row q g v)^2) ≤
       (T:ℝ)*C*∑ g ∈ q.divisors, ((d.gcd g:ℝ)+Z)*mass q g := by
    have qlo : (Q:ℝ) ≤ q := by exact_mod_cast (mem_Ioc.mp (hK hq)).1.le
    have div1 : (A:ℝ)/((q:ℝ)*d) ≤ (A:ℝ)/((Q:ℝ)*d) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos Qp dp) (mul_le_mul_of_nonneg_right qlo dp.le)
    have div2 : (A:ℝ)*d/q ≤ Z :=
      div_le_div_of_nonneg_left (by positivity) Qp qlo
    calc
      _ ≤ ∑ v ∈ indices q, (q.divisors.card:ℝ)*(∑ g ∈ q.divisors, (row q g v)^2) :=
        sum_le_sum fun v _ => sq_sum_le_card_mul_sum_sq
      _ = (q.divisors.card:ℝ)* ∑ g ∈ q.divisors, ∑ v ∈ indices q, (row q g v)^2 := by
        rw [←mul_sum, sum_comm (s:=indices q)]
      _ ≤ (T:ℝ)* ∑ g ∈ q.divisors, C*(((d.gcd g:ℝ)+Z)*mass q g) := by
        apply mul_le_mul (by exact_mod_cast ht q (K0 hq)) _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        refine sum_le_sum fun g hg => (layer q hq g hg).trans ?_
        change _ ≤ C*(((d.gcd g:ℝ)+Z)*mass q g)
        rw [← mul_assoc C]
        apply mul_le_mul_of_nonneg_right _ (nonneg q g)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right div1 (sq_nonneg _)) (sq_nonneg _))
          (add_le_add_right div2 _) (by positivity) Cpos
      _ = _ := by rw [←mul_sum]; ring
  have sieve := gcd_weighted_large_sieve hd (show 0 < 2*Q by omega) K K0 ht M N b Z Zpos hb
  calc
    _ ≤ ∑ q ∈ K, (T:ℝ)*C * ∑ g ∈ q.divisors, ((d.gcd g:ℝ)+Z)*mass q g := sum_le_sum per
    _ = (T:ℝ)*C*∑ q ∈ K, ∑ g ∈ q.divisors, ((d.gcd g:ℝ)+Z)*mass q g := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left sieve (mul_nonneg (Nat.cast_nonneg _) Cpos)).trans_eq (by
      dsimp [C,Z]
      push_cast
      field_simp
      ring)
end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open Finset GoldbachB22CoprimeCharacter GoldbachB22ResonantCoset
open B13NondividingResidueReductionProof.B22CoprimeShort
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
open scoped Classical

def restrictionRow {q h : ℕ} (hh : h ∣ q) (S : Finset ℕ) (a : ℕ → ℂ)
    (C : (g : ℕ) → Finset (DirichletCharacter ℂ (q/g))) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (g : ℕ) (v : (ZMod.unitsMap hh).ker →* ℂˣ) : ℝ :=
  if hg : g ∈ q.divisors then
    let : NeZero (q/g) := ⟨(Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)).ne'⟩
    ∑ χ ∈ (C g).filter (fun χ => restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh χ = v),
      ‖modeCoeff χ * shortSum (reducedSupport S q g) (fun m => a (m*g)) χ *
        intervalCharacterSum b M N (q/g) χ‖
  else 0

set_option maxHeartbeats 1600000 in
theorem actual_layer {q g d h A T : ℕ} (qp : 0 < q) (dd : d ∣ q)
    (hh : h ∣ q) (he : h = q/d) (hg : g ∈ q.divisors) (ht : (q/g).divisors.card ≤ T)
    (idx : Finset ((ZMod.unitsMap hh).ker →* ℂˣ)) (S : Finset ℕ) (a : ℕ → ℂ)
    (C : (g : ℕ) → Finset (DirichletCharacter ℂ (q/g))) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hS : S ⊆ Ioc 0 A) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U) :
    (∑ v ∈ idx, (restrictionRow hh S a C M N b g v)^2) ≤
    ((A:ℝ)/((q:ℝ)*d))*(T:ℝ)^2*U^2*((d.gcd g:ℝ)+(A:ℝ)*d/q)*
      ∑ χ : DirichletCharacter ℂ (q/g), (χ.conductor:ℝ)*‖intervalCharacterSum b M N (q/g) χ‖^2 := by
  let : NeZero q := ⟨qp.ne'⟩
  let : NeZero (q/g) := ⟨(Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)).ne'⟩
  let B := intervalCharacterSum b M N (q/g)
  let label := restricted (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg)) hh
  let P := ((A:ℝ)/((q:ℝ)*d))*(T:ℝ)^2*U^2*((d.gcd g:ℝ)+(A:ℝ)*d/q)
  have Ppos : 0 ≤ P := by dsimp [P]; positivity
  have row_def (v : (ZMod.unitsMap hh).ker →* ℂˣ) :
      restrictionRow hh S a C M N b g v =
      ∑ χ ∈ (C g).filter (fun χ => label χ = v), ‖modeCoeff χ *
        shortSum (reducedSupport S q g) (fun m => a (m*g)) χ * B χ‖ := by
    unfold restrictionRow
    rw [dite_eq_left hg]
    refine sum_congr ?_ (fun χ _ => rfl)
    ext χ
    simp only [mem_filter,label]
  have bound (v : (ZMod.unitsMap hh).ker →* ℂˣ) :
      (restrictionRow hh S a C M N b g v)^2 ≤ P*longMass ((C g).filter (fun χ => label χ=v)) B := by
    by_cases mem : ((C g).filter (fun χ => label χ = v)).Nonempty
    · obtain ⟨χ₀,hχ⟩ := mem
      let k := (q/g).gcd h
      have cauchy := restricted_coefficient_square hg hh χ₀ S hS a U ha B
        ((C g).filter (fun χ => label χ = v)) (fun χ hχ' => ((mem_filter.mp hχ').2).trans ((mem_filter.mp hχ).2).symm)
      have factor := fiber_short_factor (A:=A) qp (Nat.dvd_of_mem_divisors hg) dd rfl he (rfl : k = _) ht U
      have dp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos dd qp
      have qr : 0 < (q:ℝ) := by exact_mod_cast qp
      have hind : (h:ℝ)*(d:ℝ)=q := by exact_mod_cast (he ▸ Nat.div_mul_cancel dd : h*d=q)
      have hp0 : 0 < (h:ℝ) := by exact_mod_cast (he ▸ Nat.div_pos (Nat.le_of_dvd qp dd) (Nat.pos_of_dvd_of_pos dd qp) : 0<h)
      have fix : ((A:ℝ)*h/(q:ℝ)^2)*((d.gcd g:ℝ)+(A:ℝ)/h)*(T:ℝ)^2*U^2 = P := by
        dsimp [P]
        rw [←hind]
        field_simp
      rw [fix] at factor
      have hm : 0 ≤ longMass ((C g).filter (fun χ => label χ = v)) B :=
        sum_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      rw [row_def]
      exact cauchy.trans (mul_le_mul_of_nonneg_right factor hm)
    · have empty := not_nonempty_iff_eq_empty.mp mem
      rw [row_def, empty]
      simp [longMass]
  calc
    _ ≤ ∑ v ∈ idx, P*longMass ((C g).filter (fun χ => label χ=v)) B := sum_le_sum (fun v _ => bound v)
    _ = P*∑ χ ∈ (C g).filter (fun χ => label χ ∈ idx), (χ.conductor:ℝ)*‖B χ‖^2 := by
      rw [←mul_sum]
      congr 1
      exact sum_fiberwise_eq_sum_filter (C g) idx label _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun χ => by positivity) Ppos

theorem actual_block_moment {Q d T : ℕ} (hp : 0 < Q) (hd : 0 < d) (h : ℕ → ℕ)
    (hh : ∀ q, h q ∣ q) (idx : (q : ℕ) → Finset ((ZMod.unitsMap (hh q)).ker →* ℂˣ))
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q)) (dd : ∀ q ∈ K, d ∣ q) (he : ∀ q ∈ K, h q = q/d)
    (ht : ∀ v ∈ Ioc 0 (2*Q), v.divisors.card ≤ T) (A : ℕ) (S : Finset ℕ) (a : ℕ → ℂ)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g))) (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (hS : S ⊆ Ioc 0 A) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (hb : ∀ s : ℕ, 0 < s → s ≤ 2*Q →
      ∀ t ∈ Ioc M (M+(N:ℤ)), b t ≠ 0 → IsCoprime t (s:ℤ)) :
    (∑ q ∈ K, ∑ v ∈ idx q, (∑ g ∈ q.divisors, restrictionRow (hh q) S a (C q) M N b g v)^2) ≤
      128*((A:ℝ)/d)*(T:ℝ)^4*(d.divisors.card:ℝ)*U^2*(1+(A:ℝ)*d/Q)*
        ((N:ℝ)+(2*(Q:ℝ))^2)*∑ t ∈ Ioc M (M+(N:ℤ)), ‖b t‖^2 := by
  apply restricted_block_moment hp hd idx _ K hK ht A U M N b hb
  intro q hq g hg
  obtain ⟨Qq,qX⟩ := mem_Ioc.mp (hK hq)
  exact actual_layer (hp.trans Qq) (dd q hq) (hh q) (he q hq) hg
    (ht _ (mem_Ioc.mpr ⟨Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg),
      (Nat.div_le_self ..).trans qX⟩)) (idx q) S a (C q) M N b hS U ha

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open Finset B22CoprimeSieve

def quotient (n q : ℕ) := q/(q.gcd n)
theorem quotient_dvd (n q : ℕ) : quotient n q ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n)

theorem prime_block_for_gcd {n Q d T : ℕ} (hp : 0 < Q) (hd : 0 < d)
    (idx : (q : ℕ) → Finset ((ZMod.unitsMap (quotient_dvd n q)).ker →* ℂˣ))
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q)) (stratum : ∀ q ∈ K, q.gcd n = d)
    (ht : ∀ v ∈ Ioc 0 (2*Q), v.divisors.card ≤ T) (A : ℕ) (S : Finset ℕ) (a : ℕ → ℂ)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g)))
    (hS : S ⊆ Ioc 0 A) (U : ℝ) (ha : ∀ m ∈ S, ‖a m‖ ≤ U)
    (R P : ℕ) (hR : 2*Q ≤ R) (hP : P ≤ n) (e : ℤ → ℂ) (he : ∀ t, ‖e t‖=1) :
    (∑ q ∈ K, ∑ v ∈ idx q, (∑ g ∈ q.divisors, restrictionRow (quotient_dvd n q)
      S a (C q) 0 P (primeLogTwist R e) g v)^2) ≤
      128*((A:ℝ)/d)*(T:ℝ)^4*(d.divisors.card:ℝ)*U^2*(1+(A:ℝ)*d/Q)*
        ((P:ℝ)+(2*(Q:ℝ))^2)*((P:ℝ)*(Real.log n)^2) := by
  have bounded := actual_block_moment hp hd (quotient n) (quotient_dvd n) idx K hK
    (fun q hq => (stratum q hq) ▸ Nat.gcd_dvd_left q n)
    (fun q hq => by simp only [quotient,stratum q hq]) ht A S a C 0 P (primeLogTwist R e)
    hS U ha (primeLogTwist_unit_support Q R hR P e)
  exact bounded.trans (mul_le_mul_of_nonneg_left (primeLogTwist_energy R P n hP e he) (by positivity))

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open Finset OAI.LargePrimeGaps GoldbachB22ResonantCompletion GoldbachB22RowCompletion B22CoprimeSieve
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve

def completedShort (n U L P : ℕ) (β t : ℝ) (a : ℕ) : ℂ :=
  shortWeight U L a * rowKernel (waveWeight a β) (min P (n/a)) t

def completedLong (n U : ℕ) (t : ℝ) := primeLogTwist (max n.sqrt U) (fun p => bvExp ((p:ℝ)*t))

def completionEnvelope (A P : ℕ) (β t : ℝ) : ℝ :=
  prefixMajorant P t * (1 + (P:ℝ)*(2*Real.pi*A*|β|))

theorem completedLong_at (n U p : ℕ) (t : ℝ) :
    completedLong n U t (p:ℤ) = longWeight n U p * bvExp ((p:ℝ)*t) := by
  unfold completedLong primeLogTwist longWeight
  simp only [Int.natCast_nonneg, Int.toNat_natCast, true_and, max_lt_iff, Int.cast_natCast]
  by_cases h : n.sqrt < p ∧ U < p ∧ p.Prime
  · simp [h,h.2.2,h.1,h.2.1]
  · have he : ¬((n.sqrt < p ∧ U < p) ∧ p.Prime) := fun z => h ⟨z.1.1,z.1.2,z.2⟩
    simp [h,he]

theorem completedShort_norm {n U L A P T : ℕ} {β t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hdiv : ∀ a ∈ Ioc 0 A, a.divisors.card ≤ T) {a : ℕ} (ha : a ∈ Ioc 0 A) :
    ‖completedShort n U L P β t a‖ ≤ (T:ℝ)*completionEnvelope A P β t := by
  have hα : ‖shortWeight U L a‖ ≤ (T:ℝ) := by
    unfold shortWeight
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (GoldbachTransitionSquare.abs_lowMoebiusWeight_le U a).trans (by exact_mod_cast hdiv a ha)
    · simp
  have wave : waveWeight a β = fun j => (bvExp ((a:ℝ)*β))^(j+1) := by
    funext j
    rw [waveWeight, ←bvExp_nat_mul]
    congr 1
    ring
  have step : ‖bvExp ((a:ℝ)*β)-1‖ ≤ 2*Real.pi*A*|β| := by
    have inc := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*((a:ℝ)*β))
    have first : ‖bvExp ((a:ℝ)*β)-1‖ ≤ 2*Real.pi*a*|β| := by
      simpa only [bvExp,Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a), abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_assoc] using inc
    exact first.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (mem_Ioc.mp ha).2) (by positivity)) (abs_nonneg _))
  unfold completedShort
  rw [norm_mul, wave]
  refine mul_le_mul hα ((rowKernel_le _ (norm_bvExp _) (min_le_left P (n/a)) ht).trans ?_)
    (norm_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg _)) 1)
    (prefixMajorant_positive P t).le

theorem completed_prime_block {n Q d T : ℕ} (hp : 0 < Q) (hd : 0 < d)
    (idx : (q : ℕ) → Finset ((ZMod.unitsMap (quotient_dvd n q)).ker →* ℂˣ))
    (K : Finset ℕ) (hK : K ⊆ Ioc Q (2*Q)) (stratum : ∀ q ∈ K, q.gcd n = d)
    (hdiv : ∀ v ∈ Ioc 0 (2*Q), v.divisors.card ≤ T) (U L A P : ℕ)
    (hA : A ≤ 2*Q) (hP : P ≤ n) (size : 2*Q ≤ n.sqrt)
    (C : (q g : ℕ) → Finset (DirichletCharacter ℂ (q/g)))
    (β t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ q ∈ K, ∑ v ∈ idx q, (∑ g ∈ q.divisors, restrictionRow (quotient_dvd n q)
      (Ioc 0 A) (completedShort n U L P β t) (C q) 0 P (completedLong n U t) g v)^2) ≤
      (completionEnvelope A P β t)^2 *
        (128*((A:ℝ)/d)*(T:ℝ)^6*(d.divisors.card:ℝ)*(1+(A:ℝ)*d/Q)*
        ((P:ℝ)+(2*(Q:ℝ))^2)*((P:ℝ)*(Real.log n)^2)) := by
  have hshort : ∀ m ∈ Ioc 0 A, ‖completedShort n U L P β t m‖ ≤ (T:ℝ)*completionEnvelope A P β t :=
    fun m hm => completedShort_norm ht (fun a ha => hdiv a ((Ioc_subset_Ioc_right hA) ha)) hm
  have prime := prime_block_for_gcd hp hd idx K hK stratum hdiv A (Ioc 0 A)
    (completedShort n U L P β t) C Subset.rfl _ hshort (max n.sqrt U) P (size.trans (le_max_left ..)) hP
    (fun p => bvExp ((p:ℝ)*t)) (fun p => norm_bvExp _)
  exact prime.trans_eq (by ring)

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22GcdBridge
noncomputable section
open MeasureTheory
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve

theorem envelope_nonneg (A P : ℕ) (β t : ℝ) : 0 ≤ completionEnvelope A P β t :=
  mul_nonneg (prefixMajorant_positive P t).le (by positivity)

theorem envelope_continuous (A P : ℕ) (β : ℝ) : Continuous (completionEnvelope A P β) :=
  (prefixMajorant_continuous P).mul continuous_const

theorem integral_completionEnvelope (A P : ℕ) (β : ℝ) :
    (∫ t in (0:ℝ)..1, completionEnvelope A P β t) ≤
      8*Real.log ((P:ℝ)+2)*(1+2*Real.pi*A*P*|β|) := by
  unfold completionEnvelope
  rw [intervalIntegral.integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (integral_prefixMajorant_le P) (by positivity)).trans_eq ?_
  ring

theorem integral_completionEnvelope_on_arc {n Q A P : ℕ} (hn : 0<n) (hQ : 0<Q)
    (hAP : A*P ≤ 2*n) (β H : ℝ) (hβ : |β| ≤ H/((n:ℝ)*Q)) :
    (∫ t in (0:ℝ)..1, completionEnvelope A P β t) ≤
      8*Real.log ((P:ℝ)+2)*(1+4*Real.pi*H/Q) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have size : (A:ℝ)*P ≤ 2*n := by exact_mod_cast hAP
  have estimate : ((A:ℝ)*P)*|β| ≤ 2*H/Q := by
    calc
      _ ≤ (2*n)*|β| := mul_le_mul_of_nonneg_right size (abs_nonneg _)
      _ ≤ (2*n)*(H/((n:ℝ)*Q)) := mul_le_mul_of_nonneg_left hβ (by positivity)
      _ = _ := by field_simp
  refine (integral_completionEnvelope A P β).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P]))))
  apply add_le_add_right
  calc
    _ = (2*Real.pi)*(((A:ℝ)*P)*|β|) := by ring
    _ ≤ (2*Real.pi)*(2*H/Q) := mul_le_mul_of_nonneg_left estimate (by positivity)
    _ = _ := by ring

end
end GoldbachB22GcdBridge
end

section
namespace GoldbachB22ResonantTrace
noncomputable section
open GoldbachB22CoprimeCharacter GoldbachB22GcdBridge GoldbachB22ResonantSums
open Finset
open scoped Classical
local instance unitsFinite (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem restricted_inverse {q r s h d v : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (hr : r ∣ q) (hs : s ∣ q) (hh : h∣q) (qh : q=d*h)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hne : productTrace hr hs (d*v) χ ψ ≠ 0) :
    restricted hr hh χ = (restricted hs hh ψ)⁻¹ := by
  have through := trace_factors hr hs qh χ ψ hne
  have kerTest := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hh).mp through
  ext1 z
  have val := MonoidHom.mem_ker.mp (kerTest z.property)
  change ((DirichletCharacter.changeLevel hr χ)*(DirichletCharacter.changeLevel hs ψ)).toUnitHom z.val = 1 at val
  have prod := MulChar.equivToUnitHom_mul_apply (DirichletCharacter.changeLevel hr χ)
    (DirichletCharacter.changeLevel hs ψ) z.val
  change ((DirichletCharacter.changeLevel hr χ)*(DirichletCharacter.changeLevel hs ψ)).toUnitHom z.val =
    (DirichletCharacter.changeLevel hr χ).toUnitHom z.val * (DirichletCharacter.changeLevel hs ψ).toUnitHom z.val at prod
  rw [prod] at val
  exact (eq_inv_iff_mul_eq_one).2 val

def fiberMass {q h : ℕ} [NeZero q] (hh : h∣q) (L : TraceLayer q)
    (v : (ZMod.unitsMap hh).ker →* ℂˣ) : ℝ :=
  ∑ χ ∈ L.mask.filter (fun χ => restricted L.dvdLevel hh χ = v),
    ‖L.coefficient χ‖

theorem trace_two_groups {q d h v : ℕ} [NeZero q] (hh : h∣q) (qh : q=d*h)
    (hn : 0<d*v) (L R : TraceLayer q) (J : Finset ((ZMod.unitsMap hh).ker →* ℂˣ))
    (covers : ∀ χ ∈ L.mask, restricted L.dvdLevel hh χ ∈ J) :
    ‖∑ u : (ZMod q)ˣ, L.value u * R.value u * ZMod.stdAddChar ((-(↑(d*v:ℕ):ZMod q))*(u:ZMod q))‖ ≤
    (((d*v).divisors.card:ℝ)*Real.sqrt ((q:ℝ)*(d*v).gcd q)) *
      ∑ l ∈ J, fiberMass hh L l * fiberMass hh R l⁻¹ := by
  let a := restricted L.dvdLevel hh
  let b := fun χ => (restricted R.dvdLevel hh χ)⁻¹
  let C := ((d*v).divisors.card:ℝ)*Real.sqrt ((q:ℝ)*(d*v).gcd q)
  change ‖∑ u : (ZMod q)ˣ, modeMixture L.dvdLevel L.mask L.coefficient u *
    modeMixture R.dvdLevel R.mask R.coefficient u * _‖ ≤ _
  rw [pair_expand]
  have form := matched_sum L.mask R.mask J a b (fun χ => ‖L.coefficient χ‖)
    (fun ψ => ‖R.coefficient ψ‖)
    (fun χ ψ => (L.coefficient χ * R.coefficient ψ)*productTrace L.dvdLevel R.dvdLevel (d*v) χ ψ)
    covers (C:=C) (by
      intro χ _ ψ _ diff
      have z : productTrace L.dvdLevel R.dvdLevel (d*v) χ ψ=0 :=
        by_contra fun nz => diff (restricted_inverse _ _ hh qh χ ψ nz)
      rw [z,mul_zero]) (by
      intro χ _ ψ _ _
      rw [norm_mul,norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (trace_gcd_bound _ _ hn χ ψ) (by positivity))
  refine form.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro l _
  have invol (e : (ZMod.unitsMap hh).ker →* ℂˣ) : e⁻¹⁻¹=e := by
    ext1 x
    change ((e x)⁻¹)⁻¹=e x
    exact inv_inv _
  have filters : R.mask.filter (fun ψ => (restricted R.dvdLevel hh ψ)⁻¹ = l) =
      R.mask.filter (fun ψ => restricted R.dvdLevel hh ψ=l⁻¹) := by
    apply filter_congr
    intro ψ _
    constructor
    · intro e
      rw [←e, invol]
    · intro e
      rw [e, invol]
  simp only [mass, fiberMass, a, b, filters]


end
end GoldbachB22ResonantTrace
end

section
namespace GoldbachB22ResonantTrace
noncomputable section
open Finset GoldbachB22CoprimeCharacter GoldbachB22GcdBridge
open scoped Classical
local instance allUnits (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem trace_layer_families {q d h v : ℕ} [NeZero q] (hh : h∣q) (qh : q=d*h)
    (hn : 0<d*v) {ι κ : Type*} (G : Finset ι) (H : Finset κ)
    (L : ι→TraceLayer q) (R : κ→TraceLayer q) (J : Finset ((ZMod.unitsMap hh).ker →* ℂˣ))
    (covers : ∀ i∈G, ∀ χ∈(L i).mask, restricted (L i).dvdLevel hh χ ∈ J) :
    ‖∑ u : (ZMod q)ˣ, (∑ i∈G,(L i).value u) * (∑ j∈H,(R j).value u) *
        ZMod.stdAddChar ((-(↑(d*v:ℕ):ZMod q))*(u:ZMod q))‖ ≤
      (((d*v).divisors.card:ℝ)*Real.sqrt ((q:ℝ)*(d*v).gcd q)) *
        ∑ ξ∈J, (∑ i∈G, fiberMass hh (L i) ξ)*(∑ j∈H, fiberMass hh (R j) ξ⁻¹) := by
  let W (u : (ZMod q)ˣ) := ZMod.stdAddChar ((-(↑(d*v:ℕ):ZMod q))*(u:ZMod q))
  let C := ((d*v).divisors.card:ℝ)*Real.sqrt ((q:ℝ)*(d*v).gcd q)
  have expand :
      (∑ u : (ZMod q)ˣ, (∑ i∈G, (L i).value u)*(∑ j∈H,(R j).value u)*W u) =
      ∑ i∈G, ∑ j∈H, ∑ u : (ZMod q)ˣ,(L i).value u*(R j).value u*W u := by
    calc
      _ = ∑ u : (ZMod q)ˣ, ∑ i∈G, ∑ j∈H,(L i).value u*(R j).value u*W u := by
        apply sum_congr rfl
        intro u _
        rw [sum_mul_sum]
        simp only [sum_mul]
      _ = ∑ i∈G, ∑ u : (ZMod q)ˣ, ∑ j∈H, (L i).value u*(R j).value u*W u := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  change ‖∑ u : (ZMod q)ˣ, _*_*W u‖ ≤ C*_
  rw [expand]
  refine ((norm_sum_le ..).trans (sum_le_sum (fun i hi => (norm_sum_le ..).trans (sum_le_sum
    (fun j hj => trace_two_groups hh qh hn (L i) (R j) J (covers i hi)))))).trans_eq ?_
  let z (i : ι) (j : κ) (ξ : (ZMod.unitsMap hh).ker →* ℂˣ) :=
    fiberMass hh (L i) ξ * fiberMass hh (R j) ξ⁻¹
  change (∑ i∈G, ∑ j∈H, C*(∑ ξ∈J, z i j ξ)) = _
  simp only [←mul_sum]
  congr 1
  calc
    _ = ∑ i∈G, ∑ ξ∈J, ∑ j∈H, z i j ξ := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ ξ∈J, ∑ i∈G, ∑ j∈H, z i j ξ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => (sum_mul_sum ..).symm


end
end GoldbachB22ResonantTrace
end

section
namespace GoldbachB22ResonantGeometry
noncomputable section
open Finset MeasureTheory TypeTwoDiagonal GoldbachTransitionSquare
local instance finiteU (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem node_sum_units {B D : ℕ} (hb : 1≤B) {Z : Type*} [AddCommMonoid Z]
    (F : ℕ×ℕ→Z) :
    (∑ c∈nodes B D,F c) = ∑ q∈Ioc B D, ∑ u : (ZMod q)ˣ, F (q,(u:ZMod q).val) := by
  classical
  have cover : ∀ c∈nodes B D, c.1∈Ioc B D := by
    intro c hc
    obtain ⟨hc,gt⟩ := mem_filter.mp hc
    exact mem_Ioc.mpr ⟨gt,(center_info hc).2.1⟩
  rw [←sum_fiberwise_of_maps_to cover F]
  refine sum_congr rfl fun q hq => ?_
  have hq1 := hb.trans_lt (mem_Ioc.mp hq).1
  let : NeZero q := ⟨by omega⟩
  let f (u : (ZMod q)ˣ) := (q,(u:ZMod q).val)
  have eqn : (nodes B D).filter (fun c => c.1=q) = univ.image f := by
    ext c
    constructor
    · intro hc
      obtain ⟨hc,eqn⟩ := mem_filter.mp hc
      obtain ⟨mem,gt⟩ := mem_filter.mp hc
      obtain ⟨hp,hd,ha,cp⟩ := center_info mem
      have lt : c.2 < c.1 := by
        apply lt_of_le_of_ne ha
        intro same
        rw [same] at cp
        simp at cp
        omega
      subst q
      refine mem_image.mpr ⟨ZMod.unitOfCoprime c.2 cp,mem_univ _,?_⟩
      simp [f,ZMod.val_natCast_of_lt lt]
    · rintro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,(mem_Ioc.mp hq).1⟩,rfl⟩
      exact center_mem (by omega) (mem_Ioc.mp hq).2 (ZMod.val_lt _).le (ZMod.val_coe_unit_coprime u)
  rw [eqn,sum_image]
  intro u _ v _ he
  apply Units.ext
  have vals := congrArg Prod.snd he
  change (u:ZMod q).val = (v:ZMod q).val at vals
  simpa using congrArg (fun m : ℕ => (m:ZMod q)) vals

def signedAt (n q : ℕ) (W V : ℝ→ℂ) (β : ℝ) : ℂ :=
  ∑ u : (ZMod q)ˣ,
    let x := β + ((u:ZMod q).val:ℝ)/q
    W x * V x * GoldbachTransitionSquare.phase (-(n:ℝ)*x)

theorem signedAt_cont (n q : ℕ) {W V : ℝ→ℂ} (w : Continuous W) (v : Continuous V) :
    Continuous (signedAt n q W V) := by
  unfold signedAt
  apply continuous_finsetSum
  intro u _
  apply Continuous.mul ((w.comp (continuous_id.add continuous_const)).mul (v.comp (continuous_id.add continuous_const)))
  unfold GoldbachTransitionSquare.phase
  fun_prop

theorem signed_shell {n H B D : ℕ} (hb : 1≤B) (bd : B≤D) (size : (H:ℝ)/n<1)
    (sep : 2*(D:ℝ)*((H:ℝ)/n)<1) (W V : ℝ→ℂ) (w : Continuous W) (v : Continuous V) :
    (∫ t in (0:ℝ)..1, (wide n D H \ wide n B H).indicator
      (fun x => W x*V x*GoldbachTransitionSquare.phase (-(n:ℝ)*x)) t) =
    ∑ q∈Ioc B D, ∫ β in -((H:ℝ)/n/q)..((H:ℝ)/n/q), signedAt n q W V β := by
  have pc : Continuous (fun x : ℝ => GoldbachTransitionSquare.phase (-(n:ℝ)*x)) := by unfold GoldbachTransitionSquare.phase; fun_prop
  rw [shell_integral hb bd size sep (fun x => W x*V x*GoldbachTransitionSquare.phase (-(n:ℝ)*x)) ((w.mul v).mul pc),node_sum_units hb]
  apply sum_congr rfl
  intro q _
  unfold signedAt
  rw [intervalIntegral.integral_finsetSum]
  · rfl
  · intro u _
    exact (((w.mul v).mul pc).comp (continuous_id.add continuous_const)).intervalIntegrable _ _

end
end GoldbachB22ResonantGeometry
end

section
namespace GoldbachB22ResonantRectangle
open Finset MeasureTheory OAI.LargePrimeGaps GoldbachB22ResonantCompletion GoldbachB22RowCompletion
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve
noncomputable section

theorem numerator_coprime {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (u:ZMod q).val.Coprime q := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  simpa only [ZMod.natCast_zmod_val] using u.isUnit

theorem numerator_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ZMod.unitOfCoprime (u:ZMod q).val (numerator_coprime u) = u := by
  apply Units.ext
  simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

theorem short_integrand_rectangle {q : ℕ} [NeZero q] (n A P : ℕ) (u : (ZMod q)ˣ)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 A) (a b : ℕ → ℂ) (β t : ℝ)
    (ha : ∀ m ∈ Ioc 0 A, m ∉ S → a m = 0) :
    (∑ k ∈ range P, b (k+1) *
      (rowKernel (waveWeight (k+1) β) (min A (n/(k+1))) t *
        finiteTwistedSum A (numeratorWeight (q:=q) (u:ZMod q).val (k+1) a) t)) =
    rectangle S (twistInput a t) P (fun p => windowInput n A β t b p.toNat) u := by
  let r := (u:ZMod q).val
  let w := windowInput n A β t b
  let c := twistInput a t
  have supp (m : ℕ) (hm : m ∈ Ioc 0 A) (hn : m ∉ S) : c m = 0 := by simp [c,twistInput,ha m hm hn]
  have hr := rectangle_range r A P (numerator_coprime u) c (fun p => w p.toNat)
  simp only [Int.toNat_natCast, r, numerator_unit] at hr
  refine Eq.trans ?_ (hr.symm.trans (supported_rectangle S hS c P _ u supp).symm)
  refine sum_congr rfl fun k _ => ?_
  rw [expanded_polynomial]
  dsimp only [c,w,twistInput,windowInput,rationalPhase]
  rw [mul_assoc]

theorem short_support (U L A : ℕ) : ∀ m ∈ Ioc 0 A, m ∉ Ioc L A → shortWeight U L m = 0 := by
  intro m hm hn
  have nope : ¬ L < m := fun hl => hn (mem_Ioc.mpr ⟨hl,(mem_Ioc.mp hm).2⟩)
  simp [shortWeight,nope]

theorem long_units {q : ℕ} [NeZero q] (n U P : ℕ) (cap : q ≤ n.sqrt) :
    ∀ p ∈ Ioc 0 P, longWeight n U p ≠ 0 → p.Coprime q := by
  intro p _ hn
  by_cases h : n.sqrt < p ∧ U < p ∧ p.Prime
  · exact h.2.2.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le_of_gt (cap.trans_lt h.1)) (Nat.le_of_dvd (NeZero.pos q) hd))
  · exact False.elim (hn (by unfold longWeight; rw [ite_eq_right h]))

theorem core_short_integrand_rectangle {q : ℕ} [NeZero q] (n U L A P : ℕ)
    (u : (ZMod q)ˣ) (β t : ℝ) :
    (∑ k ∈ range P, longWeight n U (k+1) *
      (rowKernel (waveWeight (k+1) β) (min A (n/(k+1))) t *
        finiteTwistedSum A (numeratorWeight (q:=q) (u:ZMod q).val (k+1) (shortWeight U L)) t)) =
    rectangle (Ioc L A) (twistInput (shortWeight U L) t) P
      (fun p => windowInput n A β t (longWeight n U) p.toNat) u :=
  short_integrand_rectangle n A P u _ (Ioc_subset_Ioc_left (Nat.zero_le L)) _ _ β t (short_support U L A)

theorem core_layers {q : ℕ} [NeZero q] (n U L A P : ℕ) (cap : q ≤ n.sqrt)
    (u : (ZMod q)ˣ) (β : ℝ) :
    coreBlock n U L A P (((u:ZMod q).val:ℝ)/q+β) =
      ∫ t in (0:ℝ)..1, layerTotal (Ioc L A) (twistInput (shortWeight U L) t) P
        (windowInput n A β t (longWeight n U)) u := by
  simpa only [coreBlock, numerator_unit] using
    complete_short_layers n A P (u:ZMod q).val (numerator_coprime u) (Ioc L A)
      (Ioc_subset_Ioc_left (Nat.zero_le L)) (shortWeight U L) (longWeight n U) β
      (short_support U L A) (long_units n U P cap)

end
end GoldbachB22ResonantRectangle
end

section
namespace GoldbachB22ResonantRectangle
open Finset MeasureTheory OAI.LargePrimeGaps GoldbachB22ResonantCompletion GoldbachB22RowCompletion
open GoldbachB22GcdBridge
open B13NondividingResidueReductionProof.DyadicMixedB4Fourier
noncomputable section

def completedRows {q : ℕ} [NeZero q] (n U L A P : ℕ) (β t : ℝ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ g ∈ q.divisors.attach, (levelLayer q g.1 (Nat.dvd_of_mem_divisors g.2) (Ioc 0 A)
    (completedShort n U L P β t) P (completedLong n U t)).value u

theorem completedLong_extend (n U : ℕ) (t : ℝ) :
    (fun p : ℤ => twistInput (longWeight n U) t p.toNat) = completedLong n U t := by
  funext z
  cases z with
  | ofNat p => exact (completedLong_at n U p t).symm
  | negSucc p => simp [completedLong,B22CoprimeSieve.primeLogTwist,twistInput,longWeight]

theorem core_integral_completedRows {q : ℕ} [NeZero q] (n U L A P : ℕ) (cap : q ≤ n.sqrt)
    (u : (ZMod q)ˣ) (β : ℝ) :
    coreBlock n U L A P (((u:ZMod q).val:ℝ)/q+β) =
      ∫ t in (0:ℝ)..1, completedRows n U L A P β t u := by
  have block := complete_long_layers n A P (u:ZMod q).val (numerator_coprime u)
    (Ioc 0 A) Subset.rfl (shortWeight U L) (longWeight n U) β (fun _ hm hn => (hn hm).elim)
    (long_units n U P cap)
  rw [numerator_unit] at block
  apply block.trans
  apply intervalIntegral.integral_congr
  intro t _
  change layerTotal _ _ _ _ u = _
  unfold layerTotal completedRows
  rw [completedLong_extend]
  rfl

theorem completedRows_rectangle {q : ℕ} [NeZero q] (n U L A P : ℕ) (cap : q ≤ n.sqrt)
    (u : (ZMod q)ˣ) (β t : ℝ) :
    completedRows n U L A P β t u =
    rectangle (Ioc 0 A) (completedShort n U L P β t) P (completedLong n U t) u := by
  apply Eq.symm
  apply rectangle_eq_layers
  intro p hp hn
  rw [completedLong_at] at hn
  exact long_units n U P cap p hp (left_ne_zero_of_mul hn)

theorem completedRows_continuous {q : ℕ} [NeZero q] (n U L A P : ℕ) (cap : q ≤ n.sqrt)
    (u : (ZMod q)ˣ) (β : ℝ) :
    Continuous (fun t => completedRows n U L A P β t u) := by
  simp_rw [completedRows_rectangle n U L A P cap u β]
  unfold rectangle
  have cs (m : ℕ) : Continuous (fun t => completedShort n U L P β t m) := by
    unfold completedShort rowKernel
    exact continuous_const.mul (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_mode _).star))
  have cl (p : ℕ) : Continuous (fun t => completedLong n U t (p:ℤ)) := by
    simp_rw [completedLong_at]
    unfold bvExp
    fun_prop
  exact continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun p _ =>
    ((cs m).mul (cl p)).mul continuous_const

end
end GoldbachB22ResonantRectangle
end

section
namespace GoldbachB22ResonantTrace
noncomputable section
open Finset GoldbachB22CoprimeCharacter GoldbachB22GcdBridge GoldbachB22ResonantSums
open GoldbachB22ResonantRectangle GoldbachB22ResonantIntegration
open scoped Classical
local instance allU (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

abbrev Label (n q : ℕ) := (ZMod.unitsMap (quotient_dvd n q)).ker →* ℂˣ

def labels (n q : ℕ) : Finset (Label n q) :=
  univ.image (restricted (dvd_refl q) (quotient_dvd n q))

theorem label_mem {n q s : ℕ} (hs : s∣q) (χ : DirichletCharacter ℂ s) :
    restricted hs (quotient_dvd n q) χ ∈ labels n q := by
  apply mem_image.mpr
  refine ⟨DirichletCharacter.changeLevel hs χ,mem_univ _,?_⟩
  unfold restricted
  rw [DirichletCharacter.changeLevel_self]

structure Box where
  lo : ℕ
  hi : ℕ
  len : ℕ

def boxLayer (n U : ℕ) (B : Box) (β t : ℝ) (q : ℕ) (g : q.divisors) : TraceLayer q :=
  levelLayer q g.1 (Nat.dvd_of_mem_divisors g.2) (Ioc 0 B.hi)
    (completedShort n U B.lo B.len β t) B.len (completedLong n U t)

def boxValue (n U : ℕ) (B : Box) (β t : ℝ) (q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  if h : q=0 then 0 else
    let : NeZero q := ⟨h⟩
    ∑ g∈q.divisors.attach, (boxLayer n U B β t q g).value u

def boxMass (n U : ℕ) (B : Box) (β t : ℝ) (q : ℕ) (v : Label n q) : ℝ :=
  ∑ g∈q.divisors, restrictionRow (quotient_dvd n q) (Ioc 0 B.hi)
    (completedShort n U B.lo B.len β t) (fun _ => univ) 0 B.len (completedLong n U t) g v

theorem box_mass_eq {q : ℕ} [NeZero q] (n U : ℕ) (B : Box) (β t : ℝ) (v : Label n q) :
    (∑ g∈q.divisors.attach, fiberMass (quotient_dvd n q) (boxLayer n U B β t q g) v) =
      boxMass n U B β t q v := by
  unfold boxMass
  conv_rhs => rw [←sum_attach]
  apply sum_congr rfl
  intro g hg
  unfold restrictionRow
  rw [dite_eq_left g.2]
  unfold fiberMass
  dsimp only [boxLayer,levelLayer,TraceLayer.coefficient]
  apply sum_congr ?_ (fun _ _ => rfl)
  ext χ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hc
    exact (Finset.mem_filter.mp hc).2
  · intro hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩

def gaussPhase (n q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  if h : q=0 then 0 else
    let : NeZero q := ⟨h⟩
    ZMod.stdAddChar ((-(n:ZMod q))*(u:ZMod q))

theorem box_trace {q : ℕ} [NeZero q] {n : ℕ} (hn : 0<n) (U : ℕ) (A B : Box) (β t u : ℝ) :
    ‖GoldbachB22ResonantIntegration.row univ (gaussPhase n q)
      (boxValue n U A β t q) (boxValue n U B β u q)‖ ≤
    (n.divisors.card:ℝ)*Real.sqrt ((q:ℝ)*q.gcd n) *
       ∑ ξ∈labels n q, boxMass n U A β t q ξ * boxMass n U B β u q ξ⁻¹ := by
  let d := q.gcd n
  have dv : d*(n/d)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right q n)
  have qh : q=d*(quotient n q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)).symm
  have dvPos : 0<d*(n/d) := by rwa [dv]
  have h := trace_layer_families (quotient_dvd n q) qh dvPos q.divisors.attach q.divisors.attach
    (boxLayer n U A β t q) (boxLayer n U B β u q) (labels n q)
    (fun g _ χ _ => label_mem _ χ)
  rw [dv,Nat.gcd_comm n q] at h
  simp_rw [box_mass_eq] at h
  refine Eq.trans_le (congrArg norm ?_) h
  unfold GoldbachB22ResonantIntegration.row
  apply sum_congr rfl
  intro z _
  simp only [boxValue,gaussPhase,dite_eq_right (NeZero.ne q)]
  ring

def largeSieveCost (n Q d T : ℕ) (B : Box) : ℝ :=
  128*((B.hi:ℝ)/d)*(T:ℝ)^6*(d.divisors.card:ℝ)*(1+(B.hi:ℝ)*d/Q)*
      ((B.len:ℝ)+(2*(Q:ℝ))^2)*((B.len:ℝ)*(Real.log n)^2)

theorem box_energy {n Q d T : ℕ} (hp : 0<Q) (hd : 0<d) (idx : (q : ℕ)→Finset (Label n q))
    (K : Finset ℕ) (hk : K⊆Ioc Q (2*Q)) (stratum : ∀ q∈K,q.gcd n=d)
    (hdiv : ∀ v∈Ioc 0 (2*Q), v.divisors.card≤T) (U : ℕ) (B : Box)
    (hA : B.hi≤2*Q) (hP : B.len≤n) (size : 2*Q≤n.sqrt)
    (β t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ q∈K, ∑ ξ∈idx q,(boxMass n U B β t q ξ)^2) ≤
      (completionEnvelope B.hi B.len β t)^2*largeSieveCost n Q d T B :=
  completed_prime_block hp hd idx K hk stratum hdiv U B.lo B.hi B.len hA hP size
    (fun _ _ => univ) β t ht

end
end GoldbachB22ResonantTrace
end

section
namespace GoldbachB22ResonantTrace
noncomputable section
open Finset GoldbachB22GcdBridge GoldbachB22ResonantSums
open scoped Classical
local instance cUnits (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

private theorem label_inv_inv {n q : ℕ} (x : Label n q) : x⁻¹⁻¹=x := by
  ext1 z
  exact inv_inv (x z)

private theorem inv_inj {n q : ℕ} : Function.Injective (fun x : Label n q => x⁻¹) := by
  intro a b h
  simpa only [label_inv_inv] using congrArg (fun x : Label n q => x⁻¹) h

def signedBox (n U : ℕ) (A B : Box) (β t u : ℝ) (q : ℕ) : ℂ :=
  GoldbachB22ResonantIntegration.row univ (gaussPhase n q)
      (boxValue n U A β t q) (boxValue n U B β u q)

theorem completed_block_pair {n Q d T : ℕ} (hn : 0<n) (hQ : 0<Q) (hd : 0<d)
    (K : Finset ℕ) (hk : K⊆Ioc Q (2*Q)) (stratum : ∀ q∈K,q.gcd n=d)
    (hdiv : ∀ v∈Ioc 0 (2*Q), v.divisors.card≤T) (cap : 2*Q≤n.sqrt)
    (U : ℕ) (A B : Box) (hA : A.hi≤2*Q) (hB : B.hi≤2*Q) (ha : A.len≤n) (hb : B.len≤n)
    (β t u : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1) :
    (∑ q∈K, ‖signedBox n U A B β t u q‖) ≤
    (((n.divisors.card:ℝ)*Real.sqrt ((2*(Q:ℝ))*d)) *
      (Real.sqrt (largeSieveCost n Q d T A)*Real.sqrt (largeSieveCost n Q d T B))) *
         completionEnvelope B.hi B.len β u * completionEnvelope A.hi A.len β t := by
  let C := (n.divisors.card:ℝ)*Real.sqrt ((2*(Q:ℝ))*d)
  let X := boxMass n U A β t
  let Y := boxMass n U B β u
  let ids := labels n
  let ids' (q : ℕ) := (ids q).image (fun ξ => ξ⁻¹)
  have per (q : ℕ) (hq : q∈K) :
      ‖signedBox n U A B β t u q‖ ≤ C*∑ ξ∈ids q, X q ξ * Y q ξ⁻¹ := by
    have qq := mem_Ioc.mp (hk hq)
    let : NeZero q := ⟨(hQ.trans qq.1).ne'⟩
    have est := box_trace (q:=q) hn U A B β t u
    rw [stratum q hq] at est
    apply est.trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun ξ _ => ?_)
    · dsimp [C]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast qq.2
    · apply mul_nonneg <;> apply sum_nonneg <;> intro g _
      all_goals unfold restrictionRow; split <;> first | exact le_rfl | exact sum_nonneg fun _ _ => norm_nonneg _
  have left := box_energy hQ hd ids K hk stratum hdiv U A hA ha cap β t ht
  have right := box_energy hQ hd ids' K hk stratum hdiv U B hB hb cap β u hu
  have rv (q : ℕ) : (∑ v∈ids q,(Y q v⁻¹)^2) = ∑ v∈ids' q,(Y q v)^2 := by
    unfold ids'
    rw [sum_image]
    exact fun _ _ _ _ h => inv_inj h
  have sums := matched_cauchy K ids X (fun q ξ => Y q ξ⁻¹) (signedBox n U A B β t u)
    (C:=C) (by dsimp [C]; positivity) per left (by
      simp_rw [rv]
      exact right)
  have sqrtForm (D : Box) (θ : ℝ) :
      Real.sqrt ((completionEnvelope D.hi D.len β θ)^2*largeSieveCost n Q d T D) =
        completionEnvelope D.hi D.len β θ * Real.sqrt (largeSieveCost n Q d T D) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (envelope_nonneg ..)]
  rw [sqrtForm, sqrtForm] at sums
  exact sums.trans_eq (by dsimp [C]; ring)

end
end GoldbachB22ResonantTrace
end

section
namespace GoldbachB22ResonantDyads
open Finset MeasureTheory GoldbachB22ResonantCompletion GoldbachB22ResonantRectangle
open GoldbachTransitionSquare OAI.LargePrimeGaps
noncomputable section

def longCap (n L j : ℕ) := n/(lo L j+1)
def block (n U L B j : ℕ) : ℝ → ℂ := coreBlock n U (lo L j) (hi B j) (longCap n L j)

def entry (n U P : ℕ) (x : ℝ) (a : ℕ) : ℂ :=
  (lowMoebiusWeight U a:ℂ) * ∑ k ∈ range (min P (n/a)),
    longWeight n U (k+1) * bvExp (((k+1:ℕ):ℝ)*a*x)

theorem core_rows_natural (n U L A P : ℕ) (x : ℝ) :
    coreBlock n U L A P x = ∑ a ∈ Ioc L A, entry n U P x a := by
  have ix : (Ioc 0 A).filter (fun a : ℕ => L<a) = Ioc L A := by
    ext a
    simp only [mem_filter,mem_Ioc]
    omega
  unfold coreBlock
  rw [transpose_block,productBlock]
  symm
  rw [← ix, sum_filter, sum_nat_Ioc]
  refine sum_congr rfl fun j _ => ?_
  unfold entry shortWeight
  split <;> simp_all

theorem core_sum_blocks (n U L B : ℕ) (hl : 1≤L) (x : ℝ) :
    fourierSum n (core n U L B) x = ∑ j ∈ range (Nat.log 2 B+1), block n U L B j x := by
  rw [core_fourier, core_rows_natural, slice_sum (Ioc L B) B (fun m hm => (mem_Ioc.mp hm).2)]
  refine sum_congr rfl fun j _ => ?_
  rw [interval_slice hl, ← core_rows_natural]
  exact shorten_long n U (lo L j) (hi B j) (longCap n L j) le_rfl (Nat.div_le_self ..) x

theorem core_energy_blocks (n U L B : ℕ) (hl : 1≤L) (x : ℝ) :
    ‖fourierSum n (core n U L B) x‖^2 ≤
    ((Nat.log 2 B+1:ℕ):ℝ) * ∑ j ∈ range (Nat.log 2 B+1), ‖block n U L B j x‖^2 := by
  rw [core_sum_blocks n U L B hl]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simpa only [card_range] using (sq_sum_le_card_mul_sum_sq (s:=range (Nat.log 2 B+1))
    (f:=fun j => ‖block n U L B j x‖))

theorem block_sizes (n L B j : ℕ) : hi B j ≤ B ∧ longCap n L j ≤ n/(L+1) ∧
    hi B j * longCap n L j ≤ 2*n := by
  refine ⟨min_le_left .., ?_, rectangle_size ..⟩
  exact Nat.div_le_div_left (Nat.add_le_add_right (le_max_left L (2^j)) 1) (Nat.succ_pos L)

theorem block_continuous (n U L B j : ℕ) : Continuous (block n U L B j) := by
  unfold block coreBlock productBlock
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun m _ =>
    continuous_const.mul (by unfold bvExp; fun_prop))

def blockPair (E : Set ℝ) (n U L B i j : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, E.indicator (fun x => block n U L B i x * block n U L B j x *
    phase (-(n:ℝ)*x)) t

set_option maxHeartbeats 750000 in
theorem core_pair_blocks (E : Set ℝ) (hE : MeasurableSet E) (n U L B : ℕ) (hl : 1≤L) :
    pairIntegral E n (core n U L B) (core n U L B) =
      ∑ i ∈ range (Nat.log 2 B+1), ∑ j ∈ range (Nat.log 2 B+1), blockPair E n U L B i j := by
  let J := range (Nat.log 2 B+1)
  let F (i j : ℕ) (t : ℝ) := E.indicator (fun x => block n U L B i x * block n U L B j x *
    phase (-(n:ℝ)*x)) t
  have integrable (i j : ℕ) : IntervalIntegrable (F i j) volume 0 1 := by
    have cont : Continuous (fun t => block n U L B i t * block n U L B j t * phase (-(n:ℝ)*t)) :=
      ((block_continuous ..).mul (block_continuous ..)).mul (by unfold phase; fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (cont.intervalIntegrable 0 1)).indicator hE
  have inner (i : ℕ) : IntervalIntegrable (fun t => ∑ j ∈ J, F i j t) volume 0 1 := by
    rw [← Finset.sum_fn J (F i)]
    exact IntervalIntegrable.sum J (fun j _ => integrable i j)
  unfold pairIntegral
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i ∈ J, ∑ j ∈ J, F i j t := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t∈E
      · simp only [F,Set.indicator_of_mem ht,core_sum_blocks n U L B hl, J, sum_mul, mul_sum]
        exact sum_comm
      · simp [F,ht]
    _ = _ := by
      change (∫ t in (0:ℝ)..1, ∑ i ∈ J, ∑ j ∈ J, F i j t) =
        ∑ i ∈ J, ∑ j ∈ J, ∫ t in (0:ℝ)..1, F i j t
      rw [intervalIntegral.integral_finsetSum (s:=J) (f:=fun i t => ∑ j ∈ J, F i j t)
        (fun i _ => inner i)]
      exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (s:=J) (f:=F i)
        (fun j _ => integrable i j)

theorem core_pair_uniform (E : Set ℝ) (hE : MeasurableSet E) (n U L B : ℕ) (hl : 1≤L)
    (M : ℝ) (h : ∀ i ∈ range (Nat.log 2 B+1), ∀ j ∈ range (Nat.log 2 B+1),
       ‖blockPair E n U L B i j‖ ≤ M) :
    ‖pairIntegral E n (core n U L B) (core n U L B)‖ ≤ ((Nat.log 2 B+1:ℕ):ℝ)^2*M := by
  let J := range (Nat.log 2 B+1)
  rw [core_pair_blocks E hE n U L B hl]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, M :=
      sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum (h i hi))
    _ = _ := by simp [J]; ring

end
end GoldbachB22ResonantDyads
end

section
namespace GoldbachB22ResonantCompletion
open Finset OAI.LargePrimeGaps GoldbachTransitionSquare
noncomputable section

theorem character_gcd_reindex {s g : ℕ} [NeZero s] (hg : 0 < g)
    (L A U : ℕ) (t : ℝ) (χ : DirichletCharacter ℂ s) :
    (∑ a ∈ (Ioc L A).filter (fun a => a.gcd (g*s)=g),
      ((lowMoebiusWeight U a:ℂ)*bvExp ((a:ℝ)*t))*χ ((a/g:ℕ):ZMod s)) =
      ∑ m ∈ Ioc (L/g) (A/g),
        (lowMoebiusWeight U (g*m):ℂ)*(bvExp ((m:ℝ)*((g:ℝ)*t))*χ (m:ZMod s)) := by
  classical
  have test (m : ℕ) : (g*m).gcd (g*s)=g ↔ m.Coprime s := by
    rw [Nat.gcd_mul_left]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hg (by simpa using h)
    · intro h
      rw [h.gcd_eq_one, mul_one]
  have rangeEq (m : ℕ) : m ∈ Ioc (L/g) (A/g) ↔ g*m ∈ Ioc L A := by
    simp only [mem_Ioc]
    rw [Nat.div_lt_iff_lt_mul hg,Nat.le_div_iff_mul_le hg,Nat.mul_comm g m]
  let T := (Ioc (L/g) (A/g)).filter (fun m => m.Coprime s)
  have setEq : (Ioc L A).filter (fun a => a.gcd (g*s)=g) = T.image (fun m => g*m) := by
    ext a
    constructor
    · intro ha
      obtain ⟨aI,aG⟩ := mem_filter.mp ha
      have dv : g ∣ a := aG ▸ Nat.gcd_dvd_left a (g*s)
      have back := Nat.mul_div_cancel' dv
      refine mem_image.mpr ⟨a/g,mem_filter.mpr ⟨(rangeEq _).mpr (by rw [back]; exact aI),?_⟩,back⟩
      apply (test _).mp
      rw [back,aG]
    · intro ha
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
      obtain ⟨mi,mc⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(rangeEq _).mp mi,(test _).mpr mc⟩
  rw [setEq,sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hg h)]
  calc
    _ = ∑ m ∈ T, (lowMoebiusWeight U (g*m):ℂ)*(bvExp ((m:ℝ)*((g:ℝ)*t))*χ (m:ZMod s)) := by
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.mul_div_cancel_left _ hg]
      push_cast
      rw [show (g:ℝ)*m*t=(m:ℝ)*(g*t) by ring]
      ring
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro m hm hout
      have bad : ¬m.Coprime s := fun h => hout (mem_filter.mpr ⟨hm,h⟩)
      rw [MulChar.map_nonunit _ (fun hu => bad ((ZMod.isUnit_iff_coprime m s).mp hu)),mul_zero,mul_zero]

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory OAI.LargePrimeGaps GoldbachB22RowCompletion
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve
open B13NondividingResidueReductionProof.DyadicMixedB4Fourier
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric
noncomputable section

theorem tight_row {x A : ℕ} (hx : x ≤ A) (z : ℂ) (hz : ‖z‖=1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖rowKernel (fun j => z^(j+1)) x t‖ ≤ prefixMajorant A t * (1+(x:ℝ)*‖z-1‖) := by
  cases x with
  | zero =>
    simp only [rowKernel,range_zero,sum_empty,norm_zero,Nat.cast_zero,zero_mul,add_zero,mul_one]
    exact (prefixMajorant_positive _ _).le
  | succ v =>
    have h := OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
      (fun j => star (mode ((j:ℤ)+1) t)) (fun j => z^(j+1)) v (prefixMajorant A t) (by
        intro k hk
        rw [← star_sum,← wave_one_eq_mode_sum,norm_star]
        exact wave_one_le_prefixMajorant (hk.trans hx) ht)
    have gap (j : ℕ) : ‖z^(j+1+1)-z^(j+1)‖=‖z-1‖ := by
      rw [pow_succ _ (j+1),← mul_sub_one,norm_mul,norm_pow,hz,one_pow,one_mul]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (prefixMajorant_positive _ _).le)
    simp only [norm_pow,hz,one_pow,gap,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    gcongr
    linarith

def envelope (n A : ℕ) (β t : ℝ) : ℝ := prefixMajorant A t * (1+2*Real.pi*n*|β|)

theorem short_kernel_bound (n A p : ℕ) (β t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖rowKernel (waveWeight p β) (min A (n/p)) t‖ ≤ envelope n A β t := by
  let z := bvExp ((p:ℝ)*β)
  have eqn : waveWeight p β = fun j => z^(j+1) := by
    funext j
    rw [waveWeight,mul_assoc,bvExp_nat_mul]
  have hz : ‖z‖=1 := norm_bvExp _
  have dz : ‖z-1‖ ≤ 2*Real.pi*p*|β| := by
    have ht := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*((p:ℝ)*β))
    change ‖bvExp ((p:ℝ)*β)-1‖ ≤ _
    refine ht.trans_eq ?_
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    ring
  rw [eqn]
  refine (tight_row (min_le_left A (n/p)) z hz ht).trans (mul_le_mul_of_nonneg_left ?_ (prefixMajorant_positive _ _).le)
  apply add_le_add_right
  have mulBound : ((min A (n/p):ℕ):ℝ)*(p:ℝ) ≤ n := by
    exact_mod_cast ((Nat.mul_le_mul_right p (min_le_right A (n/p))).trans (Nat.div_mul_le_self n p))
  calc
    _ ≤ ((min A (n/p):ℕ):ℝ)*(2*Real.pi*p*|β|) := mul_le_mul_of_nonneg_left dz (Nat.cast_nonneg _)
    _ = (2*Real.pi*|β|)*(((min A (n/p):ℕ):ℝ)*(p:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left mulBound (by positivity : 0 ≤ 2*Real.pi*|β|)).trans_eq (by ring)

theorem integral_energy {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    (cf : ∀ i ∈ S, Continuous (F i)) (D : ℝ → ℝ) (dcont : Continuous D)
    (dpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ D t) {C : ℝ} (c0 : 0 ≤ C)
    (energy : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ S, ‖F i t‖^2) ≤ C*(D t)^2) :
    (∑ i ∈ S, ‖∫ t in (0:ℝ)..1, F i t‖^2) ≤ C*(∫ t in (0:ℝ)..1, D t)^2 := by
  let J (i:ι) := ∫ t in (0:ℝ)..1,F i t
  let E := ∑ i ∈ S, ‖J i‖^2
  let P (t:ℝ) := ∑ i ∈ S, star (J i)*F i t
  have E0 : 0 ≤ E := sum_nonneg fun i _ => sq_nonneg _
  have pc : Continuous P := continuous_finsetSum _ fun i hi => continuous_const.mul (cf i hi)
  have iden : (E:ℂ) = ∫ t in (0:ℝ)..1, P t := by
    change ((∑ i ∈ S, ‖J i‖^2:ℝ):ℂ) = ∫ t in (0:ℝ)..1, ∑ i ∈ S, star (J i)*F i t
    rw [intervalIntegral.integral_finsetSum]
    · push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul,←Complex.mul_conj']
      change J i * star (J i) = star (J i)*J i
      ring
    · exact fun i hi => (continuous_const.mul (cf i hi)).intervalIntegrable 0 1
  have bound (t:ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖P t‖ ≤ (Real.sqrt E*Real.sqrt C)*D t := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,norm_star]
    have root := Real.sqrt_le_sqrt (energy t ht)
    rw [Real.sqrt_mul c0,Real.sqrt_sq (dpos t ht)] at root
    exact (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ((mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg _)).trans_eq (by dsimp [E]; ring))
  have total : E ≤ Real.sqrt E*(Real.sqrt C * ∫ t in (0:ℝ)..1, D t) := by
    have e := congrArg norm iden
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg E0] at e
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans ?_
    have H := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1)
      (pc.norm.intervalIntegrable 0 1) ((continuous_const.mul dcont).intervalIntegrable 0 1) bound
    change _ ≤ ∫ t in (0:ℝ)..1, (Real.sqrt E*Real.sqrt C)*D t at H
    rw [intervalIntegral.integral_const_mul] at H
    exact H.trans_eq (by rw [← e]; ring)
  change E ≤ _
  by_cases zero : E=0
  · rw [zero]; positivity
  have ep := lt_of_le_of_ne E0 (Ne.symm zero)
  have root : Real.sqrt E ≤ Real.sqrt C * ∫ t in (0:ℝ)..1,D t := by
    apply (le_of_mul_le_mul_left (a:=Real.sqrt E) _ (Real.sqrt_pos.mpr ep))
    rwa [Real.mul_self_sqrt E0]
  simpa only [Real.sq_sqrt E0,mul_pow,Real.sq_sqrt c0] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory OAI.LargePrimeGaps GoldbachTransitionSquare
open GoldbachB22ResonantRectangle GoldbachB22CoprimeCharacter
open B13NondividingResidueReductionProof.B22CoprimeShort
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
open GoldbachB22ResonantDivisor
noncomputable section
local instance unitsCore (q:ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

def shortTwist (U L : ℕ) (t : ℝ) (m : ℕ) := shortWeight U L m * bvExp ((m:ℝ)*t)

theorem slice_short {q g : ℕ} [NeZero q] (hg : g ∣ q) (gp : 0 < g)
    [NeZero (q/g)] (L A U : ℕ) (t : ℝ) (χ : DirichletCharacter ℂ (q/g)) :
    shortSum (reducedSupport (Ioc L A) q g) (fun m => shortTwist U L t (m*g)) χ =
      shortLayer g U (L/g) (A/g) ((g:ℝ)*t) χ := by
  rw [shortSum_reindex]
  have re := character_gcd_reindex (s:=q/g) gp L A U t χ
  rw [Nat.mul_div_cancel' hg] at re
  refine Eq.trans ?_ re
  refine sum_congr rfl fun a ha => ?_
  have hL := (mem_Ioc.mp (mem_filter.mp ha).1).1
  simp [shortTwist,shortWeight,hL]

set_option maxHeartbeats 1000000 in
theorem rectangle_energy {q : ℕ} [NeZero q] (L A U P : ℕ) (hL : 1 ≤ L) (hA : A < q)
    (t : ℝ) (b : ℤ → ℂ) (hb : ∀ p ∈ Ioc 0 P, b (p:ℤ) ≠ 0 → p.Coprime q) :
    (∑ u : (ZMod q)ˣ, ‖rectangle (Ioc L A) (shortTwist U L t) P b u‖^2) ≤
      (q.divisors.card:ℝ)^2 * ((q:ℝ)*(uniformLoss q U)^2*(((P:ℝ)+q)*
        ∑ p ∈ Ioc (0:ℤ) (0+(P:ℤ)), ‖b p‖^2)) := by
  let s (i : {g // g ∈ q.divisors}) := q/i.val
  have sd (i : {g // g ∈ q.divisors}) : s i ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors i.2)
  let (i : {g // g ∈ q.divisors}) : NeZero (s i) :=
    ⟨(Nat.div_pos (Nat.divisor_le i.2) (Nat.pos_of_mem_divisors i.2)).ne'⟩
  have qr (i : {g // g ∈ q.divisors}) : A/i.val < s i := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors i.2)).mpr
    simpa [s,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors i.2)] using hA
  have sz (i : {g // g ∈ q.divisors}) (m : ℕ) (hm : m ∈ Ioc (L/i.val) (A/i.val)) :
      1 < i.val*m := by
    have g0 := Nat.pos_of_mem_divisors i.2
    have hh := (Nat.div_lt_iff_lt_mul g0).mp (mem_Ioc.mp hm).1
    rw [Nat.mul_comm]; exact hL.trans_lt hh
  have total := single_modulus_numerator (q:=q) q.divisors.attach s sd
    (fun i => i.val) (fun i => L/i.val) (fun i => A/i.val) (fun i => (i.val:ℝ)*t) U
    (fun i _ => qr i) (fun i _ => sz i)
    (fun i => (univ : Finset (DirichletCharacter ℂ (s i)))) 0 P b
  rw [card_attach] at total
  refine Eq.trans_le ?_ total
  refine sum_congr rfl fun u _ => ?_
  rw [rectangle_eq_layers _ _ _ _ _ hb]
  apply congrArg (fun z:ℂ => ‖z‖^2)
  refine sum_congr rfl fun i _ => ?_
  let d := Nat.dvd_of_mem_divisors i.2
  apply congrArg (fun w : DirichletCharacter ℂ (s i) → ℂ => modeMixture (sd i) univ w u)
  funext χ
  change DirichletCharacter ℂ (q/i.val) at χ
  change modeCoeff χ * shortSum (reducedSupport (Ioc L A) q i.val)
    (fun m => shortTwist U L t (m*i.val)) χ * intervalCharacterSum b 0 P (s i) χ = _
  have im := slice_short (q:=q) d (Nat.pos_of_mem_divisors i.2) L A U t χ
  exact congrArg (fun z : ℂ => modeCoeff χ*z*intervalCharacterSum b 0 P (q/i.val) χ) im

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory GoldbachB22RowCompletion OAI.LargePrimeGaps
open GoldbachB22ResonantRectangle GoldbachB22ResonantDivisor
open B13NondividingResidueReductionProof.DyadicMixedB4MaximalSieve
open B13NondividingResidueReductionProof.DyadicMixedB4Fourier
noncomputable section
local instance unitsEnergy (q:ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

def windowLong (n U A : ℕ) (β t : ℝ) (p : ℤ) : ℂ :=
  windowInput n A β t (longWeight n U) p.toNat

theorem long_unit {q : ℕ} [NeZero q] (n U p : ℕ) (hq : q ≤ n.sqrt)
    (hb : longWeight n U p ≠ 0) : p.Coprime q := by
  by_cases ht : n.sqrt < p ∧ U < p ∧ p.Prime
  · exact ht.2.2.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hq.trans_lt ht.1)) (Nat.le_of_dvd (NeZero.pos q) hd))
  · exact False.elim (hb (by rw [longWeight,ite_eq_right ht]))

theorem box_integral {q : ℕ} [NeZero q] (n U L A P : ℕ) (β : ℝ)
    (hq : q ≤ n.sqrt) (u : (ZMod q)ˣ) :
    coreBlock n U L A P (((u:ZMod q).val:ℝ)/q+β) =
    ∫ t in (0:ℝ)..1, rectangle (Ioc L A) (shortTwist U L t) P (windowLong n U A β t) u := by
  let r := (u:ZMod q).val
  have hr : r.Coprime q := (ZMod.isUnit_iff_coprime r q).mp (by simpa [r] using u.isUnit)
  have bu : ZMod.unitOfCoprime r hr = u := Units.ext (by simp [r])
  have H := complete_short_layers (q:=q) n A P r hr (Ioc L A)
    (fun a ha => mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2⟩)
    (shortWeight U L) (longWeight n U) β (by
      intro a ha hn
      have low : ¬L<a := fun h => hn (mem_Ioc.mpr ⟨h,(mem_Ioc.mp ha).2⟩)
      simp only [shortWeight,ite_eq_right low])
    (fun p _ hp => long_unit n U p hq hp)
  rw [bu] at H
  refine H.trans (intervalIntegral.integral_congr fun t _ => ?_)
  change layerTotal (Ioc L A) (shortTwist U L t) P _ u = _
  symm
  apply rectangle_eq_layers
  intro p _ hp
  have hn : longWeight n U p ≠ 0 := by
    change windowInput n A β t (longWeight n U) (p:ℤ).toNat ≠ 0 at hp
    rw [Int.toNat_natCast] at hp
    exact left_ne_zero_of_mul hp
  exact long_unit n U p hq hn

theorem window_long_energy (n U A P : ℕ) (β t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ p ∈ Ioc (0:ℤ) (0+(P:ℤ)), ‖windowLong n U A β t p‖^2) ≤
       (P:ℝ)*(Real.log ((P:ℝ)+2))^2 * (envelope n A β t)^2 := by
  have lp : 0 ≤ Real.log ((P:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  have ep : 0 ≤ envelope n A β t :=
    mul_nonneg (prefixMajorant_positive _ _).le (by positivity)
  have mass := B22CoprimeSieve.interval_energy_le_of_norm 0 P (windowLong n U A β t)
    (Real.log ((P:ℝ)+2)*envelope n A β t) (by
      intro p hp
      have hp0 := (mem_Ioc.mp hp).1
      have hu : p ≤ (P:ℤ) := by simpa using (mem_Ioc.mp hp).2
      have pu : p.toNat ≤ P := by omega
      have w : ‖longWeight n U p.toNat‖ ≤ Real.log ((P:ℝ)+2) := by
        unfold longWeight
        split
        · rename_i cond
          have pos := cond.2.2.pos
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pos))]
          have le : (p.toNat:ℝ) ≤ P := by exact_mod_cast pu
          exact Real.log_le_log (by exact_mod_cast pos) (by linarith)
        · rw [norm_zero]; exact lp
      change ‖longWeight n U p.toNat*rowKernel (waveWeight p.toNat β) (min A (n/p.toNat)) t‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul w (short_kernel_bound _ _ _ _ _ ht) (norm_nonneg _) lp)
  exact mass.trans_eq (by ring)

def coreCost (q U P : ℕ) : ℝ :=
  (q.divisors.card:ℝ)^2 * ((q:ℝ)*(uniformLoss q U)^2*(((P:ℝ)+q)*((P:ℝ)*(Real.log ((P:ℝ)+2))^2)))

theorem core_numerator_energy {q : ℕ} [NeZero q] (n U L A P : ℕ)
    (hL : 1 ≤ L) (hA : A < q) (hq : q ≤ n.sqrt) (β : ℝ) :
    (∑ u : (ZMod q)ˣ, ‖coreBlock n U L A P (((u:ZMod q).val:ℝ)/q+β)‖^2) ≤
    coreCost q U P * ((8*Real.log ((A:ℝ)+2))*(1+2*Real.pi*n*|β|))^2 := by
  classical
  let F (u : (ZMod q)ˣ) (t : ℝ) := rectangle (Ioc L A) (shortTwist U L t) P (windowLong n U A β t) u
  have cf (u : (ZMod q)ˣ) : Continuous (F u) := by
    unfold F rectangle
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ continuous_const
    apply Continuous.mul
    · unfold shortTwist bvExp; fun_prop
    · unfold windowLong windowInput rowKernel
      exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_mode _).star)
  have dc : Continuous (envelope n A β) :=
    (prefixMajorant_continuous A).mul continuous_const
  have dn (t : ℝ) : 0 ≤ envelope n A β t :=
    mul_nonneg (prefixMajorant_positive _ _).le (by positivity)
  have C0 : 0 ≤ coreCost q U P := by unfold coreCost; positivity
  have step (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∑ u, ‖F u t‖^2) ≤ coreCost q U P*(envelope n A β t)^2 := by
    have h := rectangle_energy L A U P hL hA t (windowLong n U A β t) (by
      intro p _ hp
      change windowInput n A β t (longWeight n U) (p:ℤ).toNat ≠ 0 at hp
      rw [Int.toNat_natCast] at hp
      exact long_unit n U p hq (left_ne_zero_of_mul hp))
    have W := window_long_energy n U A P β t ht
    refine h.trans ?_
    calc
      _ ≤ (q.divisors.card:ℝ)^2 * ((q:ℝ)*(uniformLoss q U)^2*(((P:ℝ)+q)*
        (((P:ℝ)*(Real.log ((P:ℝ)+2))^2)*(envelope n A β t)^2))) := by gcongr
      _ = _ := by unfold coreCost; ring
  have H := integral_energy univ F (fun u _ => cf u) _ dc (fun t _ => dn t) C0 step
  have pos := integral_prefixMajorant_positive A
  have E : (∫ t in (0:ℝ)..1,envelope n A β t) =
      (∫ t in (0:ℝ)..1,prefixMajorant A t)*(1+2*Real.pi*n*|β|) := intervalIntegral.integral_mul_const _ _
  rw [E] at H
  have factor : 0 ≤ 1+2*Real.pi*n*|β| := by positivity
  have finalBound := pow_le_pow_left₀ (mul_nonneg pos.le factor)
    (mul_le_mul_of_nonneg_right (integral_prefixMajorant_le A) factor) 2
  calc
    _ = ∑ u : (ZMod q)ˣ, ‖∫ t in (0:ℝ)..1,F u t‖^2 := by
      exact sum_congr rfl fun u _ => congrArg (fun z:ℂ => ‖z‖^2) (box_integral n U L A P β hq u)
    _ ≤ _ := H.trans (mul_le_mul_of_nonneg_left finalBound C0)

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory GoldbachB22Projection
noncomputable section

theorem projected_pair_bound {ι : Type*} (K : Finset ι) (i j : Bool)
    (v z : ι → ℂ) (hz : ∀ u ∈ K, ‖z u‖=1) :
    ‖∑ u ∈ K, component i K v u * component j K v u * z u‖ ≤ ∑ u ∈ K, ‖v u‖^2 := by
  refine (norm_sum_le ..).trans ?_
  calc
    _ = ∑ u ∈ K, ‖component i K v u‖*‖component j K v u‖ :=
      sum_congr rfl fun u hu => by simp only [norm_mul,hz u hu,mul_one]
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ((mul_le_mul
      (Real.sqrt_le_sqrt (energy_le i K v)) (Real.sqrt_le_sqrt (energy_le j K v))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))))

theorem continuous_component {ι : Type*} (K : Finset ι) (k : Bool) (v : ℝ → ι → ℂ)
    (cv : ∀ u, Continuous (fun x => v x u)) (u : ι) :
    Continuous (fun x => component k K (v x) u) := by
  have cm : Continuous (fun x => avg K (v x)) :=
    (continuous_finsetSum _ (fun i _ => cv i)).div_const _
  cases k
  · exact cm
  · exact (cv u).sub cm

theorem integrated_pair_bound {ι : Type*} (K : Finset ι) (i j : Bool)
    (v z : ℝ → ι → ℂ) (cv : ∀ u, Continuous (fun x => v x u))
    (cz : ∀ u, Continuous (fun x => z x u)) (hz : ∀ x u, ‖z x u‖=1)
    {R E : ℝ} (hr : 0 ≤ R) (e : ∀ x, |x|≤R → ∑ u ∈ K, ‖v x u‖^2 ≤ E) :
      ‖∫ x in -R..R, ∑ u ∈ K, component i K (v x) u * component j K (v x) u * z x u‖ ≤ 2*R*E := by
  let f (x:ℝ) := ∑ u ∈ K, component i K (v x) u * component j K (v x) u * z x u
  have hcont : Continuous f := continuous_finsetSum _ (fun u _ =>
    ((continuous_component K i v cv u).mul (continuous_component K j v cv u)).mul (cz u))
  have ord : -R ≤ R := by linarith
  change ‖∫ x in -R..R,f x‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm ord).trans
  have H := intervalIntegral.integral_mono_on (μ:=volume) ord (hcont.norm.intervalIntegrable _ _)
    (g:=fun _ => E) (continuous_const.intervalIntegrable _ _) (fun x hx =>
      (projected_pair_bound K i j (v x) (z x) (fun u _ => hz x u)).trans (e x (abs_le.mpr hx)))
  exact H.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul]; ring)

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory GoldbachB22Projection GoldbachTransitionSquare GoldbachB22ResonantDivisor
noncomputable section
local instance unitsArcs (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

def localRadius (n q : ℕ) (H : ℝ) := H/((q:ℝ)*n)

def signedCoreArc (i j : Bool) (n U L A P q : ℕ) (H : ℝ) : ℂ :=
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L A P (x β u)
  ∫ β in -R..R, ∑ u : (ZMod q)ˣ, component i univ (v β) u * component j univ (v β) u *
    phase (-(n:ℝ)*x β u)

def arcEstimate (n U A P q : ℕ) (H : ℝ) : ℝ :=
  2*H/(n:ℝ) * ((q.divisors.card:ℝ)^2 * ((uniformLoss q U)^2*
    (((P:ℝ)+q)*((P:ℝ)*(Real.log ((P:ℝ)+2))^2)))) *
    ((8*Real.log ((A:ℝ)+2))*(1+2*Real.pi*(H/q)))^2

theorem signedCoreArc_bound (i j : Bool) (n U L A P q : ℕ) [NeZero q]
    (hn : 0<n) (hL : 1≤L) (hA : A<q) (hq : q≤n.sqrt) (H : ℝ) (hH : 0≤H) :
    ‖signedCoreArc i j n U L A P q H‖ ≤ arcEstimate n U A P q H := by
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L A P (x β u)
  let z (β : ℝ) (u : (ZMod q)ˣ) := phase (-(n:ℝ)*x β u)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hr : 0 ≤ R := div_nonneg hH (by positivity)
  have cu (u : (ZMod q)ˣ) : Continuous (fun β => v β u) := by
    unfold v coreBlock productBlock x OAI.LargePrimeGaps.bvExp
    fun_prop
  have cz (u : (ZMod q)ˣ) : Continuous (fun β => z β u) := by unfold z phase x; fun_prop
  let B := 8*Real.log ((A:ℝ)+2)
  have bp : 0≤B := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A]))
  have cost : 0 ≤ coreCost q U P := by unfold coreCost; positivity
  have per (β : ℝ) (hβ : |β| ≤ R) :
      (∑ u : (ZMod q)ˣ, ‖v β u‖^2) ≤ coreCost q U P*(B*(1+2*Real.pi*n*R))^2 := by
    apply (core_numerator_energy n U L A P hL hA hq β).trans
    change coreCost q U P*(B*(1+2*Real.pi*n*|β|))^2 ≤ _
    gcongr
  have h := integrated_pair_bound univ i j v z cu cz (fun β u => norm_phase _) hr per
  refine h.trans_eq ?_
  have nr : (n:ℝ)*R = H/q := by unfold R localRadius; field_simp
  rw [show 2*Real.pi*n*R=2*Real.pi*(H/q) by rw [←nr]; ring]
  unfold B R localRadius arcEstimate coreCost
  field_simp

def familyCost (n U A P : ℕ) (Q D T H : ℝ) : ℝ :=
  2*H/(n:ℝ) * (T^2 * (((U:ℝ)*2*T^2*(2+Real.log D)*(1+2*Real.pi))^2*
    (((P:ℝ)+D)*((P:ℝ)*(Real.log ((P:ℝ)+2))^2)))) *
    ((8*Real.log ((A:ℝ)+2))*(1+2*Real.pi*(H/Q)))^2

theorem signed_family_bound (i j : Bool) (n U L A P : ℕ) (hn : 0<n) (hL : 1≤L)
    (K : Finset ℕ) (Q D T H : ℝ) (qp : 0<Q) (hH : 0≤H)
    (bounds : ∀ q ∈ K, A<q ∧ q≤n.sqrt ∧ Q≤(q:ℝ) ∧ (q:ℝ)≤D ∧ (q.divisors.card:ℝ)≤T) :
    (∑ q ∈ K, ‖signedCoreArc i j n U L A P q H‖) ≤ K.card*familyCost n U A P Q D T H := by
  calc
    _ ≤ ∑ _q ∈ K, familyCost n U A P Q D T H := by
      apply sum_le_sum
      intro q hq
      obtain ⟨ha,hq,ql,qd,τ⟩ := bounds q hq
      have pq := (Nat.zero_le A).trans_lt ha
      let : NeZero q := ⟨pq.ne'⟩
      refine (signedCoreArc_bound i j n U L A P q hn hL ha hq H hH).trans ?_
      have qpos : 0 < (q:ℝ) := by exact_mod_cast pq
      have dp : 0 ≤ D := qpos.le.trans qd
      have logpos : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast pq)
      have logA : 0 ≤ Real.log ((A:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A])
      have divle : H/(q:ℝ) ≤ H/Q := div_le_div_of_nonneg_left hH qp ql
      have logle := Real.log_le_log qpos qd
      unfold arcEstimate familyCost uniformLoss
      gcongr <;> positivity
    _ = _ := by simp

theorem target_divisor_family (i j : Bool) (n U L A P : ℕ) (hn : 0<n) (hL : 1≤L)
    (K : Finset ℕ) (hK : K ⊆ n.divisors) (Q D T H : ℝ) (qp : 0<Q) (d0 : 0≤D) (hH : 0≤H)
    (bounds : ∀ q ∈ K, A<q ∧ q≤n.sqrt ∧ Q≤(q:ℝ) ∧ (q:ℝ)≤D ∧ (q.divisors.card:ℝ)≤T) :
    (∑ q ∈ K, ‖signedCoreArc i j n U L A P q H‖) ≤ n.divisors.card*familyCost n U A P Q D T H := by
  refine (signed_family_bound i j n U L A P hn hL K Q D T H qp hH bounds).trans ?_
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hK)
  unfold familyCost
  positivity

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory GoldbachB22Projection GoldbachTransitionSquare GoldbachB22ResonantDivisor
noncomputable section
local instance unitsMixed (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem integral_mixed {ι : Type*} (K : Finset ι) (i j : Bool)
    (v w z : ℝ → ι → ℂ) (cv : ∀ u, Continuous (fun x => v x u))
    (cw : ∀ u, Continuous (fun x => w x u)) (cz : ∀ u, Continuous (fun x => z x u))
    (hz : ∀ x u, ‖z x u‖=1) {R E : ℝ} (hr : 0≤R)
    (e : ∀ x, |x|≤R → ∑ u ∈ K, ‖v x u‖^2 ≤ E)
    (f : ∀ x, |x|≤R → ∑ u ∈ K, ‖w x u‖^2 ≤ E) :
    ‖∫ x in -R..R, ∑ u ∈ K, component i K (v x) u * component j K (w x) u * z x u‖ ≤ 2*R*E := by
  let y (x:ℝ) := ∑ u ∈ K, component i K (v x) u * component j K (w x) u * z x u
  have yc : Continuous y := continuous_finsetSum _ (fun u _ =>
    ((continuous_component K i v cv u).mul (continuous_component K j w cw u)).mul (cz u))
  have ord : -R ≤ R := by linarith
  change ‖∫ x in -R..R,y x‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm ord).trans
  have bound (x:ℝ) (hx : x ∈ Set.Icc (-R) R) : ‖y x‖ ≤ E := by
    have vE := (energy_le i K (v x)).trans (e x (abs_le.mpr hx))
    have wE := (energy_le j K (w x)).trans (f x (abs_le.mpr hx))
    have E0 := (sum_nonneg (s:=K) (fun u _ => sq_nonneg ‖component i K (v x) u‖)).trans vE
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,hz,mul_one]
    exact (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ((mul_le_mul (Real.sqrt_le_sqrt vE)
      (Real.sqrt_le_sqrt wE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt E0))
  have H := intervalIntegral.integral_mono_on (μ:=volume) ord (yc.norm.intervalIntegrable _ _)
    (g:=fun _ => E) (continuous_const.intervalIntegrable _ _) bound
  exact H.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul]; ring)

def mixedCoreArc (i j : Bool) (n U L A P L' A' P' q : ℕ) (H : ℝ) : ℂ :=
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L A P (x β u)
  let w (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L' A' P' (x β u)
  ∫ β in -R..R, ∑ u : (ZMod q)ˣ, component i univ (v β) u * component j univ (w β) u *
    phase (-(n:ℝ)*x β u)

theorem mixed_arc_bound (i j : Bool) (n U L A P L' A' P' A₀ P₀ q : ℕ) [NeZero q]
    (hn : 0<n) (hL : 1≤L) (hL' : 1≤L') (hA : A<q) (hA' : A'<q) (hq : q≤n.sqrt)
    (bA : A≤A₀) (bA' : A'≤A₀) (bP : P≤P₀) (bP' : P'≤P₀) (H : ℝ) (hH : 0≤H) :
    ‖mixedCoreArc i j n U L A P L' A' P' q H‖ ≤ arcEstimate n U A₀ P₀ q H := by
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (l a p : ℕ) (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U l a p (x β u)
  let z (β : ℝ) (u : (ZMod q)ˣ) := phase (-(n:ℝ)*x β u)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hr : 0 ≤ R := div_nonneg hH (by positivity)
  have cu (l a p : ℕ) (u : (ZMod q)ˣ) : Continuous (fun β => v l a p β u) := by
    unfold v coreBlock productBlock x OAI.LargePrimeGaps.bvExp
    fun_prop
  have cz (u : (ZMod q)ˣ) : Continuous (fun β => z β u) := by unfold z phase x; fun_prop
  have lg (a : ℕ) : 0≤Real.log ((a:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have per (l a p : ℕ) (hl : 1≤l) (ha : a<q) (ba : a≤A₀) (bp : p≤P₀)
      (β : ℝ) (hβ : |β| ≤ R) :
      (∑ u : (ZMod q)ˣ, ‖v l a p β u‖^2) ≤ coreCost q U P₀*((8*Real.log ((A₀:ℝ)+2))*(1+2*Real.pi*n*R))^2 := by
    apply (core_numerator_energy n U l a p hl ha hq β).trans
    have a0 : 0 ≤ 8*Real.log ((A₀:ℝ)+2) := mul_nonneg (by norm_num) (lg A₀)
    have ap := lg a
    have pp := lg p
    have ar : (a:ℝ) ≤ A₀ := by exact_mod_cast ba
    have pr : (p:ℝ) ≤ P₀ := by exact_mod_cast bp
    have cz0 : 0≤coreCost q U P₀ := by unfold coreCost; positivity
    apply mul_le_mul _ _ (sq_nonneg _) cz0
    · unfold coreCost
      gcongr
    · gcongr
  have h := integral_mixed univ i j (v L A P) (v L' A' P') z (cu L A P) (cu L' A' P') cz
    (fun β u => norm_phase _) hr (per L A P hL hA bA bP) (per L' A' P' hL' hA' bA' bP')
  refine h.trans_eq ?_
  have nr : (n:ℝ)*R = H/q := by unfold R localRadius; field_simp
  rw [show 2*Real.pi*n*R=2*Real.pi*(H/q) by rw [←nr]; ring]
  unfold R localRadius arcEstimate coreCost
  field_simp

theorem mixed_family_bound (i j : Bool) (n U L A P L' A' P' A₀ P₀ : ℕ)
    (hn : 0<n) (hL : 1≤L) (hL' : 1≤L') (bA : A≤A₀) (bA' : A'≤A₀)
    (bP : P≤P₀) (bP' : P'≤P₀) (K : Finset ℕ) (Q D T H : ℝ) (qp : 0<Q) (hH : 0≤H)
    (bounds : ∀ q ∈ K, A<q ∧ A'<q ∧ q≤n.sqrt ∧ Q≤(q:ℝ) ∧ (q:ℝ)≤D ∧ (q.divisors.card:ℝ)≤T) :
    (∑ q ∈ K, ‖mixedCoreArc i j n U L A P L' A' P' q H‖) ≤ K.card*familyCost n U A₀ P₀ Q D T H := by
  calc
    _ ≤ ∑ _q ∈ K, familyCost n U A₀ P₀ Q D T H := by
      apply sum_le_sum
      intro q hq
      obtain ⟨ha,ha',hq,ql,qd,τ⟩ := bounds q hq
      have pq := (Nat.zero_le A).trans_lt ha
      let : NeZero q := ⟨pq.ne'⟩
      refine (mixed_arc_bound i j n U L A P L' A' P' A₀ P₀ q hn hL hL' ha ha' hq
        bA bA' bP bP' H hH).trans ?_
      have qpos : 0 < (q:ℝ) := by exact_mod_cast pq
      have dp : 0≤D := qpos.le.trans qd
      have logpos : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast pq)
      have logA : 0 ≤ Real.log ((A₀:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A₀])
      have divle : H/(q:ℝ) ≤ H/Q := div_le_div_of_nonneg_left hH qp ql
      have logle := Real.log_le_log qpos qd
      unfold arcEstimate familyCost uniformLoss
      gcongr
    _ = _ := by simp

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset MeasureTheory GoldbachB22Projection GoldbachTransitionSquare GoldbachB22ResonantDivisor
noncomputable section
local instance unitsRaw (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

theorem integral_raw_pair {ι : Type*} (K : Finset ι)
    (v w z : ℝ → ι → ℂ) (cv : ∀ u, Continuous (fun x => v x u))
    (cw : ∀ u, Continuous (fun x => w x u)) (cz : ∀ u, Continuous (fun x => z x u))
    (hz : ∀ x u, ‖z x u‖=1) {R E : ℝ} (hr : 0≤R)
    (e : ∀ x, |x|≤R → ∑ u ∈ K, ‖v x u‖^2 ≤ E)
    (f : ∀ x, |x|≤R → ∑ u ∈ K, ‖w x u‖^2 ≤ E) :
    ‖∫ x in -R..R, ∑ u ∈ K, v x u * w x u * z x u‖ ≤ 2*R*E := by
  let y (x:ℝ) := ∑ u ∈ K, v x u * w x u * z x u
  have yc : Continuous y := continuous_finsetSum _ (fun u _ =>
    ((cv u).mul (cw u)).mul (cz u))
  have ord : -R ≤ R := by linarith
  change ‖∫ x in -R..R,y x‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm ord).trans
  have bound (x:ℝ) (hx : x ∈ Set.Icc (-R) R) : ‖y x‖ ≤ E := by
    have vE := e x (abs_le.mpr hx)
    have wE := f x (abs_le.mpr hx)
    have E0 := (sum_nonneg (s:=K) (fun u _ => sq_nonneg ‖v x u‖)).trans vE
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,hz,mul_one]
    exact (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ((mul_le_mul (Real.sqrt_le_sqrt vE)
      (Real.sqrt_le_sqrt wE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt E0))
  have H := intervalIntegral.integral_mono_on (μ:=volume) ord (yc.norm.intervalIntegrable _ _)
    (g:=fun _ => E) (continuous_const.intervalIntegrable _ _) bound
  exact H.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul]; ring)

def rawCoreArc (n U L A P L' A' P' q : ℕ) (H : ℝ) : ℂ :=
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L A P (x β u)
  let w (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U L' A' P' (x β u)
  ∫ β in -R..R, ∑ u : (ZMod q)ˣ, v β u * w β u *
    phase (-(n:ℝ)*x β u)

theorem raw_arc_bound (n U L A P L' A' P' A₀ P₀ q : ℕ) [NeZero q]
    (hn : 0<n) (hL : 1≤L) (hL' : 1≤L') (hA : A<q) (hA' : A'<q) (hq : q≤n.sqrt)
    (bA : A≤A₀) (bA' : A'≤A₀) (bP : P≤P₀) (bP' : P'≤P₀) (H : ℝ) (hH : 0≤H) :
    ‖rawCoreArc n U L A P L' A' P' q H‖ ≤ arcEstimate n U A₀ P₀ q H := by
  let R := localRadius n q H
  let x (β : ℝ) (u : (ZMod q)ˣ) := (((u:ZMod q).val:ℝ)/q+β)
  let v (l a p : ℕ) (β : ℝ) (u : (ZMod q)ˣ) := coreBlock n U l a p (x β u)
  let z (β : ℝ) (u : (ZMod q)ˣ) := phase (-(n:ℝ)*x β u)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hr : 0 ≤ R := div_nonneg hH (by positivity)
  have cu (l a p : ℕ) (u : (ZMod q)ˣ) : Continuous (fun β => v l a p β u) := by
    unfold v coreBlock productBlock x OAI.LargePrimeGaps.bvExp
    fun_prop
  have cz (u : (ZMod q)ˣ) : Continuous (fun β => z β u) := by unfold z phase x; fun_prop
  have lg (a : ℕ) : 0≤Real.log ((a:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have per (l a p : ℕ) (hl : 1≤l) (ha : a<q) (ba : a≤A₀) (bp : p≤P₀)
      (β : ℝ) (hβ : |β| ≤ R) :
      (∑ u : (ZMod q)ˣ, ‖v l a p β u‖^2) ≤ coreCost q U P₀*((8*Real.log ((A₀:ℝ)+2))*(1+2*Real.pi*n*R))^2 := by
    apply (core_numerator_energy n U l a p hl ha hq β).trans
    have a0 : 0 ≤ 8*Real.log ((A₀:ℝ)+2) := mul_nonneg (by norm_num) (lg A₀)
    have ap := lg a
    have pp := lg p
    have ar : (a:ℝ) ≤ A₀ := by exact_mod_cast ba
    have pr : (p:ℝ) ≤ P₀ := by exact_mod_cast bp
    have cz0 : 0≤coreCost q U P₀ := by unfold coreCost; positivity
    apply mul_le_mul _ _ (sq_nonneg _) cz0
    · unfold coreCost
      gcongr
    · gcongr
  have h := integral_raw_pair univ (v L A P) (v L' A' P') z (cu L A P) (cu L' A' P') cz
    (fun β u => norm_phase _) hr (per L A P hL hA bA bP) (per L' A' P' hL' hA' bA' bP')
  refine h.trans_eq ?_
  have nr : (n:ℝ)*R = H/q := by unfold R localRadius; field_simp
  rw [show 2*Real.pi*n*R=2*Real.pi*(H/q) by rw [←nr]; ring]
  unfold R localRadius arcEstimate coreCost
  field_simp

theorem raw_family_bound (n U L A P L' A' P' A₀ P₀ : ℕ)
    (hn : 0<n) (hL : 1≤L) (hL' : 1≤L') (bA : A≤A₀) (bA' : A'≤A₀)
    (bP : P≤P₀) (bP' : P'≤P₀) (K : Finset ℕ) (Q D T H : ℝ) (qp : 0<Q) (hH : 0≤H)
    (bounds : ∀ q ∈ K, A<q ∧ A'<q ∧ q≤n.sqrt ∧ Q≤(q:ℝ) ∧ (q:ℝ)≤D ∧ (q.divisors.card:ℝ)≤T) :
    (∑ q ∈ K, ‖rawCoreArc n U L A P L' A' P' q H‖) ≤ K.card*familyCost n U A₀ P₀ Q D T H := by
  calc
    _ ≤ ∑ _q ∈ K, familyCost n U A₀ P₀ Q D T H := by
      apply sum_le_sum
      intro q hq
      obtain ⟨ha,ha',hq,ql,qd,τ⟩ := bounds q hq
      have pq := (Nat.zero_le A).trans_lt ha
      let : NeZero q := ⟨pq.ne'⟩
      refine (raw_arc_bound n U L A P L' A' P' A₀ P₀ q hn hL hL' ha ha' hq
        bA bA' bP bP' H hH).trans ?_
      have qpos : 0 < (q:ℝ) := by exact_mod_cast pq
      have dp : 0≤D := qpos.le.trans qd
      have logpos : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast pq)
      have logA : 0 ≤ Real.log ((A₀:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A₀])
      have divle : H/(q:ℝ) ≤ H/Q := div_le_div_of_nonneg_left hH qp ql
      have logle := Real.log_le_log qpos qd
      unfold arcEstimate familyCost uniformLoss
      gcongr
    _ = _ := by simp

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22ResonantCompletion
open Finset
noncomputable section

theorem logarithmic_inputs (n A P : ℕ) {t S D : ℝ} (ht : 1≤t)
    (hn : (n:ℝ) = t^72) (hS : Real.log ((n:ℝ)+2) ≤ S)
    (hA : A≤n) (hP : (P:ℝ) ≤ 2*t^54) (dp : 0<D) (hD : D≤t^54) :
    Real.log D ≤ S ∧ Real.log ((A:ℝ)+2) ≤ S ∧ Real.log ((P:ℝ)+2) ≤ 2*S := by
  have tpow : t^54 ≤ (n:ℝ) := by rw [hn]; exact pow_le_pow_right₀ ht (by norm_num)
  have na : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have lp : 0 < (P:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) P]
  have la : 0 < (A:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) A]
  have ar : (A:ℝ) ≤ n := by exact_mod_cast hA
  have ppn : (P:ℝ) ≤ 2*n := hP.trans (mul_le_mul_of_nonneg_left tpow (by norm_num))
  have grow : (P:ℝ)+2 ≤ ((n:ℝ)+2)^2 := by nlinarith only [ppn,na,sq_nonneg (n:ℝ)]
  have logP := Real.log_le_log lp grow
  rw [Real.log_pow] at logP
  norm_num at logP
  exact ⟨(Real.log_le_log dp (hD.trans (by linarith))).trans hS,
    (Real.log_le_log la (by linarith)).trans hS,by linarith⟩

theorem real_family_endpoint (n U A P : ℕ) (t S Q D T H : ℝ)
    (ht : 1≤t) (hS : 1≤S) (hpi : Real.pi≤S) (hn : (n:ℝ)=t^72)
    (hQ : 0<Q) (hT0 : 0≤T) (hT : T≤S) (d1 : 1≤D) (hD : D≤t^54)
    (hdlog : Real.log D ≤ S) (halog : Real.log ((A:ℝ)+2) ≤ S)
    (hplog : Real.log ((P:ℝ)+2) ≤ 2*S)
    (H0 : 0≤H) (height : H≤t^24*S) (lower : t^24≤2*Q) (hP : (P:ℝ)≤2*t^54)
    (hU : (U:ℝ)^2 ≤ t^9) :
    familyCost n U A P Q D T H ≤ 25000000 * S^19 * t^69 := by
  have tp := lt_of_lt_of_le zero_lt_one ht
  have S0 := (zero_le_one.trans hS)
  have D0 := (zero_le_one.trans d1)
  have lgD := Real.log_nonneg d1
  have Ha0 := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A] : (1:ℝ)≤A+2)
  have Hp0 := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P] : (1:ℝ)≤P+2)
  have HQ : H/Q≤2*S := (div_le_iff₀ hQ).mpr (height.trans (by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right lower S0))
  have small1 : 2+Real.log D ≤ 3*S := by linarith
  have small2 : 1+2*Real.pi ≤ 3*S := by linarith
  have logP : (Real.log ((P:ℝ)+2))^2 ≤ (2*S)^2 := pow_le_pow_left₀ Hp0 hplog 2
  have rate : 1+2*Real.pi*(H/Q) ≤ 5*S^2 := by
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ)≤2)) HQ
      (div_nonneg H0 hQ.le) (by linarith : 0≤2*S)
    nlinarith [sq_nonneg (S-1)]
  have waitA : ((8*Real.log ((A:ℝ)+2))*(1+2*Real.pi*(H/Q)))^2 ≤ (40*S^3)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    calc
      _ ≤ (8*S)*(5*S^2) := by gcongr
      _ = _ := by ring
  have short : ((U:ℝ)*2*T^2*(2+Real.log D)*(1+2*Real.pi))^2 ≤ 324*t^9*S^8 := by
    calc
      _ ≤ ((U:ℝ)*2*S^2*(3*S)*(3*S))^2 := by gcongr
      _ = 324*(U:ℝ)^2*S^8 := by ring
      _ ≤ _ := by gcongr
  have long : ((P:ℝ)+D)*((P:ℝ)*(Real.log ((P:ℝ)+2))^2) ≤ 24*t^108*S^2 := by
    calc
      _ ≤ (2*t^54+t^54)*((2*t^54)*(2*S)^2) := by gcongr
      _ = _ := by ring
  unfold familyCost
  rw [hn]
  calc
    _ ≤ 2*(t^24*S)/t^72 * (S^2*((324*t^9*S^8)*(24*t^108*S^2))) * (40*S^3)^2 := by gcongr
    _ = 24883200 * S^19 * t^69 := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

theorem modulus_count (K : Finset ℕ) (Q d : ℕ)
    (bounds : ∀ q ∈ K, 0 < q ∧ q ≤ 2*Q ∧ d ∣ q) :
    (K.card:ℝ) ≤ 2*(Q:ℝ)/d := by
  have sub : K ⊆ (Ioc 0 (2*Q)).filter (fun m => d ∣ m) := by
    intro q hq
    obtain ⟨lo,hi,dv⟩ := bounds q hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,dv⟩
  have h := card_le_card sub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  exact (Nat.cast_le.mpr h).trans (by simpa using (Nat.cast_div_le (α:=ℝ) (m:=2*Q) (n:=d)))

theorem sparse_family_endpoint (n U A P : ℕ) (t S Q D T H : ℝ)
    (ht : 1≤t) (hS : 1≤S) (hpi : Real.pi≤S) (hn : (n:ℝ)=t^72)
    (hQ : 0<Q) (hT0 : 0≤T) (hT : T≤S) (d1 : 1≤D) (hD : D≤t^54)
    (hdlog : Real.log D ≤ S) (halog : Real.log ((A:ℝ)+2) ≤ S)
    (hplog : Real.log ((P:ℝ)+2) ≤ 2*S)
    (H0 : 0≤H) (height : H≤t^24*S) (lower : t^24≤2*Q) (hP : (P:ℝ)≤2*t^54)
    (hU : (U:ℝ)^2 ≤ t^9) (J : ℕ) (d : ℝ) (db : t^22 ≤ d) (qu : Q ≤ t^24*S)
    (hJ : (J:ℝ) ≤ 2*Q/d) :
    (J:ℝ)*familyCost n U A P Q D T H ≤ 50000000*S^20*t^71 := by
  have tp := lt_of_lt_of_le zero_lt_one ht
  have S0 := (zero_le_one.trans hS)
  have dp := (pow_pos tp 22).trans_le db
  have count : (J:ℝ) ≤ 2*t^2*S := hJ.trans ((div_le_iff₀ dp).mpr (calc
    _ ≤ 2*(t^24*S) := by gcongr
    _ = (2*t^2*S)*t^22 := by ring
    _ ≤ _ := by gcongr))
  have single := real_family_endpoint n U A P t S Q D T H ht hS hpi hn hQ hT0 hT d1 hD hdlog halog hplog H0 height lower hP hU
  have cost0 : 0 ≤ familyCost n U A P Q D T H := by unfold familyCost; positivity
  calc
    _ ≤ (2*t^2*S)*(25000000*S^19*t^69) := mul_le_mul count single cost0 (by positivity)
    _ = _ := by ring

theorem divisor_endpoint {J : ℕ} {S t Z : ℝ} (_ht : 0≤t) (hS : 0≤S)
    (hZ : 0≤Z) (small : Z ≤ 25000000*S^19*t^69) (few : (J:ℝ) ≤ S) :
    (J:ℝ)*Z ≤ 25000000*S^20*t^69 := by
  exact (mul_le_mul few small hZ hS).trans_eq (by ring)

end
end GoldbachB22ResonantCompletion
end

section
namespace GoldbachB22GcdGrowth
open Finset Filter GoldbachBandExponent GoldbachTransitionSquare
noncomputable section

def tauMax (n : ℕ) : ℕ := (range (n+1)).sup (fun v => v.divisors.card)
def slow (n : ℕ) := 1 + (tauMax n : ℝ) + Real.log n

theorem le_tauMax {v n : ℕ} (h : v ≤ n) : v.divisors.card ≤ tauMax n :=
  Finset.le_sup (f:=fun v : ℕ => v.divisors.card) (mem_range.mpr (Nat.lt_succ_iff.mpr h))

theorem slow_ge_one {n : ℕ} (h : 1 ≤ n) : 1 ≤ slow n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  dsimp [slow]
  linarith [Nat.cast_nonneg (α:=ℝ) (tauMax n), Real.log_nonneg hn]

theorem logScale_le_slow (n : ℕ) : logScale n ≤ slow n := by
  dsimp [logScale,slow]
  linarith [Nat.cast_nonneg (α:=ℝ) (tauMax n)]

theorem tauMax_power (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, (tauMax n:ℝ) ≤ (n:ℝ)^e := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/e)
  have kpos : (0:ℝ)<K := lt_trans (by positivity : (0:ℝ)<2/e) hK
  have kn : 0<K := by exact_mod_cast kpos
  obtain ⟨C,_,bound⟩ := GoldbachTransitionSquare.divisorPower K kn
  have natCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [natCast.eventually_ge_atTop C, eventually_ge_atTop (1:ℕ)] with n nC hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have n0 := zero_lt_one.trans_le n1
  obtain ⟨v,hv,eqn⟩ := exists_mem_eq_sup (range (n+1)) (by simp) (fun v : ℕ => v.divisors.card)
  unfold tauMax
  rw [eqn]
  by_cases v0 : v=0
  · simp [v0, Real.rpow_nonneg n0.le]
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg n0.le _) kn.ne').mp
  have vN : (v:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hv))
  have exponent : (2:ℝ) ≤ e*(K:ℝ) := by
    have := (div_lt_iff₀ he).mp hK
    nlinarith
  calc
    _ ≤ C*v := bound v (Nat.pos_of_ne_zero v0)
    _ ≤ (n:ℝ)*n := mul_le_mul nC vN (Nat.cast_nonneg _) n0.le
    _ = (n:ℝ)^(2:ℝ) := by norm_num; ring
    _ ≤ (n:ℝ)^(e*(K:ℝ)) := Real.rpow_le_rpow_of_exponent_le n1 exponent
    _ = ((n:ℝ)^e)^K := by rw [Real.rpow_mul n0.le, Real.rpow_natCast]

theorem log_power (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n:ℝ)^e := by
  have bound := ((isLittleO_log_rpow_atTop he).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [bound] with n hn
  simpa only [Function.comp_apply, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using (le_abs_self (Real.log n)).trans hn

theorem absorb (c : ℝ) (m : ℕ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, c*(slow n)^m ≤ (n:ℝ)^e := by
  let l := e / (2*((m:ℝ)+1))
  have lp : 0 < l := by dsimp [l]; positivity
  have e2 : 0 < e/2 := by positivity
  have constBound : ∀ᶠ n : ℕ in atTop, (max c 0)*3^m ≤ (n:ℝ)^(e/2) :=
    ((tendsto_rpow_atTop e2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [tauMax_power l lp,log_power l lp,constBound,eventually_ge_atTop (1:ℕ)] with n hn hl hc nn
  have n1 : (1:ℝ)≤n := by exact_mod_cast nn
  have n0 := zero_lt_one.trans_le n1
  have w : slow n ≤ 3*(n:ℝ)^l := by
    unfold slow
    linarith [Real.one_le_rpow n1 lp.le]
  have expo : l*m ≤ e/2 := by
    have h : 0<(m:ℝ)+1 := by positivity
    have e' : l*((m:ℝ)+1)=e/2 := by dsimp [l]; field_simp
    nlinarith [lp.le]
  calc
    _ ≤ (max c 0)*(3*(n:ℝ)^l)^m := mul_le_mul (le_max_left ..)
      (pow_le_pow_left₀ (zero_le_one.trans (slow_ge_one nn)) w m)
      (pow_nonneg (zero_le_one.trans (slow_ge_one nn)) _) (le_max_right ..)
    _ = ((max c 0)*3^m)*(n:ℝ)^(l*(m:ℝ)) := by rw [mul_pow,Real.rpow_mul n0.le,Real.rpow_natCast,mul_assoc]
    _ ≤ (n:ℝ)^(e/2)*(n:ℝ)^(e/2) :=
      mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le n1 expo) (Real.rpow_nonneg n0.le _) (Real.rpow_nonneg n0.le _)
    _ = _ := by rw [← Real.rpow_add n0]; congr 1; ring

end
end GoldbachB22GcdGrowth
namespace GoldbachB22GcdGrowth
open Finset Filter GoldbachBandExponent GoldbachTransitionSquare
noncomputable section

theorem binary_log_bound (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have square : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logarithm := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) square
  rw [Real.log_pow] at logarithm
  norm_num at logarithm
  have divided := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have multiplied := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [logarithm, divided, multiplied]

theorem bounds {n : ℕ} (hn : 2 ≤ n) :
    (cutoffB n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) ∧
    (ceilingDenom n:ℝ) ≤ (n:ℝ)^(5/12:ℝ) ∧
    (height n:ℝ) ≤ 4096*(n:ℝ)^(1/3:ℝ)*(slow n)^2 ∧
    (logCut n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ)*(slow n)^8 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have n0 := zero_lt_one.trans_le n1
  have b : (cutoffB n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg n0.le _)
  have D : (ceilingDenom n : ℝ) ≤ (n:ℝ)^(5/12:ℝ) := by
    unfold ceilingDenom
    rw [Nat.cast_max]
    exact max_le (b.trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))) (Nat.floor_le (by positivity))
  have sl := slow_ge_one (show 1 ≤ n by omega)
  have L1 : 1 ≤ logScale n := by dsimp [logScale]; linarith [Real.log_nonneg n1]
  have L := logScale_le_slow n
  have log2 : (Nat.log 2 (n+2):ℝ) ≤ 4*slow n := by
    have hh := binary_log_bound n hn
    dsimp [logScale] at L
    linarith
  refine ⟨b,D,?_,?_⟩
  · unfold height
    push_cast
    calc
      _ ≤ 256*(n:ℝ)^(1/3:ℝ)*(4*slow n)^2 := by gcongr
      _ = _ := by ring
  · have ceil : (logCut n:ℝ) ≤ (cutoffB n:ℝ)*(logScale n)^8+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans L1) 8))).le
    have prod : (cutoffB n:ℝ)*(logScale n)^8 ≤ (n:ℝ)^(1/3:ℝ)*(slow n)^8 :=
      mul_le_mul b (pow_le_pow_left₀ (zero_le_one.trans L1) L _) (pow_nonneg (zero_le_one.trans L1) _) (Real.rpow_nonneg n0.le _)
    have one : 1 ≤ (n:ℝ)^(1/3:ℝ)*(slow n)^8 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow n1 (by norm_num)) (one_le_pow₀ sl)
    nlinarith only [ceil,prod,one]

theorem geometric_conditions : ∀ᶠ n : ℕ in atTop,
    2*(ceilingDenom n:ℝ)*(height n:ℝ) < n ∧ 2*logCut n ≤ n.sqrt := by
  filter_upwards [absorb 8192 2 (1/8:ℝ) (by norm_num), absorb 4 8 (1/6:ℝ) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with n h1 h2 hn
  have n1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have n0 := zero_lt_one.trans n1
  obtain ⟨_,hm,hH,hlog⟩ := bounds hn
  constructor
  · calc
      _ ≤ 2*((n:ℝ)^(5/12:ℝ))*(4096*(n:ℝ)^(1/3:ℝ)*(slow n)^2) := by gcongr
      _ = (8192*(slow n)^2)*((n:ℝ)^(5/12:ℝ)*(n:ℝ)^(1/3:ℝ)) := by ring
      _ ≤ (n:ℝ)^(1/8:ℝ)*((n:ℝ)^(5/12:ℝ)*(n:ℝ)^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n:ℝ)^(7/8:ℝ) := by rw [←Real.rpow_add n0, ←Real.rpow_add n0]; norm_num
      _ < n := by simpa using Real.rpow_lt_rpow_of_exponent_lt n1 (by norm_num : (7/8:ℝ)<1)
  · have estimate : ((2*logCut n:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
      calc
        _ ≤ 2*(2*(n:ℝ)^(1/3:ℝ)*(slow n)^8) := by push_cast; gcongr
        _ = (n:ℝ)^(1/3:ℝ)*(4*(slow n)^8) := by ring
        _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/6:ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [←Real.rpow_add n0]; norm_num
    have square := pow_le_pow_left₀ (Nat.cast_nonneg _) estimate 2
    rw [←Real.sqrt_eq_rpow, Real.sq_sqrt n0.le] at square
    have squaren : (2*logCut n)^2 ≤ n := by exact_mod_cast square
    exact Nat.le_sqrt.mpr (by simpa only [pow_two] using squaren)

def rootScale (n : ℕ) : ℝ := (n:ℝ)^(1/72:ℝ)

theorem rootScale_pow {n : ℕ} (m : ℕ) :
    (rootScale n)^m = (n:ℝ)^((m:ℝ)/72) := by
  rw [rootScale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem short_rootScale {n A a : ℕ} (hn : 1 ≤ n) (hA : A ≤ cutoffB n) (ha : cutoffL n ≤ a) :
    (A:ℝ) ≤ (rootScale n)^24 ∧ ((n/(a+1):ℕ):ℝ) ≤ (rootScale n)^54 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 := zero_lt_one.trans_le n1
  constructor
  · rw [rootScale_pow, show (24:ℕ)/ (72:ℝ)=1/3 by norm_num]
    exact (show (A:ℝ)≤cutoffB n by exact_mod_cast hA).trans (Nat.floor_le (by positivity))
  · have aa : (n:ℝ)^(1/4:ℝ) ≤ ((a+1:ℕ):ℝ) := by
      have fl := Nat.lt_floor_add_one ((n:ℝ)^(1/4:ℝ))
      have cap : (cutoffL n:ℝ) ≤ a := by exact_mod_cast ha
      unfold cutoffL at cap
      push_cast
      linarith
    have ap : 0 < ((a+1:ℕ):ℝ) := by positivity
    calc
      _ ≤ (n:ℝ)/(a+1:ℕ) := (le_div_iff₀ ap).mpr (by exact_mod_cast Nat.div_mul_le_self n (a+1))
      _ ≤ (n:ℝ)/(n:ℝ)^(1/4:ℝ) := div_le_div_of_nonneg_left n0.le (Real.rpow_pos_of_pos n0 _) aa
      _ = (rootScale n)^54 := by
        rw [rootScale_pow, div_eq_iff ((Real.rpow_pos_of_pos n0 _).ne'), ←Real.rpow_add n0]
        norm_num
end
end GoldbachB22GcdGrowth

namespace GoldbachB22GcdGrowth
open Filter GoldbachBandExponent GoldbachTransitionSquare
noncomputable section

theorem block_Q {n Q : ℕ} (hn : 1 ≤ n) (lo : cutoffB n ≤ Q) (hi : Q < logCut n) :
    (n:ℝ)^(1/3:ℝ)/2 ≤ Q ∧ (Q:ℝ) ≤ (cutoffB n:ℝ)*(logScale n)^8 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have one := Real.one_le_rpow n1 (by norm_num : (0:ℝ)≤1/3)
  have b1 : (1:ℝ) ≤ cutoffB n := by exact_mod_cast (Nat.floor_pos.mpr one : 0<cutoffB n)
  have lt : (n:ℝ)^(1/3:ℝ) < (cutoffB n:ℝ)+1 := Nat.lt_floor_add_one _
  have low : (cutoffB n:ℝ) ≤ Q := by exact_mod_cast lo
  exact ⟨by linarith,(Nat.lt_ceil.mp hi).le⟩

theorem block_product {n A a : ℕ} (h : A ≤ 2*(a+1)) : A*(n/(a+1)) ≤ 2*n := by
  calc
    _ ≤ (2*(a+1))*(n/(a+1)) := Nat.mul_le_mul_right _ h
    _ = 2*((n/(a+1))*(a+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n (a+1))

theorem budget_small (c : ℝ) (m : ℕ) {r : ℝ} (hr : r < 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, c*(slow n)^m*(n:ℝ)^r ≤ e*(n:ℝ) := by
  let l := (1-r)/2
  have lp : 0<l := by dsimp [l]; linarith
  have large : ∀ᶠ n : ℕ in atTop, 1/e ≤ (n:ℝ)^l :=
    ((tendsto_rpow_atTop lp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [absorb c m l lp,large,eventually_ge_atTop (1:ℕ)] with n ha hb hn
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have one : 1 ≤ e*(n:ℝ)^l := by
    have h := (div_le_iff₀ he).mp hb
    simpa only [mul_comm] using h
  calc
    _ ≤ (n:ℝ)^l*(n:ℝ)^r := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg n0.le _)
    _ ≤ (e*(n:ℝ)^l)*((n:ℝ)^l*(n:ℝ)^r) :=
      le_mul_of_one_le_left (by positivity) one
    _ = _ := by
      rw [mul_assoc, ←Real.rpow_add n0, ←Real.rpow_add n0,
        show l+(l+r) = 1 by dsimp [l];ring, Real.rpow_one]
end
end GoldbachB22GcdGrowth

namespace GoldbachB22GcdGrowth
open Filter Finset GoldbachBandExponent GoldbachTransitionSquare
noncomputable section

theorem tauMax_le_slow {n : ℕ} (hn : 1≤n) : (tauMax n:ℝ) ≤ slow n := by
  dsimp [slow]
  linarith [Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)]

theorem short_log_bound {n P : ℕ} (hn : 2≤n) (hP : P≤n) :
    Real.log ((P:ℝ)+2) ≤ 2*slow n := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by linarith
  have pn : (P:ℝ)≤n := by exact_mod_cast hP
  have pp : 0 < (P:ℝ)+2 := by positivity
  have box : (P:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2),pn,n2]
  have bound := Real.log_le_log pp box
  rw [Real.log_pow] at bound
  dsimp [slow]
  norm_num at bound
  linarith [Nat.cast_nonneg (α:=ℝ) (tauMax n)]

theorem height_over_block {n Q : ℕ} (hn : 2≤n) (lo : (n:ℝ)^(1/3:ℝ)/2 ≤ Q) :
    (height n:ℝ)/Q ≤ 8192*(slow n)^2 := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have qp : 0 < (Q:ℝ) := lt_of_lt_of_le (by positivity) lo
  apply (div_le_iff₀ qp).mpr
  obtain ⟨_,_,top,_⟩ := bounds hn
  have exp : (n:ℝ)^(1/3:ℝ) ≤ 2*Q := by linarith
  calc
    _ ≤ 4096*(n:ℝ)^(1/3:ℝ)*(slow n)^2 := top
    _ ≤ 4096*(2*Q)*(slow n)^2 := by gcongr
    _ = _ := by ring

theorem completed_Lone_cost {n Q P : ℕ} (hn : 2≤n) (lo : (n:ℝ)^(1/3:ℝ)/2 ≤ Q) (hP : P≤n) :
    8*Real.log ((P:ℝ)+2)*(1+4*Real.pi*(height n:ℝ)/Q) ≤
      (16*(1+32768*Real.pi))*(slow n)^3 := by
  have sl := slow_ge_one (show 1≤n by omega)
  have sl0 := zero_le_one.trans sl
  have val := height_over_block hn lo
  have sl2 : (1:ℝ)≤(slow n)^2 := one_le_pow₀ sl
  have mid : 1+4*Real.pi*(height n:ℝ)/Q ≤ (1+32768*Real.pi)*(slow n)^2 := by
    rw [mul_div_assoc]
    calc
      _ ≤ (slow n)^2 + (4*Real.pi)*(8192*(slow n)^2) := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ 8*(2*slow n)*((1+32768*Real.pi)*(slow n)^2) := by
      apply mul_le_mul _ mid (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (short_log_bound hn hP) (by norm_num)
    _ = _ := by ring

end
end GoldbachB22GcdGrowth
end

section
namespace GoldbachB22ResonantTrace
noncomputable section
open Finset MeasureTheory GoldbachB22ResonantCompletion GoldbachB22ResonantRectangle
open GoldbachB22ResonantGeometry GoldbachB22ResonantIntegration GoldbachB22GcdBridge
open GoldbachTransitionSquare
open scoped Classical
local instance au (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

def signal (n U : ℕ) (B : Box) := coreBlock n U B.lo B.hi B.len

theorem signal_continuous (n U : ℕ) (B : Box) : Continuous (signal n U B) := by
  unfold signal coreBlock productBlock OAI.LargePrimeGaps.bvExp
  fun_prop

theorem phase_center {q : ℕ} [NeZero q] (n : ℕ) (u : (ZMod q)ˣ) :
    gaussPhase n q u = phase (-(n:ℝ)*((u:ZMod q).val/q)) := by
  have form := ZMod.stdAddChar_coe (N:=q) ((-(n:ℤ))*((u:ZMod q).val:ℤ))
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] at form
  rw [gaussPhase, dite_eq_right (NeZero.ne q), form]
  unfold GoldbachTransitionSquare.phase
  congr 1
  push_cast
  ring

theorem boxValue_integral {q : ℕ} [NeZero q] (n U : ℕ) (B : Box)
    (cap : q ≤ n.sqrt) (u : (ZMod q)ˣ) (β : ℝ) :
    signal n U B (β+((u:ZMod q).val:ℝ)/q) = ∫ t in (0:ℝ)..1, boxValue n U B β t q u := by
  rw [add_comm]
  simpa only [signal,boxValue,dite_eq_right (NeZero.ne q),boxLayer,completedRows] using
    core_integral_completedRows n U B.lo B.hi B.len cap u β

theorem boxValue_continuous {q : ℕ} [NeZero q] (n U : ℕ) (B : Box)
    (cap : q≤n.sqrt) (u : (ZMod q)ˣ) (β : ℝ) :
    Continuous (fun t => boxValue n U B β t q u) := by
  simpa only [boxValue,dite_eq_right (NeZero.ne q),boxLayer,completedRows] using
    completedRows_continuous n U B.lo B.hi B.len cap u β

theorem signedAt_box_norm {q : ℕ} [NeZero q] (n U : ℕ) (A B : Box)
    (cap : q≤n.sqrt) (β : ℝ) :
    ‖signedAt n q (signal n U A) (signal n U B) β‖ =
    ‖GoldbachB22ResonantIntegration.row univ (gaussPhase n q)
      (fun i => ∫ t in (0:ℝ)..1, boxValue n U A β t q i)
      (fun i => ∫ t in (0:ℝ)..1, boxValue n U B β t q i)‖ := by
  have eqn : signedAt n q (signal n U A) (signal n U B) β =
      phase (-(n:ℝ)*β) * GoldbachB22ResonantIntegration.row univ (gaussPhase n q)
      (fun i => ∫ t in (0:ℝ)..1, boxValue n U A β t q i)
      (fun i => ∫ t in (0:ℝ)..1, boxValue n U B β t q i) := by
    unfold signedAt GoldbachB22ResonantIntegration.row
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    dsimp only
    rw [boxValue_integral n U A cap u β, boxValue_integral n U B cap u β, phase_center]
    have phaseAdd (x y : ℝ) : phase (x+y)=phase x*phase y := by
      unfold GoldbachTransitionSquare.phase
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_add,phaseAdd]
    ring
  rw [eqn,norm_mul,norm_phase,one_mul]

def scalarTag (n Q d T : ℕ) (A B : Box) :=
    ((n.divisors.card:ℝ)*Real.sqrt ((2*(Q:ℝ))*d))*
        (Real.sqrt (largeSieveCost n Q d T A)*Real.sqrt (largeSieveCost n Q d T B))

def waveBudget (P : ℕ) (H Q : ℝ) := 8*Real.log ((P:ℝ)+2)*(1+4*Real.pi*H/Q)

theorem small_stratum_arc {n Q d T H : ℕ} (hn : 0<n) (hQ : 0<Q) (hd : 0<d)
    (K : Finset ℕ) (hk : K⊆Ioc Q (2*Q)) (stratum : ∀ q∈K,q.gcd n=d)
    (hdiv : ∀ v∈Ioc 0 (2*Q), v.divisors.card≤T) (cap : 2*Q≤n.sqrt)
    (U : ℕ) (A B : Box) (hA : A.hi≤2*Q) (hB : B.hi≤2*Q) (ha : A.len≤n) (hb : B.len≤n)
    (ap : A.hi*A.len≤2*n) (bp : B.hi*B.len≤2*n) :
    (∑ q∈K, ‖∫ β in -((H:ℝ)/n/q)..((H:ℝ)/n/q), signedAt n q (signal n U A) (signal n U B) β‖) ≤
    (2*(H:ℝ)/((n:ℝ)*Q))*scalarTag n Q d T A B*waveBudget A.len H Q*waveBudget B.len H Q := by
  let radius := (H:ℝ)/((n:ℝ)*Q)
  have Rp : 0≤radius := by dsimp [radius]; positivity
  have hp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have piece (β : ℝ) (hβ : β∈Set.Icc (-radius) radius) :
      (∑ q∈K, ‖signedAt n q (signal n U A) (signal n U B) β‖) ≤
      scalarTag n Q d T A B*waveBudget A.len H Q*waveBudget B.len H Q := by
    have active {q : ℕ} (k : q∈K) : q≤n.sqrt := (mem_Ioc.mp (hk k)).2.trans cap
    have cts (D : Box) (q : ℕ) (k : q∈K) (u : (ZMod q)ˣ) :
        Continuous (fun t => boxValue n U D β t q u) := by
      let : NeZero q := ⟨(hQ.trans (mem_Ioc.mp (hk k)).1).ne'⟩
      exact boxValue_continuous n U D (active k) u β
    have first (q : ℕ) (k : q∈K) : ‖signedAt n q (signal n U A) (signal n U B) β‖ =
        ‖GoldbachB22ResonantIntegration.row univ (gaussPhase n q)
          (fun i => ∫ t in (0:ℝ)..1, boxValue n U A β t q i)
          (fun i => ∫ t in (0:ℝ)..1, boxValue n U B β t q i)‖ := by
      let : NeZero q := ⟨(hQ.trans (mem_Ioc.mp (hk k)).1).ne'⟩
      exact signedAt_box_norm n U A B (active k) β
    have both := weight_both K (fun q => (univ : Finset (ZMod q)ˣ)) (gaussPhase n)
      (fun q u t => boxValue n U A β t q u) (fun q u t => boxValue n U B β t q u)
      (completionEnvelope A.hi A.len β) (completionEnvelope B.hi B.len β)
      (fun q hq i _ => cts A q hq i) (fun q hq i _ => cts B q hq i)
      (envelope_continuous ..) (envelope_continuous ..) (scalarTag n Q d T A B)
      (fun t ht u hu => completed_block_pair hn hQ hd K hk stratum hdiv cap U A B hA hB ha hb β t u ht hu)
    refine (sum_congr rfl first).trans_le (both.trans ?_)
    have bet := abs_le.mpr hβ
    have evA := integral_completionEnvelope_on_arc hn hQ ap β (H:ℝ) bet
    have evB := integral_completionEnvelope_on_arc hn hQ bp β (H:ℝ) bet
    have pos (D : Box) : 0 ≤ ∫ t in (0:ℝ)..1, completionEnvelope D.hi D.len β t :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => envelope_nonneg ..)
    have Cpos : 0 ≤ scalarTag n Q d T A B := by unfold scalarTag; positivity
    apply mul_le_mul (mul_le_mul_of_nonneg_left evA Cpos) evB (pos B)
    exact mul_nonneg Cpos ((pos A).trans evA)
  have radii (q : ℕ) (hq : q∈K) : 0≤(H:ℝ)/n/q ∧ (H:ℝ)/n/q ≤ radius := by
    constructor
    · positivity
    · dsimp [radius]
      rw [←div_div]
      exact div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast (mem_Ioc.mp (hk hq)).1.le)
  have est := moving_width_sum K (fun q : ℕ => (H:ℝ)/n/q) Rp radii
    (fun q => signedAt n q (signal n U A) (signal n U B))
    (fun q _ => signedAt_cont n q (signal_continuous n U A) (signal_continuous n U B)) piece
  exact est.trans_eq (by dsimp [radius]; ring)

end
end GoldbachB22ResonantTrace
end

section
namespace GoldbachB22GcdGrowth
noncomputable section
open GoldbachB22ResonantBudget

def scaledMass (A P Q d T v y : ℝ) :=
  128*(A/d)*T^6*v*(1+A*d/Q)*(P+(2*Q)^2)*(P*y^2)

theorem small_mass_endpoint {t S H Q d u T v y A P : ℝ} (t1 : 1≤t) (S1 : 1≤S)
    (h0 : 0≤H) (hH : H≤t^24*S) (Qp : 0<Q)
    (Q1 : t^24≤2*Q) (Q2 : Q≤t^24*S) (d1 : 1≤d) (d2 : d≤t^22)
    (u0 : 0≤u) (uS : u≤S) (T0 : 0≤T) (TS : T≤S) (v0 : 0≤v) (vS : v≤S)
    (y0 : 0≤y) (yS : y≤S)
    (a0 : 0≤A) (a1 : A≤t^24) (p0 : 0≤P) (p1 : P≤2*t^54) (prod : A*P≤2*t^72) :
    (2*H/(t^72*Q)*u*Real.sqrt (2*Q*d))*scaledMass A P Q d T v y ≤
      81920*S^13*t^71 := by
  have tpos := zero_lt_one.trans_le t1
  have Spos := zero_lt_one.trans_le S1
  have dpos := zero_lt_one.trans_le d1
  have base := smaller_gcd t1 S1 h0 hH Qp Q1 Q2 a0 a1 p0 p1 prod d1 d2
  have rpos := Real.sqrt_pos.mpr (mul_pos Qp dpos)
  have sqr : Real.sqrt (2*Q*d) ≤ 2*Real.sqrt (Q*d) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg Qp.le dpos.le]
  have pq : P+(2*Q)^2 ≤ 4*(P+Q^2) := by nlinarith
  have bud : u*T^6*v*y^2 ≤ S^10 := by
    calc
      _ ≤ S*S^6*S*S^2 := by gcongr
      _ = _ := by ring
  have rdiv : Real.sqrt (Q*d)/(Q*d) = 1/Real.sqrt (Q*d) := by
    apply (div_eq_div_iff (mul_pos Qp dpos).ne' rpos.ne').mpr
    rw [←sq,Real.sq_sqrt (by positivity),one_mul]
  let B := H/(t^72*Real.sqrt (Q*d))*(A*(1+A*d/Q)*(P+Q^2)*P)
  have bp : 0≤ B := by dsimp [B]; positivity
  unfold scaledMass
  calc
    _ ≤ (2*H/(t^72*Q)*u*(2*Real.sqrt (Q*d)))*
        (128*(A/d)*T^6*v*(1+A*d/Q)*(4*(P+Q^2))*(P*y^2)) := by gcongr
    _ = (Real.sqrt (Q*d)/(Q*d)) * (2048*(u*T^6*v*y^2)*(H/t^72)*(A*(1+A*d/Q)*(P+Q^2)*P)) := by
      field_simp
      ring
    _ = (2048*(u*T^6*v*y^2))*B := by
      rw [rdiv]
      dsimp [B]
      ring
    _ ≤ (2048*S^10)*(40*S^3*t^71) := mul_le_mul (mul_le_mul_of_nonneg_left bud (by norm_num))
      base bp (by positivity)
    _ = _ := by ring

theorem small_pair_endpoint {S t c M₁ M₂ E₁ E₂ : ℝ}
    (S1 : 1≤S) (t0 : 0≤t) (c0 : 0≤c) (m₁ : 0≤M₁) (m₂ : 0≤M₂)
    (e₁ : 0≤E₁) (e₂ : 0≤E₂) (h₁ : c*M₁≤81920*S^13*t^71) (h₂ : c*M₂≤81920*S^13*t^71)
    (f₁ : E₁≤10*S) (f₂ : E₂≤10*S) :
    c*Real.sqrt M₁*Real.sqrt M₂*E₁*E₂ ≤ 100000000*S^20*t^71 := by
  have geom : Real.sqrt M₁*Real.sqrt M₂ ≤ (M₁+M₂)/2 := by
    nlinarith [sq_nonneg (Real.sqrt M₁-Real.sqrt M₂), Real.sq_sqrt m₁, Real.sq_sqrt m₂]
  have start : c*Real.sqrt M₁*Real.sqrt M₂ ≤ 81920*S^13*t^71 := by
    have cc := mul_le_mul_of_nonneg_left geom c0
    linarith only [cc,h₁,h₂,show c*Real.sqrt M₁*Real.sqrt M₂=c*(Real.sqrt M₁*Real.sqrt M₂) by ring,
      show c*((M₁+M₂)/2)=(c*M₁+c*M₂)/2 by ring]
  have Sp := zero_lt_one.trans_le S1
  calc
    _ ≤ (81920*S^13*t^71)*(10*S)*(10*S) := by gcongr
    _ = 8192000*S^15*t^71 := by ring
    _ ≤ _ := by
      have pw : S^15 ≤ S^20 := pow_le_pow_right₀ S1 (by decide)
      gcongr
      norm_num
end
end GoldbachB22GcdGrowth
end

section
namespace GoldbachB22GcdGrowth
open Finset Filter GoldbachBandExponent GoldbachTransitionSquare
noncomputable section

def deskScale (n : ℕ) := (100000*(1+Real.pi))*(slow n)^8

theorem scale_dominates {n : ℕ} (hn : 1≤n) {k : ℕ} (hk : k≤8) :
    100000*(slow n)^k ≤ deskScale n := by
  have sl := slow_ge_one hn
  exact mul_le_mul (by nlinarith [Real.pi_pos] : (100000:ℝ) ≤ 100000*(1+Real.pi))
    (pow_le_pow_right₀ sl hk) (pow_nonneg (zero_le_one.trans sl) _) (by positivity)

theorem scale_one {n : ℕ} (hn : 1≤n) : 1 ≤ deskScale n := by
  have h := scale_dominates hn (k:=0) (by decide)
  norm_num at h
  linarith

theorem slow_le_scale {n : ℕ} (hn : 1≤n) : slow n ≤ deskScale n := by
  have h := scale_dominates hn (k:=1) (by decide)
  rw [pow_one] at h
  linarith [slow_ge_one hn]

theorem dyadic_count_scale {n m : ℕ} (hn : 2≤n) (hm : m≤n+2) :
    ((Nat.log 2 m + 1:ℕ):ℝ) ≤ deskScale n := by
  have le : (Nat.log 2 m:ℝ) ≤ (Nat.log 2 (n+2):ℝ) := by exact_mod_cast Nat.log_mono_right hm
  have hh := binary_log_bound n hn
  have nn : 1≤n := by omega
  have h := scale_dominates nn (k:=1) (by decide)
  rw [pow_one] at h
  push_cast
  have logS : Real.log n ≤ slow n := by dsimp [slow]; linarith [Nat.cast_nonneg (α:=ℝ) (tauMax n)]
  linarith [slow_ge_one nn]

theorem completion_cost_scale {n Q P : ℕ} (hn : 2≤n) (lo : (n:ℝ)^(1/3:ℝ)/2 ≤ Q) (hP : P≤n) :
    8*Real.log ((P:ℝ)+2)*(1+4*Real.pi*(height n:ℝ)/Q) ≤ 10*deskScale n := by
  have sl := slow_ge_one (show 1≤n by omega)
  have e1 := completed_Lone_cost hn lo hP
  refine e1.trans ?_
  calc
    _ ≤ (10*(100000*(1+Real.pi)))*(slow n)^8 := mul_le_mul (by nlinarith [Real.pi_pos])
      (pow_le_pow_right₀ sl (by decide)) (pow_nonneg (zero_le_one.trans sl) _) (by positivity)
    _ = _ := by unfold deskScale; ring

theorem witness_Q {n Q q : ℕ} (hb : cutoffB n < q) (hw : q ≤ logCut n)
    (lo : Q<q) (hi : q≤2*Q) :
    (rootScale n)^24 ≤ 2*(Q:ℝ) ∧ Q<logCut n := by
  have hfloor : (n:ℝ)^(1/3:ℝ) < q := by
    rw [←Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact hb
  have ht : (rootScale n)^24 = (n:ℝ)^(1/3:ℝ) := by rw [rootScale_pow]; norm_num
  exact ⟨ht ▸ hfloor.le.trans (by exact_mod_cast hi), lo.trans_le hw⟩

theorem natural_mass {n Q d A P : ℕ} (hn : 2≤n) (Qp : 0<Q)
    (loQ : (rootScale n)^24 ≤ 2*(Q:ℝ)) (hiQ : Q < logCut n)
    (dpos : 0<d) (dn : d ∣ n) (dsmall : (d:ℝ) ≤ (rootScale n)^22)
    (Ab : A≤cutoffB n) (Pl : P≤n/(cutoffL n+1)) (size : A*P ≤ 2*n) :
    (2*(height n:ℝ)/((n:ℝ)*Q)*(n.divisors.card:ℝ)*Real.sqrt (2*(Q:ℝ)*d))*
      scaledMass (A:ℝ) P Q d (tauMax n) d.divisors.card (Real.log n) ≤
    81920*(deskScale n)^13*(rootScale n)^71 := by
  have nn : 1≤n := by omega
  have n1 : (1:ℝ)≤n := by exact_mod_cast nn
  have rt (k : ℕ) := rootScale_pow (n:=n) k
  have R24 : (rootScale n)^24=(n:ℝ)^(1/3:ℝ) := by rw [rt]; norm_num
  have R72 : (rootScale n)^72=(n:ℝ) := by rw [rt]; norm_num
  have t1 : 1≤rootScale n := Real.one_le_rpow n1 (by norm_num)
  have S1 := scale_one nn
  have hull := bounds hn
  have lows := short_rootScale (a:=cutoffL n) nn Ab le_rfl
  have cap : (P:ℝ)≤(rootScale n)^54 := (show (P:ℝ)≤(n/(cutoffL n+1):ℕ) by exact_mod_cast Pl).trans lows.2
  have H : (height n:ℝ) ≤ (rootScale n)^24*deskScale n := by
    rw [R24]
    have h := scale_dominates nn (k:=2) (by decide)
    have tail : 4096*(slow n)^2 ≤ deskScale n := by linarith [sq_nonneg (slow n)]
    calc
      _ ≤ 4096*(n:ℝ)^(1/3:ℝ)*(slow n)^2 := hull.2.2.1
      _ = (n:ℝ)^(1/3:ℝ)*(4096*(slow n)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tail (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have Qhi : (Q:ℝ)≤(rootScale n)^24*deskScale n := by
    rw [R24]
    have ce : (Q:ℝ) ≤ (cutoffB n:ℝ)*(logScale n)^8 := (Nat.lt_ceil.mp hiQ).le
    have log0 : 0≤logScale n := by unfold logScale; linarith [Real.log_nonneg n1]
    have pi8 := pow_le_pow_left₀ log0 (logScale_le_slow n) 8
    have d8 := scale_dominates nn (k:=8) (by decide)
    exact ce.trans (mul_le_mul hull.1 (pi8.trans (by linarith [pow_nonneg (zero_le_one.trans (slow_ge_one nn)) 8]))
      (pow_nonneg log0 _) (by positivity))
  have T := (tauMax_le_slow nn).trans (slow_le_scale nn)
  have div (v : ℕ) (vN : v≤n) : (v.divisors.card:ℝ) ≤ deskScale n :=
    (show (v.divisors.card:ℝ) ≤ tauMax n by exact_mod_cast le_tauMax vN).trans T
  have lg : Real.log n ≤ deskScale n := (show Real.log n ≤ slow n by dsimp [slow]; linarith [Nat.cast_nonneg (α:=ℝ) (tauMax n)]).trans (slow_le_scale nn)
  have pp : (A:ℝ)*P ≤ 2*(rootScale n)^72 := by rw [R72]; exact_mod_cast size
  simpa only [R72] using small_mass_endpoint t1 S1 (Nat.cast_nonneg (height n)) H
    (show 0<(Q:ℝ) by exact_mod_cast Qp) loQ Qhi
    (show 1≤(d:ℝ) by exact_mod_cast dpos) dsmall
    (Nat.cast_nonneg _) (div n le_rfl) (Nat.cast_nonneg _) T (Nat.cast_nonneg _) (div d (Nat.le_of_dvd nn dn))
    (Real.log_nonneg n1) lg (Nat.cast_nonneg _) lows.1 (Nat.cast_nonneg _) (by linarith [cap,pow_nonneg (zero_le_one.trans t1) 54]) pp

theorem natural_pair {n Q d A₁ A₂ P₁ P₂ : ℕ} (hn : 2≤n) (Qp : 0<Q)
    (loQ : (rootScale n)^24 ≤ 2*(Q:ℝ)) (hiQ : Q < logCut n)
    (dpos : 0<d) (dn : d ∣ n) (dsmall : (d:ℝ) ≤ (rootScale n)^22)
    (a₁ : A₁≤cutoffB n) (p₁ : P₁≤n/(cutoffL n+1)) (s₁ : A₁*P₁ ≤ 2*n)
    (a₂ : A₂≤cutoffB n) (p₂ : P₂≤n/(cutoffL n+1)) (s₂ : A₂*P₂ ≤ 2*n) :
    (2*(height n:ℝ)/((n:ℝ)*Q)*(n.divisors.card:ℝ)*Real.sqrt (2*(Q:ℝ)*d))*
      Real.sqrt (scaledMass (A₁:ℝ) P₁ Q d (tauMax n) d.divisors.card (Real.log n))*
      Real.sqrt (scaledMass (A₂:ℝ) P₂ Q d (tauMax n) d.divisors.card (Real.log n))*
      (8*Real.log ((P₁:ℝ)+2)*(1+4*Real.pi*(height n:ℝ)/Q))*
      (8*Real.log ((P₂:ℝ)+2)*(1+4*Real.pi*(height n:ℝ)/Q)) ≤
      100000000*(deskScale n)^20*(rootScale n)^71 := by
  have nn : 1≤n := by omega
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast nn
  have low : (n:ℝ)^(1/3:ℝ)/2 ≤ Q := by
    have eqn : (rootScale n)^24 = (n:ℝ)^(1/3:ℝ) := by rw [rootScale_pow]; norm_num
    rw [eqn] at loQ
    linarith
  have e (P : ℕ) : 0 ≤ 8*Real.log ((P:ℝ)+2)*(1+4*Real.pi*(height n:ℝ)/Q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P]))) (by positivity)
  apply small_pair_endpoint (scale_one nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    (by unfold scaledMass; positivity) (by unfold scaledMass; positivity) (e P₁) (e P₂)
    (natural_mass hn Qp loQ hiQ dpos dn dsmall a₁ p₁ s₁)
    (natural_mass hn Qp loQ hiQ dpos dn dsmall a₂ p₂ s₂)
    (completion_cost_scale hn low (p₁.trans (Nat.div_le_self ..)))
    (completion_cost_scale hn low (p₂.trans (Nat.div_le_self ..)))

theorem desk_budget_small (c : ℝ) (m : ℕ) {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, c*(deskScale n)^m*(rootScale n)^71 ≤ e*(n:ℝ) := by
  have h := budget_small (c*(100000*(1+Real.pi))^m) (8*m) (by norm_num : (71/72:ℝ)<1) he
  filter_upwards [h] with n hn
  rw [deskScale,mul_pow,←pow_mul,rootScale_pow]
  push_cast
  calc
    _ = (c*(100000*(1+Real.pi))^m)*(slow n)^(8*m)*(n:ℝ)^(71/72:ℝ) := by ring
    _ ≤ _ := hn

end
end GoldbachB22GcdGrowth
end

section
namespace GoldbachB22GcdGrowth
noncomputable section
open GoldbachBandExponent GoldbachTransitionSquare

theorem rootScale_one {n : ℕ} (hn : 1≤n) : 1≤rootScale n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
theorem rootScale_24 (n : ℕ) : (rootScale n)^24=(n:ℝ)^(1/3:ℝ) := by rw [rootScale_pow]; norm_num
theorem rootScale_72 (n : ℕ) : (rootScale n)^72=(n:ℝ) := by rw [rootScale_pow]; norm_num

theorem divisors_le_deskScale {n v : ℕ} (hn : 1≤n) (hv : v≤n) :
    (v.divisors.card:ℝ) ≤ deskScale n :=
  (show (v.divisors.card:ℝ)≤tauMax n by exact_mod_cast le_tauMax hv).trans
    ((tauMax_le_slow hn).trans (slow_le_scale hn))

theorem height_le_deskScale {n : ℕ} (hn : 2≤n) :
    (height n:ℝ) ≤ (rootScale n)^24 * deskScale n := by
  have one : 1≤n := by omega
  have hh := (bounds hn).2.2.1
  have ss := scale_dominates one (k:=2) (by decide)
  rw [rootScale_24]
  calc
    _ ≤ 4096*(n:ℝ)^(1/3:ℝ)*(slow n)^2 := hh
    _ = (n:ℝ)^(1/3:ℝ)*(4096*(slow n)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (slow n)]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem logCut_le_deskScale {n : ℕ} (hn : 2≤n) :
    (logCut n:ℝ) ≤ (rootScale n)^24 * deskScale n := by
  have one : 1≤n := by omega
  have hh := (bounds hn).2.2.2
  have ss := scale_dominates one (k:=8) (by decide)
  have cost : 2*(slow n)^8 ≤ deskScale n := by linarith [pow_nonneg (zero_le_one.trans (slow_ge_one one)) 8]
  rw [rootScale_24]
  calc
    _ ≤ 2*(n:ℝ)^(1/3:ℝ)*(slow n)^8 := hh
    _ = (n:ℝ)^(1/3:ℝ)*(2*(slow n)^8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cost (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem log_plus_two_le_scale {n : ℕ} (hn : 2≤n) :
    Real.log ((n:ℝ)+2) ≤ deskScale n := by
  have nn : 1≤n := by omega
  have small := short_log_bound hn (le_refl n)
  have ss := scale_dominates nn (k:=1) (by decide)
  rw [pow_one] at ss
  linarith [slow_ge_one nn]

theorem pi_le_scale {n : ℕ} (hn : 1≤n) : Real.pi ≤ deskScale n := by
  have eight : (1:ℝ) ≤ (slow n)^8 := one_le_pow₀ (slow_ge_one hn)
  unfold deskScale
  have h := mul_le_mul_of_nonneg_left eight (by positivity : (0:ℝ)≤100000*(1+Real.pi))
  linarith [Real.pi_pos]

theorem cutoffU_squared {n : ℕ} :
    (cutoffU n:ℝ)^2 ≤ (rootScale n)^9 := by
  have h : (cutoffU n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((n:ℝ)^(1/16:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = _ := by
      rw [←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg _), rootScale_pow]
      norm_num
end
end GoldbachB22GcdGrowth
end

section
namespace GoldbachB22ResonantGlobal
open Finset MeasureTheory Filter Topology GoldbachTransitionSquare GoldbachBandExponent GoldbachB22Band
open GoldbachB22ResonantGeometry GoldbachB22ResonantDyads
noncomputable section

def upperDen (n : ℕ) := min (ceilingDenom n) (logCut n)

def stratum (n j d : ℕ) : Finset ℕ :=
  (slice (Ioc (cutoffB n) (upperDen n)) j).filter fun q => q.gcd n=d

def blockArc (n i k q : ℕ) : ℂ :=
  ∫ β in -((height n:ℝ)/n/q)..((height n:ℝ)/n/q),
    signedAt n q (block n (cutoffU n) (cutoffL n) (cutoffB n) i)
      (block n (cutoffU n) (cutoffL n) (cutoffB n) k) β

def LocalBudget (n : ℕ) (M : ℝ) : Prop :=
  ∀ i ∈ range (Nat.log 2 (cutoffB n)+1), ∀ k ∈ range (Nat.log 2 (cutoffB n)+1),
    ∀ j ∈ range (Nat.log 2 n+1), ∀ d ∈ n.divisors, (stratum n j d).Nonempty →
      (∑ q ∈ stratum n j d, ‖blockArc n i k q‖) ≤ M

def globalCost (n : ℕ) (M : ℝ) := ((Nat.log 2 n+1:ℕ):ℝ)^3*(n.divisors.card:ℝ)*M

def coreValueAt (n : ℕ) :=
  let C := core n (cutoffU n) (cutoffL n) (cutoffB n)
  pairIntegral (transitionSet n) n C C

theorem wide_mono {n H A B : ℕ} (h : A≤B) : wide n A H ⊆ wide n B H := by
  rintro x ⟨q,a,hq,hA,ha,hc,hx⟩
  exact ⟨q,a,hq,hA.trans h,ha,hc,hx⟩

theorem transition_shell (n : ℕ) : transitionSet n =
    wide n (upperDen n) (height n) \ wide n (cutoffB n) (height n) := by
  unfold transitionSet shell upperDen
  ext t
  by_cases h : ceilingDenom n ≤ logCut n
  · rw [min_eq_left h]
    have incl := wide_mono (n:=n) (H:=height n) h
    exact ⟨fun ht => ht.1, fun ht => ⟨ht,incl ht.1⟩⟩
  · rw [min_eq_right (le_of_not_ge h)]
    have incl := wide_mono (n:=n) (H:=height n) (le_of_not_ge h)
    exact ⟨fun ht => ⟨ht.2,ht.1.2⟩, fun ht => ⟨⟨incl ht.1,ht.2⟩,ht.1⟩⟩

theorem den_bounds (n : ℕ) (hn : 2≤n) :
    1≤cutoffB n ∧ cutoffB n ≤ upperDen n ∧ upperDen n ≤ n ∧ 1≤cutoffL n := by
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have b := shell_mono_cut n hn
  have hL : 1 ≤ cutoffL n := Nat.floor_pos.mpr (Real.one_le_rpow n1 (by norm_num))
  have ceilcap : ceilingDenom n ≤ n := by
    apply max_le
    · apply Nat.floor_le_of_le
      exact Real.rpow_le_self_of_one_le n1 (by norm_num)
    · apply Nat.floor_le_of_le
      exact Real.rpow_le_self_of_one_le n1 (by norm_num)
  exact ⟨b.1, le_min (le_max_left ..) b.2, (min_le_left ..).trans ceilcap, hL⟩

theorem band_separated : ∀ᶠ n : ℕ in atTop,
    (height n:ℝ)/n<1 ∧ 2*(upperDen n:ℝ)*((height n:ℝ)/n)<1 := by
  have little : Tendsto (fun n : ℕ => (Real.log n)^2/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) := by
    have r := (isLittleO_log_rpow_rpow_atTop (2:ℕ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Function.comp_def] using
      r.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,little.eventually_lt_const (by norm_num : (0:ℝ)<1/16384)] with n hn hl
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := zero_lt_one.trans_le n1
  have cap : (upperDen n:ℝ) ≤ (n:ℝ)^(5/12:ℝ) := by
    have le : (upperDen n:ℝ) ≤ (ceilingDenom n:ℝ) := by
      unfold upperDen
      exact_mod_cast min_le_left (ceilingDenom n) (logCut n)
    refine le.trans ?_
    unfold ceilingDenom
    rw [Nat.cast_max]
    apply max_le
    · exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))
    · exact Nat.floor_le (by positivity)
  have lg := B13NondividingResidueReductionProof.DyadicMixedB4Scale.log2_le_four_log n hn
  have hc : (height n:ℝ) ≤ 4096*(n:ℝ)^(1/3:ℝ)*(Real.log n)^2 := by
    unfold height
    push_cast
    have bp : (cutoffB n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    calc
      _ ≤ 256*(n:ℝ)^(1/3:ℝ)*(4*Real.log n)^2 := by gcongr
      _ = _ := by ring
  have ld : (Real.log n)^2 < (1/16384:ℝ)*(n:ℝ)^(1/4:ℝ) :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos np _)).mp hl
  have bound : 2*(upperDen n:ℝ)*(height n:ℝ) < n := by
    calc
      _ ≤ 2*(n:ℝ)^(5/12:ℝ)*(4096*(n:ℝ)^(1/3:ℝ)*(Real.log n)^2) := by gcongr
      _ < 2*(n:ℝ)^(5/12:ℝ)*(4096*(n:ℝ)^(1/3:ℝ)*((1/16384:ℝ)*(n:ℝ)^(1/4:ℝ))) := by gcongr
      _ = (1/2:ℝ)*((n:ℝ)^(5/12:ℝ)*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/4:ℝ)) := by ring
      _ = (1/2:ℝ)*n := by rw [← Real.rpow_add np,← Real.rpow_add np]; norm_num
      _ < _ := by linarith
  have dp : (1:ℝ)≤upperDen n := by exact_mod_cast (den_bounds n hn).1.trans (den_bounds n hn).2.1
  constructor
  · apply (div_lt_iff₀ np).mpr
    have hh := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)≤2*(upperDen n:ℝ)) (Nat.cast_nonneg (α:=ℝ) (height n))
    linarith
  · rw [← mul_div_assoc]
    exact (div_lt_iff₀ np).mpr (by simpa only [one_mul] using bound)

theorem core_global_bound (n : ℕ) (hn : 2≤n) {M : ℝ} (hm : 0≤M) (localBound : LocalBudget n M)
    (size : (height n:ℝ)/n<1) (sep : 2*(upperDen n:ℝ)*((height n:ℝ)/n)<1) :
    ‖coreValueAt n‖ ≤ globalCost n M := by
  classical
  obtain ⟨hp,hbd,hdn,hl⟩ := den_bounds n hn
  let B := cutoffB n
  let J := range (Nat.log 2 n+1)
  let S := Ioc B (upperDen n)
  let C := ((Nat.log 2 n+1:ℕ):ℝ)
  have measurable : MeasurableSet (transitionSet n) := by
    rw [transition_shell]
    exact (wide_measurable ..).diff (wide_measurable ..)
  have row (i : ℕ) (hi : i ∈ range (Nat.log 2 B+1)) (k : ℕ) (hk : k∈range (Nat.log 2 B+1)) :
      ‖blockPair (transitionSet n) n (cutoffU n) (cutoffL n) B i k‖ ≤ C*(n.divisors.card:ℝ)*M := by
    unfold blockPair
    rw [transition_shell, signed_shell hp hbd size sep _ _ (block_continuous ..) (block_continuous ..)]
    change ‖∑ q ∈ S, blockArc n i k q‖ ≤ _
    apply (norm_sum_le ..).trans
    rw [slice_sum S n (fun q hq => (mem_Ioc.mp hq).2.trans hdn)]
    have one (j : ℕ) (hj : j∈J) :
        (∑ q ∈ slice S j, ‖blockArc n i k q‖) ≤ (n.divisors.card:ℝ)*M := by
      have split : (∑ d ∈ n.divisors, ∑ q ∈ stratum n j d, ‖blockArc n i k q‖) =
          ∑ q ∈ slice S j, ‖blockArc n i k q‖ := by
        apply sum_fiberwise_of_maps_to
        exact fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, by omega⟩
      rw [← split]
      calc
        _ ≤ ∑ _d ∈ n.divisors, M := by
          refine sum_le_sum fun d hd => ?_
          by_cases he : (stratum n j d).Nonempty
          · exact localBound i hi k hk j hj d hd he
          · simpa [not_nonempty_iff_eq_empty.mp he] using hm
        _ = _ := by simp
    calc
      _ ≤ ∑ _j ∈ J, (n.divisors.card:ℝ)*M := sum_le_sum one
      _ = _ := by simp [J,C]; ring
  have all := core_pair_uniform (transitionSet n) measurable n (cutoffU n) (cutoffL n) B hl
    (C*(n.divisors.card:ℝ)*M) row
  have bc : ((Nat.log 2 B+1:ℕ):ℝ) ≤ C := by
    dsimp only [B,C]
    have low : Nat.log 2 (cutoffB n) ≤ Nat.log 2 n := Nat.log_mono_right (hbd.trans hdn)
    exact_mod_cast Nat.add_le_add_right low 1
  apply all.trans
  calc
    _ ≤ C^2*(C*(n.divisors.card:ℝ)*M) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) bc 2) (by dsimp [C]; positivity)
    _ = globalCost n M := by unfold globalCost; dsimp [C]; ring

theorem transition_from_local
    (budget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ M : ℝ, 0≤M ∧ LocalBudget n M ∧ globalCost n M ≤ ε*(n:ℝ)) :
    smallEven transitionValue := by
  have coreSmall : smallEven coreValueAt := by
    intro ε hε
    obtain ⟨N,bound⟩ := eventually_atTop.mp ((budget ε hε).and band_separated)
    refine ⟨max N 2, fun n hn _ => ?_⟩
    obtain ⟨⟨M,hm,loc,cap⟩,geom⟩ := bound n ((le_max_left ..).trans hn)
    exact (core_global_bound n ((le_max_right ..).trans hn) hm loc geom.1 geom.2).trans cap
  apply smallEven_transfer (g:=coreValueAt) _ coreSmall
  intro ε hε
  obtain ⟨K,_,saving⟩ := transition_power_saving
  have lim : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(1/32):ℝ)) atTop (𝓝 0) := by
    have r := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/32)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x:=K)).mul r
  filter_upwards [eventually_ge_atTop 1,lim.eventually_lt_const hε] with n hn h
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have meas : MeasurableSet (transitionSet n) := by
    rw [transition_shell]
    exact (wide_measurable ..).diff (wide_measurable ..)
  have est := saving n (cutoffU n) (cutoffL n) (cutoffB n) hn (Nat.floor_le (by positivity))
    (transitionSet n) meas
  refine est.trans ?_
  calc
    _ = (K*(n:ℝ)^(-(1/32):ℝ))*(n:ℝ) := by
      rw [mul_assoc,show (124/128:ℝ) = -(1/32:ℝ)+1 by norm_num, Real.rpow_add np,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h.le np.le

end
end GoldbachB22ResonantGlobal
end

section
namespace GoldbachB22ResonantGlobal
open Finset MeasureTheory Filter GoldbachTransitionSquare GoldbachBandExponent
open GoldbachB22ResonantTrace GoldbachB22ResonantDyads GoldbachB22GcdGrowth
noncomputable section

def dyadBox (n i : ℕ) : Box :=
  ⟨lo (cutoffL n) i, hi (cutoffB n) i, longCap n (cutoffL n) i⟩

theorem stratum_data {n j d : ℕ} (hn : 2≤n) (hne : (stratum n j d).Nonempty) :
    stratum n j d ⊆ Ioc (2^j) (2*(2^j)) ∧
    (rootScale n)^24 ≤ 2*((2^j:ℕ):ℝ) ∧ 2^j<logCut n ∧ cutoffB n≤2*(2^j) := by
  have b1 : 1 ≤ cutoffB n := Nat.floor_pos.mpr (Real.one_le_rpow
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num))
  have see (q : ℕ) (hq : q ∈ stratum n j d) :
      q ∈ Ioc (cutoffB n) (upperDen n) ∧ q ∈ Ioc (2^j) (2*(2^j)) := by
    have sm := (mem_filter.mp hq).1
    have interval := (mem_filter.mp sm).1
    exact ⟨interval,mem_Ioc.mpr (slice_bounds sm (b1.trans_lt (mem_Ioc.mp interval).1))⟩
  obtain ⟨q,hq⟩ := hne
  obtain ⟨intq,dy⟩ := see q hq
  obtain ⟨hb,hu⟩ := mem_Ioc.mp intq
  obtain ⟨lo,hi⟩ := mem_Ioc.mp dy
  obtain ⟨Q1,Q2⟩ := witness_Q hb (hu.trans (min_le_right ..)) lo hi
  exact ⟨fun q hq => (see q hq).2,Q1,Q2,hb.le.trans hi⟩

theorem small_stratum_local {n j d i k : ℕ} (hn : 2≤n) (cap : 2*logCut n ≤ n.sqrt)
    (hd : d ∈ n.divisors) (hne : (stratum n j d).Nonempty) (small : (d:ℝ)≤(rootScale n)^22) :
    (∑ q ∈ stratum n j d, ‖blockArc n i k q‖) ≤
      100000000*(deskScale n)^20*(rootScale n)^71 := by
  let Q := 2^j
  let A := dyadBox n i
  let B := dyadBox n k
  have Qp : 0<Q := pow_pos (by decide : (0:ℕ)<2) j
  have np : 0<n := by omega
  have dpos := Nat.pos_of_mem_divisors hd
  obtain ⟨K,Q1,Q2,bQ⟩ := stratum_data hn hne
  have hcap : 2*Q ≤ n.sqrt := (Nat.mul_le_mul_left 2 Q2.le).trans cap
  have ht : ∀ v ∈ Ioc 0 (2*Q), v.divisors.card ≤ tauMax n :=
    fun v hv => le_tauMax ((mem_Ioc.mp hv).2.trans (hcap.trans (Nat.sqrt_le_self n)))
  have sizes (m : ℕ) := block_sizes n (cutoffL n) (cutoffB n) m
  obtain ⟨a₁,p₁,s₁⟩ := sizes i
  obtain ⟨a₂,p₂,s₂⟩ := sizes k
  have bound := small_stratum_arc np Qp dpos (stratum n j d) K
    (fun q hq => (mem_filter.mp hq).2) ht hcap (cutoffU n) A B
    (a₁.trans bQ) (a₂.trans bQ) (p₁.trans (Nat.div_le_self ..))
    (p₂.trans (Nat.div_le_self ..)) s₁ s₂ (H:=height n)
  have numeric := natural_pair hn Qp Q1 Q2 dpos (Nat.dvd_of_mem_divisors hd) small
    a₁ p₁ s₁ a₂ p₂ s₂
  exact bound.trans (by
    simpa only [scalarTag,waveBudget,largeSieveCost,scaledMass,A,B,dyadBox,mul_assoc] using numeric)

theorem global_small_cost (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, globalCost n (100000000*(deskScale n)^20*(rootScale n)^71) ≤ ε*(n:ℝ) := by
  filter_upwards [desk_budget_small 100000000 24 hε, eventually_ge_atTop (2:ℕ)] with n hn two
  have one : 1≤n := by omega
  have j := dyadic_count_scale two (show n≤n+2 by omega)
  have card : (n.divisors.card:ℝ)≤deskScale n :=
    (show (n.divisors.card:ℝ) ≤ tauMax n by exact_mod_cast (le_tauMax (v:=n) le_rfl)).trans
      ((tauMax_le_slow one).trans (slow_le_scale one))
  have ds : 0≤deskScale n := zero_le_one.trans (scale_one one)
  have rt : 0≤rootScale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold globalCost
  calc
    _ ≤ (deskScale n)^3 * deskScale n * (100000000*(deskScale n)^20*(rootScale n)^71) := by gcongr
    _ = 100000000*(deskScale n)^24*(rootScale n)^71 := by ring
    _ ≤ _ := hn

end
end GoldbachB22ResonantGlobal
end

section
namespace GoldbachB22ResonantGlobal
open Finset MeasureTheory GoldbachTransitionSquare GoldbachBandExponent GoldbachB22Band
open GoldbachB22ResonantGeometry GoldbachB22ResonantDyads GoldbachB22ResonantCompletion
noncomputable section

theorem block_arc_raw (n i k q : ℕ) :
    blockArc n i k q = rawCoreArc n (cutoffU n) (lo (cutoffL n) i) (hi (cutoffB n) i)
      (longCap n (cutoffL n) i) (lo (cutoffL n) k) (hi (cutoffB n) k) (longCap n (cutoffL n) k) q (height n) := by
  unfold blockArc rawCoreArc localRadius signedAt block
  simp only [div_div, mul_comm (n:ℝ) (q:ℝ), add_comm]

theorem high_stratum_bound (n i k j d : ℕ) (t S : ℝ) (hn : 2≤n) (ht : 1≤t)
    (hS : 1≤S) (hpi : Real.pi≤S) (nt : (n:ℝ)=t^72)
    (ln : Real.log ((n:ℝ)+2) ≤ S) (tau : ∀ v ≤ n, (v.divisors.card:ℝ) ≤ S)
    (heightBound : (height n:ℝ) ≤ t^24*S) (cut : (logCut n:ℝ) ≤ t^24*S)
    (floorBound : t^24 < (cutoffB n:ℝ)+1)
    (longBound : ((n/(cutoffL n+1):ℕ):ℝ) ≤ 2*t^54)
    (shortBound : (cutoffU n:ℝ)^2 ≤ t^9)
    (geo : logCut n ≤ n.sqrt) (high : t^22 ≤ (d:ℝ))
    (witness : (stratum n j d).Nonempty) :
    (∑ q ∈ stratum n j d, ‖blockArc n i k q‖) ≤ 100000000*S^20*t^71 := by
  let K := stratum n j d
  let B := cutoffB n
  let L := cutoffL n
  let Q := 2^j
  let P := n/(L+1)
  have tp : 0<t := zero_lt_one.trans_le ht
  have np : 0<n := by omega
  have qp : 0<Q := pow_pos (by decide) _
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  obtain ⟨b1,ble,tn,l1⟩ := den_bounds n hn
  have bn : B≤n := ble.trans tn
  obtain ⟨ai,pi,_⟩ := block_sizes n L B i
  obtain ⟨ak,pk,_⟩ := block_sizes n L B k
  have ll (m:ℕ) : 1≤lo L m := l1.trans (le_max_left ..)
  have allq (q:ℕ) (mem : q ∈ K) : B<q ∧ q≤upperDen n ∧ Q<q ∧ q≤2*Q ∧ d∣q := by
    obtain ⟨sm,div⟩ := mem_filter.mp mem
    obtain ⟨bl,up⟩ := mem_Ioc.mp (mem_filter.mp sm).1
    have q2 := slice_bounds sm (lt_of_le_of_lt b1 bl)
    exact ⟨bl,up,q2.1,q2.2,div ▸ Nat.gcd_dvd_left q n⟩
  obtain ⟨q₀,mq⟩ := witness
  obtain ⟨bq,qu,qlo,qhi,_⟩ := allq q₀ mq
  have hlow : t^24 ≤ 2*(Q:ℝ) := floorBound.le.trans (by exact_mod_cast Nat.le_trans (Nat.succ_le_of_lt bq) qhi)
  have hupper : (Q:ℝ) ≤ t^24*S := (show (Q:ℝ) ≤ logCut n by exact_mod_cast qlo.le.trans (qu.trans (min_le_right ..))).trans cut
  have ds : 1 ≤ t^54 := one_le_pow₀ ht
  have Dcap : (n.sqrt:ℝ) ≤ t^54 := by
    have sq : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    rw [nt] at sq
    have r : (n.sqrt:ℝ) ≤ t^36 := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (pow_nonneg tp.le _)).mp
      simpa only [←pow_mul] using sq
    exact r.trans (pow_le_pow_right₀ ht (by decide))
  obtain ⟨logD,logA,logP⟩ := logarithmic_inputs n B P ht nt ln bn longBound (pow_pos tp 54) le_rfl
  have weak := raw_family_bound n (cutoffU n) (lo L i) (hi B i) (longCap n L i)
    (lo L k) (hi B k) (longCap n L k) B P np (ll i) (ll k) ai ak pi pk K Q (t^54) S (height n) qr
    (Nat.cast_nonneg _) (by
      intro q mq
      obtain ⟨bq,up,qlo,_,_⟩ := allq q mq
      have qs := (up.trans (min_le_right ..)).trans geo
      exact ⟨ai.trans_lt bq,ak.trans_lt bq,qs,by exact_mod_cast qlo.le,
        (show (q:ℝ) ≤ n.sqrt by exact_mod_cast qs).trans Dcap,tau q (up.trans tn)⟩)
  have count := modulus_count K Q d (fun q mq => by
    obtain ⟨bq,_,_,qh,dq⟩ := allq q mq
    exact ⟨(Nat.zero_le B).trans_lt bq,qh,dq⟩)
  have last := sparse_family_endpoint n (cutoffU n) B P t S Q (t^54) S (height n) ht hS hpi nt qr
    (zero_le_one.trans hS) le_rfl ds le_rfl logD logA logP (Nat.cast_nonneg _) heightBound hlow
    longBound shortBound K.card d high hupper count
  simp only [block_arc_raw]
  exact (weak.trans last).trans (by gcongr <;> norm_num)
end
end GoldbachB22ResonantGlobal
end

section
namespace GoldbachB22ResonantGlobal
open Finset GoldbachBandExponent GoldbachTransitionSquare GoldbachB22GcdGrowth
noncomputable section

theorem high_stratum_local {n j d i k : ℕ} (hn : 2≤n) (cap : 2*logCut n ≤ n.sqrt)
    (hne : (stratum n j d).Nonempty) (large : (rootScale n)^22 ≤ (d:ℝ)) :
    (∑ q ∈ stratum n j d, ‖blockArc n i k q‖) ≤ 100000000*(deskScale n)^20*(rootScale n)^71 := by
  have nn : 1≤n := by omega
  have lower : (rootScale n)^24 < (cutoffB n:ℝ)+1 := by
    rw [rootScale_24]
    apply Nat.lt_floor_add_one
  have longBound := (short_rootScale nn (le_refl (cutoffB n)) (le_refl (cutoffL n))).2
  exact high_stratum_bound n i k j d (rootScale n) (deskScale n) hn (rootScale_one nn)
    (scale_one nn) (pi_le_scale nn) (rootScale_72 n).symm (log_plus_two_le_scale hn)
    (fun _q hq => divisors_le_deskScale nn hq) (height_le_deskScale hn) (logCut_le_deskScale hn)
    lower (by linarith [pow_nonneg (zero_le_one.trans (rootScale_one nn)) 54])
    cutoffU_squared (by omega) large hne

end
end GoldbachB22ResonantGlobal
end

section
namespace GoldbachB22ResonantGlobal
open Finset Filter GoldbachBandExponent GoldbachB22GcdGrowth GoldbachB22Band GoldbachTransitionSquare
noncomputable section

def PowerBudget : Prop := ∃ c : ℝ, ∃ k : ℕ, 0 ≤ c ∧
  ∀ᶠ n : ℕ in atTop, LocalBudget n (c*(deskScale n)^k*(rootScale n)^71)

theorem transition_of_power_budget (bound : PowerBudget) : smallEven transitionValue := by
  obtain ⟨c,k,hc,hit⟩ := bound
  apply transition_from_local
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℕ),hit,desk_budget_small c (k+4) hε] with n hn loc cap
  have nn : 1≤n := by omega
  have sf : 0≤deskScale n := zero_le_one.trans (scale_one nn)
  have rt : 0≤rootScale n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have div : (n.divisors.card:ℝ)≤deskScale n :=
    (show (n.divisors.card:ℝ)≤tauMax n by exact_mod_cast (le_tauMax (v:=n) le_rfl)).trans
      ((tauMax_le_slow nn).trans (slow_le_scale nn))
  have j := dyadic_count_scale hn (show n≤n+2 by omega)
  refine ⟨c*(deskScale n)^k*(rootScale n)^71,by positivity,loc,?_⟩
  unfold globalCost
  calc
    _ ≤ (deskScale n)^3 * deskScale n * (c*(deskScale n)^k*(rootScale n)^71) := by gcongr
    _ = c*(deskScale n)^(k+4)*(rootScale n)^71 := by rw [pow_add]; ring
    _ ≤ _ := cap

theorem frozen_from_power_budget (bound : PowerBudget) : (
∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8 \ x10 x7).indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ)
) := GoldbachB22Band.frozen_iff_transition.mpr (transition_of_power_budget bound)

end
end GoldbachB22ResonantGlobal
end

section
namespace GoldbachB22ResonantGlobal
open Filter GoldbachB22GcdGrowth
noncomputable section

theorem solved_local : PowerBudget := by
  refine ⟨100000000,20,by norm_num,?_⟩
  filter_upwards [geometric_conditions, eventually_ge_atTop (2:ℕ)] with n geo hn
  intro i _ k _ j _ d hd hne
  rcases le_total (d:ℝ) ((rootScale n)^22) with low | high
  · exact small_stratum_local hn geo.2 hd hne low
  · exact high_stratum_local hn geo.2 hne high

end
end GoldbachB22ResonantGlobal
end

section
theorem Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f : (
∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8 \ x10 x7).indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ)
) := GoldbachB22ResonantGlobal.frozen_from_power_budget GoldbachB22ResonantGlobal.solved_local
end
