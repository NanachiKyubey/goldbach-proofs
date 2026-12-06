import Goldbach.Linnik4WindowsAuxMajor
import Goldbach.Linnik4WindowsAuxLift
import Goldbach.Linnik4WindowsAuxCyclic
import Goldbach.LinnikDeviation

/-!
# Module 4W: window majorants for the pricing bad set and its translates

Deliverables (namespace `Goldbach`):

* `lk4_row_majorant_of_cutoff (hCutoff : lk_cutoff) (hpos) (hdev : lk4_block_deviation F) :
  lk4_row_majorant F`;
* `lk4_row_majorant_of (hpos) (hdev : lk4_block_deviation F) : lk4_row_majorant F`
  (`lk_cutoff` discharged by importing the proved `LinnikDeviation`).

Plan §2.8(c); port of `LinnikWindows` (`lk_row_majorant_of`). The smoothed indicator of
`productBad2 (region2 F 1) i j (s+1)` (product Fejér kernels of orders `2^i`, `2^j`, generic
Fourier analysis in `Linnik4WindowsAuxProduct`) is the window function; its lift to the circle at
the phase `α + θ` (`Linnik4WindowsAuxLift`; the translate multiplies the coefficient of the
frequency `k` by `e (k θ)`) is a trigonometric polynomial with the same constant term, support and
Wiener norm. The cyclic sum of the windows (`Linnik4WindowsAuxCyclic`) is at least one on
`bad2 F (1 + dil) (Y X) θ`: some window mean leaves the convex polytope `region2 F (1 + dil)`, and
then (`Linnik4WindowsAuxMajor`, dilation `dil` and positive offsets) the whole central rectangle of
that window lies in the bad set of `region2 F 1`, where the smoothing is at least one.
-/

namespace Goldbach.Linnik4.Win

open Goldbach.Linnik

noncomputable section

/-- The smoothed indicator of the bad set of the window `s` of length `m` (low block of length
`lowLen`, high block of length `highLen` starting at exponent `s + 1`), at the lifted point. -/
def win (F : List HalfSpace) (l m s : ℕ) (α : ℝ) : ℝ :=
  smooth (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
    (lowLen l m s) (highLen l m s) (liftPoint s α)

end

end Goldbach.Linnik4.Win

namespace Goldbach

open Finset Filter Linnik Linnik.Windows Linnik4 Linnik4.Win
open scoped Classical Topology

noncomputable section

private lemma eventually_large_blockLength (m₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z → 0 < Z ∧ m₀ ≤ blockLength Z := by
  have hT : Tendsto (fun X : ℕ => x X ^ shortMin) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [shortMin, shortMax])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hT.eventually_ge_atTop ((2^m₀ : ℕ) : ℝ)] with X hX
  intro Z hside
  have hZ : 2^m₀ ≤ Z := by exact_mod_cast hX.trans hside.1
  exact ⟨(by positivity : 0 < 2^m₀).trans_le hZ,
    Nat.le_log_of_pow_le (by decide) (hZ.trans (Nat.le_self_pow (by decide : 3 ≠ 0) Z))⟩

private lemma row_scales (Z : ℕ) (hZ : 0 < Z) :
    let m := blockLength Z
    (Z : ℝ) * (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*(Z : ℝ)^(-(3*rate-1)) ∧
    (2 : ℝ)^((1-rate)*(m : ℝ)/2) / (Z : ℝ) ≤ (Z : ℝ)^(-(3*rate-1)/2) := by
  let m := blockLength Z
  let z : ℝ := Z
  have hz : 0 < z := Nat.cast_pos.mpr hZ
  have ha : 0 ≤ rate := by norm_num [rate]
  have ha' : rate ≤ 1 := by norm_num [rate]
  have hF₁ : (2 : ℝ)^m ≤ z^3 := by
    have h : 2^m ≤ Z^3 := Nat.pow_log_le_self 2 (pow_ne_zero _ hZ.ne')
    change (2 : ℝ)^m ≤ (Z : ℝ)^3
    exact_mod_cast h
  have hF₂ : z^3 / 2 ≤ (2 : ℝ)^m := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← pow_succ]
    have h : Z^3 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    change (Z : ℝ)^3 ≤ (2 : ℝ)^(m+1)
    exact_mod_cast h.le
  have hDiag : (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*z^(-3*rate) := by
    calc
      _ = ((2 : ℝ)^m)^(-rate) := by
        rw [mul_comm (-rate) (m : ℝ)]
        exact Real.rpow_natCast_mul (by norm_num) m (-rate)
      _ ≤ (z^3 / 2)^(-rate) := Real.rpow_le_rpow_of_nonpos (by positivity) hF₂ (neg_nonpos.mpr ha)
      _ = (2 : ℝ)^rate * z^(-3*rate) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
          div_inv_eq_mul, ← Real.rpow_natCast_mul hz.le]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha') (by positivity)
  constructor
  · change z * (2 : ℝ)^(-rate*(m : ℝ)) ≤ 2*z^(-(3*rate-1))
    calc
      _ ≤ z * (2*z^(-3*rate)) := mul_le_mul_of_nonneg_left hDiag hz.le
      _ = 2 * (z^(1 : ℝ) * z^(-3*rate)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hz]; congr 2; ring
  · let b := (1-rate)/2
    have hb : 0 ≤ b := by dsimp [b]; linarith
    change (2 : ℝ)^((1-rate)*(m : ℝ)/2) / z ≤ z^(-(3*rate-1)/2)
    calc
      _ = ((2 : ℝ)^m)^b / z := by
        rw [← Real.rpow_natCast_mul (by norm_num)]
        congr 2
        dsimp [b]
        ring
      _ ≤ (z^3)^b / z := div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hF₁ hb) hz.le
      _ = z^(3*b)/z^(1 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_natCast_mul hz.le]
        norm_num
      _ = _ := by rw [← Real.rpow_sub hz]; congr 1; dsimp [b]; ring

/-- Row majorants for the pricing bad sets and all their translates (plan §2.8(c)). -/
theorem lk4_row_majorant_of_cutoff {F : List HalfSpace} (hCutoff : lk_cutoff)
    (hpos : ∀ h ∈ F, 0 < h.b) (hdev : lk4_block_deviation F) : lk4_row_majorant F := by
  intro θ
  obtain ⟨C, hC, hdev'⟩ := hdev
  obtain ⟨m₀, hm₀pos, hmajor⟩ := majorization hpos
  let A : ℝ := convolutionWeight + convolutionWeight * C +
    2 * Real.sqrt (convolutionWeight^2 * C)
  have h₁ : convolutionWeight ≤ A := by
    dsimp [A]
    linarith [mul_nonneg convolutionWeight_pos.le hC.le, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₂ : convolutionWeight * C ≤ A := by
    dsimp [A]
    linarith [convolutionWeight_pos, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₃ : 2 * Real.sqrt (convolutionWeight^2 * C) ≤ A := by
    dsimp [A]
    linarith [convolutionWeight_pos, mul_nonneg convolutionWeight_pos.le hC.le]
  have hApos : 0 < A := convolutionWeight_pos.trans_le h₁
  refine ⟨2*A, by positivity, ?_⟩
  filter_upwards [eventually_large_blockLength (max 1 m₀), hCutoff.2.2.2] with X hLarge hFits
  intro Z hSide
  let l := ell (Y X)
  let m := blockLength Z
  let D : ℝ := (2 : ℝ)^(-rate*(m : ℝ))
  let W : ℝ := (2 : ℝ)^((1-rate)*(m : ℝ)/2)
  obtain ⟨hZ, hm⟩ := hLarge Z hSide
  have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hm₀ : m₀ ≤ m := (le_max_right 1 m₀).trans hm
  have hmpos : 0 < m := (le_max_left 1 m₀).trans hm
  have hml : m ≤ l := hFits Z hSide
  have hDpos : 0 ≤ D := by positivity
  have hLifts (s : ℕ) : ∃ c : Coeff, s < l →
      (∀ α, poly c α = (win F l m s (α + θ) : ℂ)) ∧ supported c (4*2^l) ∧
        (c 0).re ≤ A*D ∧ wiener c ≤ A*W := by
    by_cases hs : s < l
    · obtain ⟨hLen, hi, hj⟩ := split_lengths hml hs
      have hB := tset_productBad2 F 1 (lowLen l m s) (highLen l m s) (s+1)
      obtain ⟨c, hp, hzero, hsupport, hw⟩ := lift_poly hi hs hj θ
        (smoothCoeff (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
          (lowLen l m s) (highLen l m s))
        (smooth (productBad2 (region2 F 1) (lowLen l m s) (highLen l m s) (s+1))
          (lowLen l m s) (highLen l m s))
        (smooth_fourier hB _ _)
      have hdv := hdev' (lowLen l m s) (highLen l m s) (s+1) (by omega)
      have hwien := smooth_wiener_le hB C hC.le (lowLen l m s) (highLen l m s) hdv
      rw [hLen] at hdv hwien
      refine ⟨c, fun _ => ⟨hp, hsupport, ?_, hw.trans (hwien.trans ?_)⟩⟩
      · rw [hzero, smoothCoeff_zero hB]
        calc
          _ ≤ convolutionWeight * (C * D) :=
            mul_le_mul_of_nonneg_left hdv convolutionWeight_pos.le
          _ = (convolutionWeight * C) * D := by ring
          _ ≤ A * D := mul_le_mul_of_nonneg_right h₂ hDpos
      · exact mul_le_mul_of_nonneg_right h₃ (by positivity)
    · exact ⟨0, fun h => (hs h).elim⟩
  choose c hc using hLifts
  let ρ : Coeff := ∑ s ∈ range l, c s
  have hpoly (α : ℝ) :
      poly ρ α = ((∑ s ∈ range l, win F l m s (α + θ) : ℝ) : ℂ) := by
    change poly (∑ s ∈ range l, c s) α = _
    rw [poly_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun s hs => (hc s (mem_range.mp hs)).1 α
  have hNonneg (s : ℕ) (α : ℝ) : 0 ≤ win F l m s α :=
    (smooth_bounds (tset_productBad2 F 1 _ _ _) _ _ _).1
  refine ⟨ρ, ?_, ?_, ?_, supported_sum (range l) c _ (fun s hs => (hc s (mem_range.mp hs)).2.1),
    ?_, ?_⟩
  · intro α
    rw [hpoly α]
    exact Complex.ofReal_im _
  · intro α
    rw [hpoly α, Complex.ofReal_re]
    exact sum_nonneg fun s _ => hNonneg s _
  · intro α hα
    obtain ⟨s, hs, hbad⟩ := exists_bad_window2 hmpos hml F (1 + dil) hα.2
    have hwin : 1 ≤ win F l m s (α + θ) :=
      hmajor _ _ _ (by rw [(split_lengths hml hs).1]; exact hm₀) _ hbad
    rw [hpoly α, Complex.ofReal_re]
    calc
      1 ≤ win F l m s (α + θ) := hwin
      _ ≤ ∑ t ∈ range l, win F l m t (α + θ) :=
        single_le_sum (fun t _ => hNonneg t _) (mem_range.mpr hs)
  · have hρ : (ρ 0).re ≤ A*l*D := by
      change ((∑ s ∈ range l, c s) 0).re ≤ A*l*D
      rw [Finsupp.finsetSum_apply, Complex.re_sum]
      calc
        _ ≤ ∑ s ∈ range l, A*D := sum_le_sum fun s hs => (hc s (mem_range.mp hs)).2.2.1
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc
      _ ≤ (Z : ℝ)*(A*l*D) := mul_le_mul_of_nonneg_left hρ hZr.le
      _ = (A*l)*((Z : ℝ)*D) := by ring
      _ ≤ (A*l)*(2*(Z : ℝ)^(-(3*rate-1))) :=
        mul_le_mul_of_nonneg_left (row_scales Z hZ).1 (by positivity)
      _ = _ := by ring
  · have hρ : wiener ρ ≤ A*l*W := calc
      _ ≤ ∑ s ∈ range l, wiener (c s) := wiener_sum_le _ _
      _ ≤ ∑ s ∈ range l, A*W := sum_le_sum fun s hs => (hc s (mem_range.mp hs)).2.2.2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc
      _ ≤ (A*l*W)/(Z : ℝ) := div_le_div_of_nonneg_right hρ hZr.le
      _ = (A*l)*(W/Z) := mul_div_assoc _ _ _
      _ ≤ A*l*(Z : ℝ)^(-(3*rate-1)/2) := mul_le_mul_of_nonneg_left (row_scales Z hZ).2 (by positivity)
      _ ≤ _ := by gcongr; linarith

/-- **Deliverable of module 4W.** The allowed hypothesis `lk_cutoff` is discharged by the proved
`LinnikDeviation`. -/
theorem lk4_row_majorant_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hdev : lk4_block_deviation F) : lk4_row_majorant F :=
  lk4_row_majorant_of_cutoff lk_cutoff_of hpos hdev

end

end Goldbach
