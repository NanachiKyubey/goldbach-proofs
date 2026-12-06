import Goldbach.LinnikWindowsAuxMajor
import Goldbach.LinnikWindowsAuxCyclic

/-! The row majorant from the cyclic sum of the lifted product convolutions. -/

namespace Goldbach

open Finset Filter Linnik Linnik.Windows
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

theorem lk_row_majorant_of (hRegion : lk_region) (hCutoff : lk_cutoff)
    (hDeviation : lk_block_deviation) : lk_row_majorant := by
  obtain ⟨A, hA, m₀, hProduct⟩ := lk_product_window_of hRegion hDeviation
  have hConv : Convex ℝ (region lam) :=
    (hRegion.1 lam (by norm_num [lam]) (by norm_num [lam])).2.1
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
  have hWindow (s : ℕ) (hs : s < l) :=
    hProduct (lowLen l m s) (highLen l m s) (by simpa only [(split_lengths hml hs).1] using hm₀)
  have hNonneg (s : ℕ) (hs : s < l) (α : ℝ) : 0 ≤ window l m s α :=
    ((hWindow s hs).1 _).1
  have hLifts (s : ℕ) : ∃ c : Coeff, s < l →
      (∀ α, poly c α = (window l m s α : ℂ)) ∧ supported c (4*2^l) ∧
        (c 0).re ≤ A*D ∧ wiener c ≤ A*W := by
    by_cases hs : s < l
    · obtain ⟨c, hp, hzero, hsupport, hw⟩ := lk_window_lift_of l m s hmpos hml hs
      have hLen := (split_lengths hml hs).1
      refine ⟨c, fun _ => ⟨hp, hsupport, ?_, hw.trans ?_⟩⟩
      · rw [hzero]
        simpa only [hLen] using (hWindow s hs).2.1
      · simpa only [hLen] using (hWindow s hs).2.2.2
    · exact ⟨0, fun h => (hs h).elim⟩
  choose c hc using hLifts
  let ρ : Coeff := ∑ s ∈ range l, c s
  refine ⟨ρ, ?_, ?_, ?_, supported_sum (range l) c _ (fun s hs => (hc s (mem_range.mp hs)).2.1),
    ?_, ?_⟩
  · intro α
    change poly (∑ s ∈ range l, c s) α = ((∑ s ∈ range l, window l m s α : ℝ) : ℂ)
    rw [poly_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun s hs => (hc s (mem_range.mp hs)).1 α
  · intro α
    exact sum_nonneg fun s hs => hNonneg s (mem_range.mp hs) α
  · intro α hα
    obtain ⟨s, hs, hbad⟩ := exists_bad_window hmpos hml hConv hα.2
    calc
      1 ≤ window l m s α := ((hWindow s hs).1 _).2.2 hbad
      _ ≤ omegaRow l Z α := single_le_sum (fun t ht => hNonneg t (mem_range.mp ht) α) (mem_range.mpr hs)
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

end

end Goldbach
