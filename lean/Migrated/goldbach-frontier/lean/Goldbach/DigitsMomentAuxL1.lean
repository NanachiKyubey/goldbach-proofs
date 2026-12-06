import Goldbach.DigitsDefs
import Goldbach.ModelMajorAux2

/-!
# Goldbach.DigitsMomentAuxL1: the one-digit L¹ average (module M2, part 2)

Lemma 5.1 of the note in the discrete, one-digit form: for `g ≥ 3`, `b < g`, `t ∈ [0,1)`,
`(1/g) ∑_{c<g} ‖f((c+t)/g)‖ ≤ 4 + log g`, with `f(x) = ∑_{d<g, d≠b} e(d x)`.

Ingredients (all in namespace `Goldbach.DigitsMoment`):

* `norm_digitPoly_le_trivial`: `‖f(x)‖ ≤ g - 1`;
* `norm_digitPoly_le_F`: `‖f(x)‖ ≤ ‖F(x)‖ + 1`, `F(x) = ∑_{d<g} e(d x)` (`f = F - e(b x)`);
* `norm_F_le`: `‖F(x)‖ ≤ 1/(2x) + 1/(2(1-x))` for `0 < x < 1`
  (`ModelMajor.norm_geom_e_le` and `e(x) F(x) = ∑_{k=1}^g e(x)^k`);
* `norm_digitPoly_mid`: for `g = i + j + 3`, `c = i + 1`: `‖f((c+t)/g)‖ ≤ (g/2)/(i+1) + (g/2)/(j+1) + 1`;
* `sum_harm_range`: `∑_{i<n} 1/(i+1) ≤ 1 + log n` (Mathlib `harmonic_le_one_add_log`);
* `localAvg_one_le`: the assembly. The terms `c = 0` and `c = g - 1` are bounded trivially
  (`≤ (g-1)/g < 1` each), the `g - 2` middle terms by the above, and the reflected harmonic sum
  `∑_{i<n} 1/((n-1-i)+1) = ∑_{i<n} 1/(i+1)` (`Finset.sum_range_reflect`) gives `H_{g-2}` in all:
  `localAvg ≤ 3 + H_{g-2} ≤ 4 + log g`.
-/

namespace Goldbach

open Finset Filter
open Goldbach.Digits
open scoped Classical

noncomputable section

namespace DigitsMoment

/-- Trivial bound: `‖f(x)‖ ≤ g - 1` (the `g - 1` unimodular terms). -/
theorem norm_digitPoly_le_trivial (g b : ℕ) (hb : b < g) (x : ℝ) :
    ‖digitPoly g b x‖ ≤ (g : ℝ) - 1 := by
  unfold digitPoly
  calc ‖∑ d ∈ (range g).erase b, e ((d : ℝ) * x)‖
      ≤ ∑ d ∈ (range g).erase b, ‖e ((d : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ d ∈ (range g).erase b, (1 : ℝ) :=
        Finset.sum_congr rfl (fun d _ => ModelMajor.norm_e _)
    _ = (g : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hb),
          Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]

/-- `f = F - e(b x)`, hence `‖f(x)‖ ≤ ‖F(x)‖ + 1`. -/
theorem norm_digitPoly_le_F (g b : ℕ) (hb : b < g) (x : ℝ) :
    ‖digitPoly g b x‖ ≤ ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ + 1 := by
  have h : digitPoly g b x = ∑ d ∈ range g, e ((d : ℝ) * x) - e ((b : ℝ) * x) := by
    unfold digitPoly
    exact Finset.sum_erase_eq_sub (Finset.mem_range.mpr hb)
  rw [h]
  calc ‖∑ d ∈ range g, e ((d : ℝ) * x) - e ((b : ℝ) * x)‖
      ≤ ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ + ‖e ((b : ℝ) * x)‖ := norm_sub_le _ _
    _ = ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ + 1 := by rw [ModelMajor.norm_e]

/-- `∑_{k=1}^g z^k = z · ∑_{d<g} z^d`. -/
theorem sum_Icc_pow_eq (z : ℂ) (g : ℕ) :
    ∑ k ∈ Icc 1 g, z ^ k = z * ∑ d ∈ range g, z ^ d := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ g + 1), ih, Finset.sum_range_succ, mul_add, pow_succ]
    ring

/-- The Dirichlet-kernel bound `‖F(x)‖ ≤ 1/(2x) + 1/(2(1-x))` on `(0,1)`. -/
theorem norm_F_le (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (g : ℕ) :
    ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
  have h := ModelMajor.norm_geom_e_le x h0 h1 g
  have h2 : ∑ d ∈ range g, e ((d : ℝ) * x) = ∑ d ∈ range g, e x ^ d :=
    Finset.sum_congr rfl (fun d _ => ModelMajor.e_nat_mul d x)
  have h3 : ‖∑ k ∈ Icc 1 g, e x ^ k‖ = ‖∑ d ∈ range g, e x ^ d‖ := by
    rw [sum_Icc_pow_eq, norm_mul, ModelMajor.norm_e, one_mul]
  rw [h2, ← h3]
  exact h

/-- Middle digits `c = i + 1` (`1 ≤ c ≤ g - 2`, `g = i + j + 3`):
`‖f((c+t)/g)‖ ≤ (g/2)/(i+1) + (g/2)/(j+1) + 1`. -/
theorem norm_digitPoly_mid (g b i j : ℕ) (hb : b < g) (hg : g = i + j + 3)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖digitPoly g b ((((i + 1 : ℕ) : ℝ) + t) / g)‖ ≤
      (g : ℝ) / 2 * ((i : ℝ) + 1)⁻¹ + (g : ℝ) / 2 * ((j : ℝ) + 1)⁻¹ + 1 := by
  have hgR : (g : ℝ) = (i : ℝ) + j + 3 := by exact_mod_cast hg
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hgpos : (0 : ℝ) < g := by rw [hgR]; linarith
  have hcast : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
  set x : ℝ := (((i + 1 : ℕ) : ℝ) + t) / g with hx
  have hx0 : 0 < x := by
    rw [hx, hcast]
    exact div_pos (by linarith) hgpos
  have hx1 : x < 1 := by
    rw [hx, hcast, div_lt_one hgpos, hgR]
    linarith
  have h1 := norm_digitPoly_le_F g b hb x
  have h2 := norm_F_le x hx0 hx1 g
  have e1 : 1 / (2 * x) ≤ (g : ℝ) / 2 * ((i : ℝ) + 1)⁻¹ := by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 + t := by linarith
    have hq : 1 / (2 * x) = (g : ℝ) / (2 * ((i : ℝ) + 1 + t)) := by
      rw [hx, hcast]
      field_simp
    rw [hq]
    calc (g : ℝ) / (2 * ((i : ℝ) + 1 + t)) ≤ (g : ℝ) / (2 * ((i : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hgpos.le (by positivity) (by linarith)
      _ = (g : ℝ) / 2 * ((i : ℝ) + 1)⁻¹ := by field_simp
  have e2 : 1 / (2 * (1 - x)) ≤ (g : ℝ) / 2 * ((j : ℝ) + 1)⁻¹ := by
    have hpos : (0 : ℝ) < (j : ℝ) + 2 - t := by linarith
    have h1x : 1 - x = ((j : ℝ) + 2 - t) / g := by
      rw [hx, hcast]
      field_simp
      rw [hgR]
      ring
    have hq : 1 / (2 * (1 - x)) = (g : ℝ) / (2 * ((j : ℝ) + 2 - t)) := by
      rw [h1x]
      field_simp
    rw [hq]
    calc (g : ℝ) / (2 * ((j : ℝ) + 2 - t)) ≤ (g : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hgpos.le (by positivity) (by linarith)
      _ = (g : ℝ) / 2 * ((j : ℝ) + 1)⁻¹ := by field_simp
  linarith

/-- `∑_{i<n} 1/(i+1) ≤ 1 + log n`. -/
theorem sum_harm_range (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  unfold harmonic at h
  push_cast at h
  exact h

/-- The one-digit L¹ average: `localAvg g b 1 t ≤ 4 + log g` for `g ≥ 3`, `b < g`, `t ∈ [0,1)`. -/
theorem localAvg_one_le (g b : ℕ) (hg : 3 ≤ g) (hb : b < g) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) : localAvg g b 1 t ≤ Mbound g := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hG : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hGpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by rw [hG]; linarith
  unfold localAvg Mbound
  simp only [Real.rpow_one]
  rw [div_le_iff₀ hGpos, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast := norm_digitPoly_le_trivial (n + 2) b hb
    ((((n + 1 : ℕ) : ℝ) + t) / ((n + 2 : ℕ) : ℝ))
  have hfirst := norm_digitPoly_le_trivial (n + 2) b hb
    ((((0 : ℕ) : ℝ) + t) / ((n + 2 : ℕ) : ℝ))
  have hmid : ∑ i ∈ range n,
      ‖digitPoly (n + 2) b ((((i + 1 : ℕ) : ℝ) + t) / ((n + 2 : ℕ) : ℝ))‖ ≤
      ∑ i ∈ range n, (((n + 2 : ℕ) : ℝ) / 2 * ((i : ℝ) + 1)⁻¹ +
        ((n + 2 : ℕ) : ℝ) / 2 * (((n - 1 - i : ℕ) : ℝ) + 1)⁻¹ + 1) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    exact norm_digitPoly_mid (n + 2) b i (n - 1 - i) hb (by omega) t ht0 ht1
  have hsum : ∑ i ∈ range n, (((n + 2 : ℕ) : ℝ) / 2 * ((i : ℝ) + 1)⁻¹ +
        ((n + 2 : ℕ) : ℝ) / 2 * (((n - 1 - i : ℕ) : ℝ) + 1)⁻¹ + 1) =
      ((n + 2 : ℕ) : ℝ) / 2 * (∑ i ∈ range n, ((i : ℝ) + 1)⁻¹) +
        ((n + 2 : ℕ) : ℝ) / 2 * (∑ i ∈ range n, (((n - 1 - i : ℕ) : ℝ) + 1)⁻¹) + n := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  have hrefl : ∑ i ∈ range n, (((n - 1 - i : ℕ) : ℝ) + 1)⁻¹ =
      ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ :=
    Finset.sum_range_reflect (fun j : ℕ => ((j : ℝ) + 1)⁻¹) n
  have hH := sum_harm_range n
  have hlog : Real.log (n : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by rw [hG]; linarith)
  rw [hrefl] at hsum
  set H := ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ with hHdef
  set G := ((n + 2 : ℕ) : ℝ) with hGdef
  have hGH : G * H ≤ G * (1 + Real.log G) :=
    mul_le_mul_of_nonneg_left (by linarith) hGpos.le
  linarith

end DigitsMoment

end
end Goldbach
