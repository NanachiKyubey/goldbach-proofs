import Goldbach.SieveRange2PiecesAuxBasic
import Batteries.Tactic.OpenPrivate

/-! Separate the least-prime comparison from the two product cutoffs. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L log_x_le_L abs_mu_le_one mem_sides_bounds)

namespace SieveRange2Pieces

open private mode_pos least_le phi_eq_cmp from Goldbach.SieveRangePiecesAuxModes

private def longMode (X : ℕ) (p : SRParams2) (h k : ℕ) : ℂ :=
  srPhase X h (srLeast X k) - ∑ q ∈ sr2Marks X p.t k, srPhase X h (srLeast X (k / q))

private def rectPiece (X : ℕ) (p : SRParams2) (b : ℕ × ℕ) (h : ℕ) (cut : ℕ → ℕ → ℂ) : Piece where
  M := b.1
  N := b.2
  a j k := if k ∈ J_N b.1 ∧ j < U_N b.2 then
    longMode X p h k *
      cut k j / (modeWeight b.2 j : ℂ) else 0
  b j s := if s ∈ J_N b.2 ∧ j < U_N b.2 ∧ sr2Stop X p s then
    ((Real.log (x X) * srMu s : ℝ) : ℂ) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) *
      e ((j : ℝ) * s / U_N b.2) else 0

private theorem comparison_expansion {X : ℕ} (hX : 3 ≤ X) (p : SRParams2)
    {k s : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y X) (hs : 1 ≤ s) (hsY : s ≤ Y X) :
    ((srPhi (srLeast X s) k - ∑ q ∈ sr2Marks X p.t k, srPhi (srLeast X s) (k / q) : ℝ) : ℂ) =
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * longMode X p h k *
        (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
  have hcmp := (sr_compare_modes_of X hX).2
  have hsv := least_le hs hsY
  have expand {n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
      (srPhi (srLeast X s) n : ℂ) = ∑ h ∈ range (srCmpMod X),
        srCmpCoeff X h * srPhase X h (srLeast X n) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
    rw [phi_eq_cmp hn hsv, hcmp _ _ (least_le hn hnY) hsv]
  have hmarked :
      (∑ q ∈ sr2Marks X p.t k, (srPhi (srLeast X s) (k / q) : ℂ)) =
        ∑ q ∈ sr2Marks X p.t k, ∑ h ∈ range (srCmpMod X),
          srCmpCoeff X h * srPhase X h (srLeast X (k / q)) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hp, hd, _, _⟩ := (mem_marks (by omega)).mp hq
    exact expand (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos) ((Nat.div_le_self k q).trans hkY)
  rw [Complex.ofReal_sub, Complex.ofReal_sum, expand hk hkY, hmarked, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [longMode, mul_sub, sub_mul, mul_sum, sum_mul]

private theorem piece_expansion (X : ℕ) (p : SRParams2) (b : ℕ × ℕ) (h : ℕ)
    (cut : ℕ → ℕ → ℂ) (hcut : srCutOK X b.2 cut)
    (hpos : ∀ k ∈ J_N b.1, 1 ≤ k) (α : ℝ) :
    (rectPiece X p b h cut).val α = ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2,
      if sr2Stop X p s ∧ k * s ∈ srI X then
        ((Real.log (x X) * srMu s : ℝ) : ℂ) * longMode X p h k *
          (starRingEnd ℂ) (srPhase X h (srLeast X s)) * e ((k : ℝ) * s * α)
      else 0 := by
  change (∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) *
    ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2,
      (rectPiece X p b h cut).a j k * (rectPiece X p b h cut).b j s * e ((k : ℝ) * s * α)) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases hstop : sr2Stop X p s
  · calc
      _ = ∑ j ∈ range (U_N b.2), (((Real.log (x X) * srMu s : ℝ) : ℂ) *
          longMode X p h k * (starRingEnd ℂ) (srPhase X h (srLeast X s)) *
          e ((k : ℝ) * s * α)) * (cut k j * e ((j : ℝ) * s / U_N b.2)) := by
        refine sum_congr rfl fun j hj => ?_
        have hw : (modeWeight b.2 j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mode_pos _ _ (mem_range.mp hj).le).ne'
        simp only [rectPiece, hk, mem_range.mp hj, hs, hstop, and_self, if_true, longMode]
        field_simp [hw]
      _ = _ := by
        rw [← mul_sum, ← hcut.2 k (hpos k hk) s hs]
        simp only [hstop, true_and]
        split_ifs <;> simp
  · simp [rectPiece, hstop]

private theorem rect_expansion {X : ℕ} (hX : 3 ≤ X) (p : SRParams2) {b : ℕ × ℕ}
    (hb : b ∈ sr2Rects X p) (cut : ℕ → ℕ → ℂ) (hcut : srCutOK X b.2 cut) (α : ℝ) :
    sr2Rect X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (rectPiece X p b h cut).val α := by
  obtain ⟨hkBounds, hsBounds⟩ := rect_coordinates hb
  simp_rw [piece_expansion X p b _ cut hcut (fun k hk => (hkBounds k hk).1), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases h : sr2Stop X p s ∧ k * s ∈ srI X
  · obtain ⟨hk1, hkY⟩ := hkBounds k hk
    obtain ⟨hs1, hsY⟩ := hsBounds s hs
    simp only [if_pos h]
    rw [Complex.ofReal_mul, comparison_expansion hX p hk1 hkY hs1 hsY, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  · simp [h]

end SieveRange2Pieces

open SieveRange2Pieces
open private modes_log mode_pos from Goldbach.SieveRangePiecesAuxModes

theorem sr2_rect_modes_of : sr2_rect_modes := by
  intro p
  let ε := srEps p.primeSide
  have heps : 0 < ε := eps_pos p.primeSide
  obtain ⟨Xd, hXd, hd⟩ := sr_divisor_budget_of (ε / 2) (half_pos heps)
  obtain ⟨Xl, hXl, hl⟩ := ps_log_budget_of 12 (ε / 2) 1 (half_pos heps)
  refine ⟨max Xd Xl, by omega, ?_⟩
  intro X hX b hb
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 : 0 < x X := zero_lt_one.trans hx
  let E := x X ^ (ε / 2)
  have hE1 : 1 ≤ E := Real.one_le_rpow hx.le (half_pos heps).le
  have hL : 12 * L X ≤ E := by simpa using hl X (by omega)
  have hL1 := one_le_L hX3
  have hE4 : 4 ≤ E := by linarith only [hL, hL1]
  have hpow : E * E = x X ^ ε := by
    dsimp [E]
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hE : E ≤ x X ^ ε := by
    rw [← hpow]
    simpa using mul_le_mul_of_nonneg_left hE1 (by linarith only [hE1] : 0 ≤ E)
  have hV : 0 < srCmpMod X := by unfold srCmpMod; omega
  obtain ⟨_, hN⟩ := mem_product.mp (mem_filter.mp hb).1
  obtain ⟨hN1, hNY⟩ := mem_sides_bounds hN
  obtain ⟨hkBounds, _⟩ := rect_coordinates hb
  obtain ⟨cut, hcut⟩ := sr_product_modes_of X b.2 hN1
  obtain ⟨_, _, _, hweights⟩ := ps_cutoff_modes_of ps_interval_geom_of 0 b.2 hN1
  refine ⟨fun h => rectPiece X p b h cut, rect_expansion hX3 p hb cut hcut, ?_,
    (sr_compare_modes_of X hX3).1.trans ((modes_log hX3 hV le_rfl).trans (hL.trans hE)),
    hweights.trans ((modes_log hX3 (by unfold U_N; omega) (by unfold U_N srCmpMod; omega)).trans
      (hL.trans hE))⟩
  intro h _
  refine ⟨rfl, rfl, ?_⟩
  intro j k
  constructor
  · change ‖if k ∈ J_N b.1 ∧ j < U_N b.2 then
        longMode X p h k * cut k j / (modeWeight b.2 j : ℂ)
      else 0‖ ≤ _
    split_ifs with hmem
    · obtain ⟨hk, hj⟩ := hmem
      obtain ⟨hk1, hkY⟩ := hkBounds k hk
      have hk4 : k ≤ 4 * X := by unfold Y at hkY; omega
      have hdiv := hd X (by omega) k hk1 hk4
      have hmarks : ‖∑ q ∈ sr2Marks X p.t k, srPhase X h (srLeast X (k / q))‖ ≤
          (k.divisors.card : ℝ) := by
        calc
          _ ≤ ∑ q ∈ sr2Marks X p.t k, (1 : ℝ) := norm_sum_le_of_le _ fun q _ => by simp [srPhase, Exc.norm_e]
          _ = ((sr2Marks X p.t k).card : ℝ) := by simp
          _ ≤ _ := Nat.cast_le.mpr (card_le_card (marks_subset_divisors X p.t k))
      have hlong : ‖longMode X p h k‖ ≤ 1 + E := by
        unfold longMode
        exact (norm_sub_le _ _).trans (by
          rw [srPhase, Exc.norm_e]
          exact add_le_add le_rfl (hmarks.trans hdiv))
      have hw := mode_pos b.2 j hj.le
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
      calc
        _ ≤ (1 + E) * (2 * modeWeight b.2 j) / modeWeight b.2 j :=
          div_le_div_of_nonneg_right
            (mul_le_mul hlong (hcut.1 k j hk1 hj) (norm_nonneg _) (by linarith only [hE1])) hw.le
        _ = 2 * (1 + E) := by field_simp
        _ ≤ 4 * E := by linarith only [hE1]
        _ ≤ _ := by rw [← hpow]; gcongr
    · simpa using (Real.rpow_nonneg hx0.le ε)
  · simp only [rectPiece]
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_conj, srPhase, Exc.norm_e, Exc.norm_e,
        mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.log_nonneg hx.le)]
      exact (mul_le_of_le_one_right (Real.log_nonneg hx.le) (abs_mu_le_one _)).trans
        ((log_x_le_L hX3).trans ((show L X ≤ E by linarith only [hL, hL1]).trans hE))
    · simpa using (Real.rpow_nonneg hx0.le ε)

end
end Goldbach
