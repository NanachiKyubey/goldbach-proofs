import Goldbach.DoubleSieve2PiecesAuxGeometry
import Goldbach.DoubleSieve2PiecesAuxIntervals
import Batteries.Tactic.OpenPrivate

/-! Separate the short-side interval cuts and the least-prime comparison, for rectangles of
either weight. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L log_x_le_L abs_mu_le_one mem_sides_bounds)
open private mode_pos least_le phi_eq_cmp modes_log from Goldbach.SieveRangePiecesAuxModes

namespace DoubleSieve2Pieces

private def intervalMode (cut : ℕ → ℕ → ℂ) (j : ℕ) (v : IntervalPart) : ℂ :=
  (v.2 : ℂ) * (cut (max v.1.1 v.1.2) j - cut v.1.1 j)

private def listMode (cut : ℕ → ℕ → ℂ) (parts : List IntervalPart) (j : ℕ) : ℂ :=
  (parts.map (intervalMode cut j)).sum

private theorem interval_mode_bound {N j : ℕ} {cut : ℕ → ℕ → ℂ}
    (hcut : ∀ t, ‖cut t j‖ ≤ modeWeight N j) (v : IntervalPart) :
    ‖intervalMode cut j v‖ ≤ |v.2| * (2 * modeWeight N j) := by
  rw [intervalMode, norm_mul, Complex.norm_real, Real.norm_eq_abs, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hcut _) (hcut _)))
    (abs_nonneg _)

private theorem list_mode_bound {N j : ℕ} {cut : ℕ → ℕ → ℂ}
    (hcut : ∀ t, ‖cut t j‖ ≤ modeWeight N j) (parts : List IntervalPart) :
    ‖listMode cut parts j‖ ≤ partMass parts * (2 * modeWeight N j) := by
  induction parts with
  | nil => simp [listMode, partMass]
  | cons v vs ih =>
    change ‖intervalMode cut j v + listMode cut vs j‖ ≤ (|v.2| + partMass vs) * _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (interval_mode_bound hcut v) ih)

private theorem interval_mode_invert {N s : ℕ} {cut : ℕ → ℕ → ℂ}
    (hinv : ∀ t, (if s ≤ t then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), cut t j * e ((j : ℝ) * s / U_N N)) (v : IntervalPart) :
    (∑ j ∈ range (U_N N), intervalMode cut j v * e ((j : ℝ) * s / U_N N)) =
      (partValue s v : ℂ) := by
  simp only [intervalMode, mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib, ← hinv]
  by_cases hlo : s ≤ v.1.1
  · simp [partValue, hlo, hlo.trans (le_max_left _ _), not_lt_of_ge hlo]
  · have hlt := lt_of_not_ge hlo
    by_cases hhi : s ≤ v.1.2
    · simp [partValue, hlo, hlt, hhi, hhi.trans (le_max_right _ _)]
    · have hmax : ¬ s ≤ max v.1.1 v.1.2 := by omega
      simp [partValue, hlo, hhi, hmax]

private theorem list_mode_invert {N s : ℕ} {cut : ℕ → ℕ → ℂ}
    (hinv : ∀ t, (if s ≤ t then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), cut t j * e ((j : ℝ) * s / U_N N)) (parts : List IntervalPart) :
    (∑ j ∈ range (U_N N), listMode cut parts j * e ((j : ℝ) * s / U_N N)) =
      (partSum parts s : ℂ) := by
  induction parts with
  | nil => simp [listMode, partSum]
  | cons v vs ih =>
    change (∑ j ∈ range (U_N N), (intervalMode cut j v + listMode cut vs j) *
      e ((j : ℝ) * s / U_N N)) = ((partValue s v + partSum vs s : ℝ) : ℂ)
    simp only [add_mul, sum_add_distrib, Complex.ofReal_add, interval_mode_invert hinv, ih]

private def longMode (X : ℕ) (cut : ℕ → ℕ → ℂ)
    (parts : ℕ → ℕ → List IntervalPart) (h j v : ℕ) : ℂ :=
  ∑ d ∈ v.divisors, listMode cut (parts v d) j * srPhase X h (srLeast X (v / d))

private def rectPiece (X : ℕ) (p : DS2Params) (b : ℕ × ℕ) (h : ℕ)
    (cut : ℕ → ℕ → ℂ) (parts : ℕ → ℕ → List IntervalPart) : Piece where
  M := b.1
  N := b.2
  a j v := if v ∈ J_N b.1 ∧ j < U_N b.2 then
    longMode X cut parts h j v / (modeWeight b.2 j : ℂ) else 0
  b j s := if s ∈ J_N b.2 ∧ j < U_N b.2 ∧ ds2Stop X p s then
    ((Real.log (x X) * srMu s : ℝ) : ℂ) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) *
      e ((j : ℝ) * s / U_N b.2) else 0

private theorem long_mode_invert {τ : DSTable} {plus : Bool} {X N v s h : ℕ}
    {cut : ℕ → ℕ → ℂ} {parts : ℕ → ℕ → List IntervalPart}
    (hinv : ∀ t, (if s ≤ t then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), cut t j * e ((j : ℝ) * s / U_N N))
    (hparts : ∀ d ∈ v.divisors, partSum (parts v d) s =
      if v * s ∈ dsIv plus X then ds2Coeff τ plus X (v * s) d else 0) :
    (∑ j ∈ range (U_N N), longMode X cut parts h j v * e ((j : ℝ) * s / U_N N)) =
      ∑ d ∈ v.divisors, ((if v * s ∈ dsIv plus X then ds2Coeff τ plus X (v * s) d else 0 : ℝ) : ℂ) *
        srPhase X h (srLeast X (v / d)) := by
  simp only [longMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  calc
    _ = (∑ j ∈ range (U_N N), listMode cut (parts v d) j * e ((j : ℝ) * s / U_N N)) *
        srPhase X h (srLeast X (v / d)) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => mul_right_comm _ _ _
    _ = _ := by rw [list_mode_invert hinv, hparts d hd]

private theorem piece_expansion (τ : DSTable) (plus : Bool) (X : ℕ) (p : DS2Params)
    (b : ℕ × ℕ) (h : ℕ)
    (cut : ℕ → ℕ → ℂ) (parts : ℕ → ℕ → List IntervalPart)
    (hinv : ∀ s ∈ J_N b.2, ∀ t, (if s ≤ t then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N b.2), cut t j * e ((j : ℝ) * s / U_N b.2))
    (hparts : ∀ v ∈ J_N b.1, ∀ d ∈ v.divisors, ∀ s, partSum (parts v d) s =
      if v * s ∈ dsIv plus X then ds2Coeff τ plus X (v * s) d else 0) (α : ℝ) :
    (rectPiece X p b h cut parts).val α = ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2,
      if ds2Stop X p s ∧ v * s ∈ dsIv plus X then
        ((Real.log (x X) * srMu s : ℝ) : ℂ) *
          (∑ d ∈ v.divisors, (ds2Coeff τ plus X (s * v) d : ℂ) *
            srPhase X h (srLeast X (v / d))) *
          (starRingEnd ℂ) (srPhase X h (srLeast X s)) * e ((v : ℝ) * s * α)
      else 0 := by
  change (∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) *
    ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2,
      (rectPiece X p b h cut parts).a j v * (rectPiece X p b h cut parts).b j s *
        e ((v : ℝ) * s * α)) = _
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases hstop : ds2Stop X p s
  · let F := ((Real.log (x X) * srMu s : ℝ) : ℂ) *
      (starRingEnd ℂ) (srPhase X h (srLeast X s)) * e ((v : ℝ) * s * α)
    calc
      _ = ∑ j ∈ range (U_N b.2), F *
          (longMode X cut parts h j v * e ((j : ℝ) * s / U_N b.2)) := by
        refine sum_congr rfl fun j hj => ?_
        have hw : (modeWeight b.2 j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mode_pos _ _ (mem_range.mp hj).le).ne'
        simp only [rectPiece, hv, mem_range.mp hj, hs, hstop, and_self, if_true, F]
        field_simp [hw]
      _ = _ := by
        rw [← mul_sum, long_mode_invert (τ := τ) (plus := plus) (hinv s hs)
          (fun d hd => hparts v hv d hd s)]
        by_cases hi : v * s ∈ dsIv plus X
        · simp only [hstop, hi, and_self, if_true, F, Nat.mul_comm s v]
          ring
        · simp [hi, F]
  · simp [rectPiece, hstop]

private theorem rect_expansion (τ : DSTable) (plus : Bool) {X : ℕ} (hX : 3 ≤ X) (p : DS2Params)
    {b : ℕ × ℕ}
    (hb : b ∈ ds2Rects plus X p) (cut : ℕ → ℕ → ℂ) (parts : ℕ → ℕ → List IntervalPart)
    (hinv : ∀ s ∈ J_N b.2, ∀ t, (if s ≤ t then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N b.2), cut t j * e ((j : ℝ) * s / U_N b.2))
    (hparts : ∀ v ∈ J_N b.1, ∀ d ∈ v.divisors, ∀ s, partSum (parts v d) s =
      if v * s ∈ dsIv plus X then ds2Coeff τ plus X (v * s) d else 0) (α : ℝ) :
    ds2Rect τ plus X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h *
      (rectPiece X p b h cut parts).val α := by
  obtain ⟨hvBounds, hsBounds⟩ := rect_coordinates hb
  conv_rhs =>
    simp only [piece_expansion τ plus X p b _ cut parts hinv hparts, mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases h : ds2Stop X p s ∧ v * s ∈ dsIv plus X
  · obtain ⟨hv1, hvY⟩ := hvBounds v hv
    obtain ⟨hs1, hsY⟩ := hsBounds s hs
    have hcompare (d : ℕ) (hd : d ∈ v.divisors) : (srPhi (srLeast X s) (v / d) : ℂ) =
        ∑ j ∈ range (srCmpMod X), srCmpCoeff X j * srPhase X j (srLeast X (v / d)) *
          (starRingEnd ℂ) (srPhase X j (srLeast X s)) := by
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hq1 := Nat.div_pos (Nat.le_of_dvd hv1 hdvd) (Nat.pos_of_dvd_of_pos hdvd hv1)
      have hqY := (Nat.div_le_self v d).trans hvY
      have hleast := least_le hs1 hsY
      rw [phi_eq_cmp hq1 hleast, (sr_compare_modes_of X hX).2 _ _ (least_le hq1 hqY) hleast]
    simp only [if_pos h, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [hcompare d hd]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp [h]

end DoubleSieve2Pieces

open DoubleSieve2Pieces

theorem ds2_rect_modes_of : ds2_rect_modes := by
  intro τ hτ plus p
  let ε := srEps p.primeSide
  have heps : 0 < ε := eps_pos p.primeSide
  have hC := coeffBudget_pos
  obtain ⟨Xd, _, hd⟩ := sr_divisor_budget_of (ε / 2) (half_pos heps)
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (12 + 2 * coeffBudget) (ε / 2) 1 (half_pos heps)
  refine ⟨max 4 (max Xd Xl), by omega, ?_⟩
  intro X hX b hb
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let E := x X ^ (ε / 2)
  have hE1 : 1 ≤ E := Real.one_le_rpow hx.le (half_pos heps).le
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hL : (12 + 2 * coeffBudget) * L X ≤ E := by
    simpa [abs_of_pos (show 0 < 12 + 2 * coeffBudget by linarith)] using hl X (by omega)
  have hL1 := one_le_L hX3
  have hL12 : 12 * L X ≤ E := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hL
  have hC2 : 2 * coeffBudget ≤ E := by
    have hh := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 12 + 2 * coeffBudget by linarith)
    linarith only [hh, hL]
  have hpow : E * E = x X ^ ε := by
    dsimp [E]
    rw [← Real.rpow_add hx0, add_halves]
  have hE : E ≤ x X ^ ε := by
    rw [← hpow]
    simpa using mul_le_mul_of_nonneg_left hE1 hE0
  obtain ⟨_, hN⟩ := mem_product.mp (mem_filter.mp hb).1
  obtain ⟨hN1, hNY⟩ := mem_sides_bounds hN
  obtain ⟨hvBounds, _⟩ := rect_coordinates hb
  have pickCut (t : ℕ) : ∃ c : ℕ → ℂ,
      (∀ j < U_N b.2, ‖c j‖ ≤ modeWeight b.2 j) ∧
      ∀ s ∈ J_N b.2, (if s ≤ t then (1 : ℂ) else 0) =
        ∑ j ∈ range (U_N b.2), c j * e ((j : ℝ) * s / U_N b.2) := by
    obtain ⟨c, hc, hinv, _⟩ := ps_cutoff_modes_of ps_interval_geom_of t b.2 hN1
    exact ⟨c 1, fun j hj => hc _ _ le_rfl hj, fun s hs => by simpa using hinv 1 s le_rfl hs⟩
  choose cut hcut hinv using pickCut
  have pickParts (v d : ℕ) : ∃ parts : List IntervalPart, partMass parts ≤ coeffBudget ∧
      (v ∈ J_N b.1 → d ∈ v.divisors → ∀ s, partSum parts s =
        if v * s ∈ dsIv plus X then ds2Coeff τ plus X (v * s) d else 0) := by
    by_cases h : v ∈ J_N b.1 ∧ d ∈ v.divisors
    · obtain ⟨parts, hp, he⟩ := coeff_intervals hτ plus (show 4 ≤ X by omega)
        (hvBounds v h.1).1 (Nat.dvd_of_mem_divisors h.2)
      exact ⟨parts, hp, fun _ _ => he⟩
    · exact ⟨[], by simpa [partMass] using hC.le, fun hv hd => (h ⟨hv, hd⟩).elim⟩
  choose parts hparts heval using pickParts
  obtain ⟨_, _, _, hweights⟩ := ps_cutoff_modes_of ps_interval_geom_of 0 b.2 hN1
  refine ⟨fun h => rectPiece X p b h cut parts,
    rect_expansion τ plus hX3 p hb cut parts (fun s hs t => hinv t s hs)
      (fun v hv d hd => heval v d hv hd), ?_,
    (sr_compare_modes_of X hX3).1.trans
      ((modes_log hX3 (by unfold srCmpMod; omega) le_rfl).trans (hL12.trans hE)),
    hweights.trans ((modes_log hX3 (by unfold U_N; omega) (by unfold U_N srCmpMod; omega)).trans
      (hL12.trans hE))⟩
  intro h _
  refine ⟨rfl, rfl, fun j v => ⟨?_, ?_⟩⟩
  · change ‖if v ∈ J_N b.1 ∧ j < U_N b.2 then
        longMode X cut parts h j v / (modeWeight b.2 j : ℂ) else 0‖ ≤ _
    split_ifs with hmem
    · obtain ⟨hv, hj⟩ := hmem
      obtain ⟨hv1, hvY⟩ := hvBounds v hv
      have hv4 : v ≤ 4 * X := by unfold Y at hvY; omega
      have hdiv := hd X (by omega) v hv1 hv4
      have hw := mode_pos _ _ hj.le
      have hlong : ‖longMode X cut parts h j v‖ ≤
          (v.divisors.card : ℝ) * (coeffBudget * (2 * modeWeight b.2 j)) := by
        calc
          _ ≤ ∑ _d ∈ v.divisors, coeffBudget * (2 * modeWeight b.2 j) := by
            apply norm_sum_le_of_le
            intro d _
            rw [norm_mul, srPhase, Exc.norm_e, mul_one]
            exact (list_mode_bound (fun t => hcut t j hj) _).trans
              (mul_le_mul_of_nonneg_right (hparts v d) (by positivity))
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le]
      calc
        _ ≤ (v.divisors.card : ℝ) * (coeffBudget * (2 * modeWeight b.2 j)) / modeWeight b.2 j :=
          div_le_div_of_nonneg_right hlong hw.le
        _ = (v.divisors.card : ℝ) * (2 * coeffBudget) := by field_simp
        _ ≤ E * E := mul_le_mul hdiv hC2 (by positivity) hE0
        _ = _ := hpow
    · simpa using (Real.rpow_nonneg hx0.le ε)
  · simp only [rectPiece]
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_conj, srPhase, Exc.norm_e, Exc.norm_e,
        mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.log_nonneg hx.le)]
      have hLE : L X ≤ E := by linarith only [hL1, hL12]
      exact (mul_le_of_le_one_right (Real.log_nonneg hx.le) (abs_mu_le_one _)).trans
        ((log_x_le_L hX3).trans (hLE.trans hE))
    · simpa using (Real.rpow_nonneg hx0.le ε)

end
end Goldbach
