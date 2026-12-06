import Goldbach.SieveRangePiecesAuxBasic
import Goldbach.PowerSavingBoxes

/-! Fourier modes for the least-prime comparison and for the two product endpoints. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

private theorem cmpMod_eq (X : ℕ) : srCmpMod X = U_N (2 * Y X + 2) := by
  unfold srCmpMod U_N
  omega

private theorem mode_pos (N j : ℕ) (hj : j ≤ U_N N) : 0 < modeWeight N j := by
  unfold modeWeight
  rw [← Nat.cast_sub hj, ← Nat.cast_min]
  positivity

private theorem geom_range (v : ℕ) (y : ℝ) :
    (∑ l ∈ range v, e ((l : ℝ) * y)) = intervalGeom 0 v y := by
  unfold intervalGeom
  rw [zero_add]
  apply sum_nbij' (fun l : ℕ => (l : ℤ)) Int.toNat
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨h0, hv⟩ := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · simp
  · intro i hi
    exact Int.toNat_of_nonneg (mem_Ico.mp hi).1
  · simp

private theorem cmp_norm {X h : ℕ} (hh : h < srCmpMod X) :
    ‖srCmpCoeff X h‖ ≤ modeWeight (2 * Y X + 2) h := by
  let V := srCmpMod X
  let y := -(h : ℝ) / V
  have hV0 : 0 < V := by unfold V srCmpMod; omega
  have hV : 0 < (V : ℝ) := Nat.cast_pos.mpr hV0
  have hgeom := ps_interval_geom_of 0 (Y X + 2) y
  have heq : (∑ l ∈ range (Y X + 2), e (-(h : ℝ) * l / V)) = intervalGeom 0 (Y X + 2) y := by
    rw [← geom_range]
    refine sum_congr rfl fun l _ => ?_
    congr 1
    dsimp only [y]
    ring
  unfold srCmpCoeff
  change ‖(∑ l ∈ range (Y X + 2), e (-(h : ℝ) * l / V)) / (V : ℂ)‖ ≤ _
  rw [norm_div, heq, Complex.norm_natCast, modeWeight, ← cmpMod_eq]
  change _ ≤ 2 / (1 + min (h : ℝ) ((V : ℝ) - h))
  rw [← Nat.cast_sub hh.le, ← Nat.cast_min]
  change _ ≤ 2 / (1 + ((min h (V - h) : ℕ) : ℝ))
  by_cases hh0 : h = 0
  · subst h
    simp only [Nat.zero_min, Nat.cast_zero, add_zero, div_one]
    apply (div_le_iff₀ hV).2
    have hv : ((Y X + 2 : ℕ) : ℝ) ≤ V := by
      apply Nat.cast_le.mpr
      unfold V srCmpMod
      omega
    linarith only [hgeom.1, hv, hV]
  · let d := min h (V - h)
    have hd : 0 < d := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hh)
    have hdist : (d : ℝ) / V ≤ torusDist y := by
      have hleft : (d : ℝ) ≤ h := Nat.cast_le.mpr (min_le_left _ _)
      have hright : (d : ℝ) ≤ (V : ℝ) - h := by
        rw [← Nat.cast_sub hh.le]
        exact Nat.cast_le.mpr (min_le_right _ _)
      unfold torusDist
      rcases le_or_gt 0 (round y) with hz | hz
      · have hz' : 0 ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast hz
        apply le_trans _ (neg_le_abs _)
        calc
          _ ≤ (h : ℝ) / V := div_le_div_of_nonneg_right hleft hV.le
          _ ≤ -(y - (round y : ℤ)) := by
            change (h : ℝ) / V ≤ -(-(h : ℝ) / V - (round y : ℤ))
            rw [neg_div]
            linarith only [hz']
      · have hz' : ((round y : ℤ) : ℝ) ≤ -1 := by
          exact_mod_cast (show round y ≤ -1 by omega)
        apply le_trans _ (le_abs_self _)
        calc
          _ ≤ ((V : ℝ) - h) / V := div_le_div_of_nonneg_right hright hV.le
          _ = 1 + y := by dsimp only [y]; field_simp; ring
          _ ≤ _ := by linarith only [hz']
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    calc
      _ ≤ (1 / (2 * torusDist y)) / V :=
        div_le_div_of_nonneg_right (hgeom.2 ((div_pos hd' hV).trans_le hdist)) hV.le
      _ ≤ (1 / (2 * ((d : ℝ) / V))) / V := by gcongr
      _ = 1 / (2 * (d : ℝ)) := by field_simp
      _ ≤ _ := by
        change 1 / (2 * (d : ℝ)) ≤ 2 / (1 + (d : ℝ))
        have h1 : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

private theorem cmp_invert {X u v : ℕ} (hu : u ≤ Y X + 1) (hv : v ≤ Y X + 1) :
    (∑ h ∈ range (srCmpMod X),
      srCmpCoeff X h * srPhase X h u * (starRingEnd ℂ) (srPhase X h v)) =
      if v ≤ u then (1 : ℂ) else 0 := by
  let V := srCmpMod X
  have hV : 0 < V := by unfold V srCmpMod; omega
  have hVc : (V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  calc
    _ = (∑ j ∈ range (Y X + 2), ∑ h ∈ range V,
        e ((((u : ℤ) - v - j : ℤ) : ℝ) * h / V)) / V := by
      simp only [srCmpCoeff, srPhase, Fourier.conj_e, div_mul_eq_mul_div, ← sum_div]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← Fourier.e_add, ← Fourier.e_add]
      congr 1
      push_cast
      ring
    _ = (∑ j ∈ range (Y X + 2), if j + v = u then (V : ℂ) else 0) / V := by
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Fourier.sum_e_range V hV]
      congr 1
      apply propext
      have hj' := mem_range.mp hj
      constructor
      · intro hd
        have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; unfold V srCmpMod; omega)
        omega
      · intro he
        have hz : (u : ℤ) - v - j = 0 := by omega
        rw [hz]
        exact dvd_zero _
    _ = _ := by
      by_cases h : v ≤ u
      · have hj : u - v ∈ range (Y X + 2) := mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem (u - v) hj, if_pos h]
        · rw [if_pos (by omega : u - v + v = u), div_self hVc]
        · intro j _ hj'
          exact if_neg (by omega)
      · have hz : (∑ j ∈ range (Y X + 2), if j + v = u then (V : ℂ) else 0) = 0 :=
          sum_eq_zero fun j _ => if_neg (by omega)
        rw [hz, zero_div, if_neg h]

end SieveRangePieces

open SieveRangePieces

theorem sr_compare_modes_of : sr_compare_modes := by
  intro X _
  obtain ⟨_, _, _, hweights⟩ := ps_cutoff_modes_of ps_interval_geom_of 0 (2 * Y X + 2) (by omega)
  rw [← cmpMod_eq] at hweights
  exact ⟨(sum_le_sum fun h hh => cmp_norm (mem_range.mp hh)).trans hweights,
    fun _ _ hu hv => (cmp_invert hu hv).symm⟩

theorem sr_product_modes_of : sr_product_modes := by
  intro X N hN
  obtain ⟨hi, hhi, hinv, _⟩ := ps_cutoff_modes_of ps_interval_geom_of (X / 2) N hN
  obtain ⟨lo, hlo, linv, _⟩ := ps_cutoff_modes_of ps_interval_geom_of (X / 4) N hN
  refine ⟨fun k j => hi k j - lo k j, fun k j hk hj => ?_, fun k hk s hs => ?_⟩
  · have ht := (norm_sub_le (hi k j) (lo k j)).trans (add_le_add (hhi k j hk hj) (hlo k j hk hj))
    simpa only [two_mul] using ht
  · simp_rw [sub_mul, sum_sub_distrib]
    rw [← hinv k s hk hs, ← linv k s hk hs]
    have hends : X / 4 ≤ X / 2 := by omega
    by_cases hlo' : k * s ≤ X / 4
    · simp [srI, hlo', hlo'.trans hends, not_lt_of_ge hlo']
    · by_cases hhi' : k * s ≤ X / 2
      · simp [srI, hlo', hhi', lt_of_not_ge hlo']
      · simp [srI, hlo', hhi']

namespace SieveRangePieces

private def longMode (X : ℕ) (p : SRParams) (h k : ℕ) : ℂ :=
  srPhase X h (srLeast X k) - ∑ q ∈ srMarks X p k, srPhase X h (srLeast X (k / q))

private theorem least_le {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
    srLeast X n ≤ Y X + 1 := by
  unfold srLeast
  split_ifs
  · rfl
  · exact (Nat.minFac_le hn).trans (by omega)

private theorem phi_eq_cmp {X n v : ℕ} (hn : 1 ≤ n) (hv : v ≤ Y X + 1) :
    (srPhi v n : ℂ) = if v ≤ srLeast X n then 1 else 0 := by
  by_cases hn1 : n = 1
  · simp [hn1, srPhi, srLeast, hv]
  have hmin : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd _, by omega⟩
  have he : (∀ q ∈ n.primeFactors, v ≤ q) ↔ v ≤ n.minFac := by
    refine ⟨fun h => h _ hmin, fun h q hq => h.trans ?_⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.minFac_le_of_dvd hp.two_le hd
  simp only [srPhi, srLeast, if_neg hn1, show 0 < n from hn, true_and, he]
  split_ifs <;> norm_num

private theorem comparison_expansion {X : ℕ} (hX : 3 ≤ X) (p : SRParams)
    {k s : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y X) (hs : 1 ≤ s) (hsY : s ≤ Y X) :
    ((srPhi (srLeast X s) k - ∑ q ∈ srMarks X p k, srPhi (srLeast X s) (k / q) : ℝ) : ℂ) =
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * longMode X p h k *
        (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
  have hcmp := (sr_compare_modes_of X hX).2
  have hsv := least_le hs hsY
  have expand {n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
      (srPhi (srLeast X s) n : ℂ) = ∑ h ∈ range (srCmpMod X),
        srCmpCoeff X h * srPhase X h (srLeast X n) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
    rw [phi_eq_cmp hn hsv, hcmp _ _ (least_le hn hnY) hsv]
  have hmarked :
      (∑ q ∈ srMarks X p k, (srPhi (srLeast X s) (k / q) : ℂ)) =
        ∑ q ∈ srMarks X p k, ∑ h ∈ range (srCmpMod X),
          srCmpCoeff X h * srPhase X h (srLeast X (k / q)) * (starRingEnd ℂ) (srPhase X h (srLeast X s)) := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hp, hd, _, _⟩ := (mem_marks (by omega)).mp hq
    exact expand (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos) ((Nat.div_le_self k q).trans hkY)
  rw [Complex.ofReal_sub, Complex.ofReal_sum, expand hk hkY, hmarked, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [longMode, mul_sub, sub_mul, mul_sum, sum_mul]

private theorem piece_expansion (X : ℕ) (p : SRParams) (b : ℕ × ℕ) (h : ℕ)
    (cut : ℕ → ℕ → ℂ) (hcut : srCutOK X b.2 cut)
    (hpos : ∀ k ∈ J_N b.1, 1 ≤ k) (α : ℝ) :
    (srPiece X p b h cut).val α = ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2,
      if srStop X p s ∧ k * s ∈ srI X then
        ((Real.log (x X) * srMu s : ℝ) : ℂ) * longMode X p h k *
          (starRingEnd ℂ) (srPhase X h (srLeast X s)) * e ((k : ℝ) * s * α)
      else 0 := by
  change (∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) *
    ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2,
      (srPiece X p b h cut).a j k * (srPiece X p b h cut).b j s * e ((k : ℝ) * s * α)) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases hstop : srStop X p s
  · calc
      _ = ∑ j ∈ range (U_N b.2), (((Real.log (x X) * srMu s : ℝ) : ℂ) *
          longMode X p h k * (starRingEnd ℂ) (srPhase X h (srLeast X s)) *
          e ((k : ℝ) * s * α)) * (cut k j * e ((j : ℝ) * s / U_N b.2)) := by
        refine sum_congr rfl fun j hj => ?_
        have hw : (modeWeight b.2 j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mode_pos _ _ (mem_range.mp hj).le).ne'
        simp only [srPiece, hk, mem_range.mp hj, hs, hstop, and_self, if_true, longMode]
        field_simp [hw]
      _ = _ := by
        rw [← mul_sum, ← hcut.2 k (hpos k hk) s hs]
        simp only [hstop, true_and]
        split_ifs <;> simp
  · simp [srPiece, hstop]

private theorem rect_expansion {X : ℕ} (hX : 3 ≤ X) (p : SRParams) {b : ℕ × ℕ}
    (hb : b ∈ srRects X p) (cut : ℕ → ℕ → ℂ) (hcut : srCutOK X b.2 cut) (α : ℝ) :
    srRect X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (srPiece X p b h cut).val α := by
  obtain ⟨hkBounds, hsBounds⟩ := rect_coordinates hb
  simp_rw [piece_expansion X p b _ cut hcut (fun k hk => (hkBounds k hk).1), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases h : srStop X p s ∧ k * s ∈ srI X
  · obtain ⟨hk1, hkY⟩ := hkBounds k hk
    obtain ⟨hs1, hsY⟩ := hsBounds s hs
    simp only [srRectCoeff, if_pos h]
    rw [Complex.ofReal_mul, comparison_expansion hX p hk1 hkY hs1 hsY, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  · simp [srRectCoeff, h]

private theorem modes_log {X V : ℕ} (hX : 3 ≤ X) (hV : 0 < V) (hle : V ≤ srCmpMod X) :
    6 * (1 + Real.log V) ≤ 12 * L X := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hg : (srCmpMod X : ℝ) ≤ (2 * x X) ^ 2 := by
    unfold srCmpMod Y x at *
    push_cast
    nlinarith only [hx, sq_nonneg ((X : ℝ) - 3)]
  have hl := Real.log_le_log (Nat.cast_pos.mpr hV) ((Nat.cast_le.mpr hle).trans hg)
  rw [Real.log_pow] at hl
  unfold L
  norm_num at hl
  linarith only [hl]

end SieveRangePieces

theorem sr_rect_modes_of (divs : sr_divisor_budget) : sr_rect_modes := by
  intro p
  have heps := eps_pos p
  obtain ⟨Xd, hXd, hd⟩ := divs (srEps p / 2) (half_pos heps)
  obtain ⟨Xl, hXl, hl⟩ := ps_log_budget_of 12 (srEps p / 2) 1 (half_pos heps)
  refine ⟨max Xd Xl, by omega, ?_⟩
  intro X hX b hb cut hcut
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 : 0 < x X := zero_lt_one.trans hx
  let E := x X ^ (srEps p / 2)
  have hE1 : 1 ≤ E := Real.one_le_rpow hx.le (half_pos heps).le
  have hL : 12 * L X ≤ E := by simpa using hl X (by omega)
  have hL1 := one_le_L hX3
  have hE4 : 4 ≤ E := by linarith only [hL, hL1]
  have hpow : E * E = x X ^ srEps p := by
    dsimp [E]
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hE : E ≤ x X ^ srEps p := by
    rw [← hpow]
    simpa using mul_le_mul_of_nonneg_left hE1 (by linarith only [hE1] : 0 ≤ E)
  have hV : 0 < srCmpMod X := by unfold srCmpMod; omega
  obtain ⟨_, hN⟩ := mem_product.mp (mem_filter.mp hb).1
  obtain ⟨hN1, hNY⟩ := mem_sides_bounds hN
  obtain ⟨hkBounds, _⟩ := rect_coordinates hb
  obtain ⟨_, _, _, hweights⟩ := ps_cutoff_modes_of ps_interval_geom_of 0 b.2 hN1
  refine ⟨rect_expansion hX3 p hb cut hcut, ?_,
    (sr_compare_modes_of X hX3).1.trans ((modes_log hX3 hV le_rfl).trans (hL.trans hE)),
    hweights.trans ((modes_log hX3 (by unfold U_N; omega) (by unfold U_N srCmpMod; omega)).trans
      (hL.trans hE))⟩
  intro h _ j k
  constructor
  · change ‖if k ∈ J_N b.1 ∧ j < U_N b.2 then
        longMode X p h k * cut k j / (modeWeight b.2 j : ℂ)
      else 0‖ ≤ _
    split_ifs with hmem
    · obtain ⟨hk, hj⟩ := hmem
      obtain ⟨hk1, hkY⟩ := hkBounds k hk
      have hk4 : k ≤ 4 * X := by unfold Y at hkY; omega
      have hdiv := hd X (by omega) k hk1 hk4
      have hmarks : ‖∑ q ∈ srMarks X p k, srPhase X h (srLeast X (k / q))‖ ≤
          (k.divisors.card : ℝ) := by
        calc
          _ ≤ ∑ q ∈ srMarks X p k, (1 : ℝ) := norm_sum_le_of_le _ fun q _ => by simp [srPhase, Exc.norm_e]
          _ = ((srMarks X p k).card : ℝ) := by simp
          _ ≤ _ := Nat.cast_le.mpr (card_le_card (marks_subset_divisors X p k))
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
    · simpa using (Real.rpow_nonneg hx0.le (srEps p))
  · simp only [srPiece]
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_conj, srPhase, Exc.norm_e, Exc.norm_e,
        mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.log_nonneg hx.le)]
      exact (mul_le_of_le_one_right (Real.log_nonneg hx.le) (abs_mu_le_one _)).trans
        ((log_x_le_L hX3).trans ((show L X ≤ E by linarith only [hL, hL1]).trans hE))
    · simpa using (Real.rpow_nonneg hx0.le (srEps p))

end
end Goldbach
