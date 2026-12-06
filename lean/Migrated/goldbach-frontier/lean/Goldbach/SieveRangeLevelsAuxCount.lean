import Goldbach.SieveRangeLevelsAuxFourier
import Goldbach.SieveRangeLevelsAuxArc
import Goldbach.MajorArcGRHAux

/-! Counting one grid level by rounding the rational centres to the grid. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRangeLevels

private def arcShift (d : ArcData) : ℤ := d.shift + ((d.num / d.q : ℕ) : ℤ)

private def gridCentre (X q c : ℕ) : ℤ := round ((P X : ℝ) * ((c : ℝ) / q))

private def gridOffset (X k : ℕ) (d : ArcData) : ℤ :=
  (k : ℤ) - (P X : ℤ) * arcShift d - gridCentre X d.q (d.num % d.q)

private lemma reduced_arc {order : ℕ} {α : ℝ} {d : ArcData} (hd : Arc order α d) :
    α = ((d.num % d.q : ℕ) : ℝ) / d.q + d.β + (arcShift d : ℝ) := by
  have hsplit : ((d.num % d.q : ℕ) : ℝ) + (d.q : ℝ) * ((d.num / d.q : ℕ) : ℝ) = d.num :=
    by exact_mod_cast Nat.mod_add_div d.num d.q
  have hq : (d.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd.1)
  rw [hd.2.2.2.2, ← hsplit, add_div, mul_div_cancel_left₀ _ hq]
  unfold arcShift
  simp only [Int.cast_add, Int.cast_natCast]
  ring

private lemma grid_offset_bounds {X k : ℕ} {d : ArcData} (hd : Arc (Q X) (α_k X k) d) :
    |(gridOffset X k d : ℝ)| ≤ (P X : ℝ) * |d.β| + 1 / 2 ∧
      |d.β - (gridOffset X k d : ℝ) / P X| ≤ 1 / (2 * (P X : ℝ)) := by
  have hP := P_pos X
  have heq : (gridOffset X k d : ℝ) - (P X : ℝ) * d.β =
      (P X : ℝ) * (((d.num % d.q : ℕ) : ℝ) / d.q) - gridCentre X d.q (d.num % d.q) := by
    have h := congrArg (fun t : ℝ => (P X : ℝ) * t) (reduced_arc hd)
    dsimp only [α_k, gridPoint] at h
    rw [mul_div_cancel₀ _ hP.ne'] at h
    unfold gridOffset
    push_cast
    linear_combination h
  have hround : |(gridOffset X k d : ℝ) - (P X : ℝ) * d.β| ≤ 1 / 2 := by
    rw [heq]
    exact abs_sub_round _
  constructor
  · calc
      _ = |((gridOffset X k d : ℝ) - (P X : ℝ) * d.β) + (P X : ℝ) * d.β| := by
        rw [sub_add_cancel]
      _ ≤ |(gridOffset X k d : ℝ) - (P X : ℝ) * d.β| + |(P X : ℝ) * d.β| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos hP]; linarith only [hround]
  · have h : (P X : ℝ) * |d.β - (gridOffset X k d : ℝ) / P X| ≤ 1 / 2 := calc
      _ = |(P X : ℝ) * (d.β - (gridOffset X k d : ℝ) / P X)| := by
        rw [abs_mul, abs_of_pos hP]
      _ = |(gridOffset X k d : ℝ) - (P X : ℝ) * d.β| := by
        rw [mul_sub, mul_div_cancel₀ _ hP.ne', abs_sub_comm]
      _ ≤ _ := hround
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h]

private lemma ahat_add_int (A : Finset ℕ) (α : ℝ) (i : ℤ) :
    srAhat A (α + i) = srAhat A α := by
  unfold srAhat
  refine sum_congr rfl fun n _ => ?_
  rw [← Exc.e_add_int ((n : ℝ) * α) ((n : ℤ) * i)]
  congr 1
  push_cast
  ring

private lemma ahat_sub_le {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X)) (α β : ℝ) :
    ‖srAhat A α - srAhat A β‖ ≤ 4 * Real.pi * x X * m A * |α - β| := by
  rw [srAhat, srAhat, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ A, ‖e ((n : ℝ) * α) - e ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ A, 4 * Real.pi * x X * |α - β| := by
      refine sum_le_sum fun n hn => (norm_e_sub_e_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hn' : (n : ℝ) ≤ 2 * x X := by
        unfold x
        exact_mod_cast (mem_Icc.mp (hA hn)).2
      calc
        _ = (n : ℝ) * (2 * Real.pi * |α - β|) := by ring
        _ ≤ (2 * x X) * (2 * Real.pi * |α - β|) := mul_le_mul_of_nonneg_right hn' (by positivity)
        _ = _ := by ring
    _ = _ := by rw [sum_const, nsmul_eq_mul, m]; ring

private lemma offset_height {X k : ℕ} {A : Finset ℕ} {d : ArcData}
    (hA : A ⊆ Icc X (Y X)) (hd : Arc (Q X) (α_k X k) d) (hk : k ∈ srSpec X A)
    (hround : 4 * Real.pi * x X * (1 / (2 * (P X : ℝ))) ≤ srEta X / 2) :
    srEta X * m A / 2 ≤
      ‖srAhat A (((d.num % d.q : ℕ) : ℝ) / d.q + (gridOffset X k d : ℝ) / P X)‖ := by
  let α := ((d.num % d.q : ℕ) : ℝ) / d.q + d.β
  let β := ((d.num % d.q : ℕ) : ℝ) / d.q + (gridOffset X k d : ℝ) / P X
  change srEta X * m A / 2 ≤ ‖srAhat A β‖
  have hα : srEta X * m A ≤ ‖srAhat A α‖ := by
    have hs := (mem_filter.mp hk).2
    rwa [gridFourier_eq, reduced_arc hd, ahat_add_int] at hs
  have hβ : |α - β| ≤ 1 / (2 * (P X : ℝ)) := by
    dsimp only [α, β]
    rw [add_sub_add_left_eq_sub]
    exact (grid_offset_bounds hd).2
  have hdiff : ‖srAhat A α - srAhat A β‖ ≤ srEta X * m A / 2 := calc
    _ ≤ 4 * Real.pi * x X * m A * |α - β| := ahat_sub_le hA α β
    _ ≤ 4 * Real.pi * x X * m A * (1 / (2 * (P X : ℝ))) :=
      mul_le_mul_of_nonneg_left hβ (by unfold x m; positivity)
    _ = (4 * Real.pi * x X * (1 / (2 * (P X : ℝ)))) * m A := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hround (by unfold m; positivity)).trans_eq (by ring)
  linarith only [hα, (norm_sub_norm_le (srAhat A α) (srAhat A β)).trans hdiff]

private def offsetFractions (X Q' : ℕ) (A : Finset ℕ) (u : ℤ) : Finset (Σ _ : ℕ, ℕ) :=
  (J_N Q').sigma fun q => (range q).filter fun c =>
    srEta X * m A / 2 ≤ ‖srAhat A ((c : ℝ) / q + (u : ℝ) / P X)‖

private lemma offset_fractions_bound {X Q' : ℕ} {A : Finset ℕ} (hQ : 1 ≤ Q')
    (hA : A ⊆ Icc X (Y X)) (hη : 0 < srEta X) (u : ℤ) :
    ((offsetFractions X Q' A u).card : ℝ) * (srEta X * m A / 2) ^ 2 ≤
      2 * (Q' : ℝ) ^ 2 * m A + 2 * Q' * m A ^ 2 * (srMaxDiv X : ℝ) := by
  let height (q c : ℕ) := ‖srAhat A ((c : ℝ) / q + (u : ℝ) / P X)‖
  let good (q : ℕ) := (range q).filter fun c => srEta X * m A / 2 ≤ height q c
  calc
    _ = ∑ q ∈ J_N Q', ∑ _c ∈ good q, (srEta X * m A / 2) ^ 2 := by
      change (((J_N Q').sigma good).card : ℝ) * _ = _
      simp only [card_sigma, Nat.cast_sum, sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ J_N Q', ∑ c ∈ good q, height q c ^ 2 := by
      refine sum_le_sum fun q _ => sum_le_sum fun c hc => ?_
      exact pow_le_pow_left₀ (by unfold m; positivity) (mem_filter.mp hc).2 2
    _ ≤ ∑ q ∈ J_N Q', ∑ c ∈ range q, height q c ^ 2 := by
      exact sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sq_nonneg _
    _ ≤ _ := sr_offset_l2_of X Q' A ((u : ℝ) / P X) hQ hA

private lemma level_count {X : ℕ} {A : Finset ℕ} (hX : 3 ≤ X) (hA : A.Nonempty)
    (hsub : A ⊆ Icc X (Y X)) (hlog : L X ^ 5 ≤ x X) (i j : ℕ) :
    ((srLevel X A i j).card : ℝ) / P X ≤
      64 / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * ((srMaxDiv X : ℝ) + (2 : ℝ) ^ i / m A) := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hη := eta_pos hx
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hP := P_pos X
  let Q' : ℕ := 2 ^ i
  let B' : ℝ := (2 : ℝ) ^ j
  have hQ : 1 ≤ Q' := show 0 < Q' from pow_pos (by decide) i
  have hQcast : (Q' : ℝ) = (2 : ℝ) ^ i := by simp [Q']
  have hQR : 0 < (Q' : ℝ) := Nat.cast_pos.mpr hQ
  have hB : 0 < B' := by dsimp [B']; positivity
  rw [← hQcast]
  change _ ≤ 64 / srEta X ^ 2 * (B' / x X) * ((srMaxDiv X : ℝ) + (Q' : ℝ) / m A)
  by_cases hne : (srLevel X A i j).Nonempty
  · have hlevel {k : ℕ} (hk : k ∈ srLevel X A i j) :
        (chosenArc X k).val.q ∈ J_N Q' ∧ B_k X k < 2 * B' := by
      have hp := (mem_filter.mp hk).2
      exact ⟨hp.1, by simpa only [B', pow_succ'] using hp.2.2⟩
    have hQB : (Q' : ℝ) ≤ 2 * B' := by
      obtain ⟨k, hk⟩ := hne
      have ⟨hq, hheight⟩ := hlevel hk
      exact ((Nat.cast_le.mpr (mem_Ico.mp hq).1).trans
        (q_le_height hx0.le (chosenArc X k).val)).trans hheight.le
    let T := (P X : ℝ) * B' / (x X * Q')
    let R := ⌈2 * T + 1 / 2⌉₊
    let offsets := Icc (-(R : ℤ)) (R : ℤ)
    have hT : 1 ≤ T := (one_le_div (mul_pos hx0 hQR)).mpr <| calc
      _ ≤ x X * (2 * B') := mul_le_mul_of_nonneg_left hQB hx0.le
      _ = (2 * x X) * B' := by ring
      _ ≤ (P X : ℝ) * B' := by
        have h := PowerSavingShell.twice_Y_lt_P X
        unfold Y at h
        have hxP : 2 * x X ≤ (P X : ℝ) := by unfold x; exact_mod_cast (show 2 * X ≤ P X by omega)
        exact mul_le_mul_of_nonneg_right hxP hB.le
    have hround : 4 * Real.pi * x X * (1 / (2 * (P X : ℝ))) ≤ srEta X / 2 := by
      have hPexp : (P X : ℝ) = 16 * x X ^ 2 + 1 := by simp [P, x]
      have hp : 4 * Real.pi * x X * L X ^ 5 ≤ (P X : ℝ) := calc
        _ ≤ 4 * Real.pi * x X * x X := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ _ := by
          rw [hPexp]
          nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (sq_nonneg (x X))]
      have hL := L_pos hx
      rw [mul_one_div, srEta, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith only [hp]
    have hcardR : (offsets.card : ℝ) ≤ 8 * T := by
      have hc : (offsets.card : ℤ) = (R : ℤ) + 1 - -(R : ℤ) :=
        Int.card_Icc_of_le (-(R : ℤ)) (R : ℤ) (by omega)
      have hcR : (offsets.card : ℝ) = (R : ℝ) + 1 - -(R : ℝ) := by exact_mod_cast hc
      have hR : (R : ℝ) < 2 * T + 1 / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hT])
      linarith only [hcR, hR, hT]
    let target (k : ℕ) : Σ _ : ℤ, Σ _ : ℕ, ℕ :=
      let d := (chosenArc X k).val
      ⟨gridOffset X k d, ⟨d.q, d.num % d.q⟩⟩
    have hcard : (srLevel X A i j).card ≤ (offsets.sigma (offsetFractions X Q' A)).card := by
      apply card_le_card_of_injOn target
      · intro k hk
        have hk' : k ∈ srLevel X A i j := hk
        let d := (chosenArc X k).val
        have hd : Arc (Q X) (α_k X k) d := (chosenArc X k).property hX
        have ⟨hq, hheight⟩ := hlevel hk'
        have hβ : |d.β| ≤ 2 * B' / (x X * Q') := (le_div_iff₀ (mul_pos hx0 hQR)).mpr <| calc
          _ = (Q' : ℝ) * (x X * |d.β|) := by ring
          _ ≤ (d.q : ℝ) * (x X * |d.β|) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hq).1) (by positivity)
          _ ≤ B X d := by rw [B, mul_add, mul_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          _ ≤ _ := hheight.le
        have hu : |(gridOffset X k d : ℝ)| ≤ (R : ℝ) := calc
          _ ≤ (P X : ℝ) * |d.β| + 1 / 2 := (grid_offset_bounds hd).1
          _ ≤ (P X : ℝ) * (2 * B' / (x X * Q')) + 1 / 2 := by gcongr
          _ = 2 * T + 1 / 2 := by dsimp [T]; ring
          _ ≤ _ := Nat.le_ceil _
        have hu' : |gridOffset X k d| ≤ (R : ℤ) := by exact_mod_cast hu
        have hkSpec : k ∈ srSpec X A := (mem_filter.mp hk').1
        change (⟨gridOffset X k d, ⟨d.q, d.num % d.q⟩⟩ : Σ _ : ℤ, Σ _ : ℕ, ℕ) ∈
          offsets.sigma (offsetFractions X Q' A)
        refine mem_sigma.mpr ⟨mem_Icc.mpr (abs_le.mp hu'), mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨?_, ?_⟩⟩⟩
        · exact mem_range.mpr (Nat.mod_lt _ hd.1)
        · exact offset_height hsub hd hkSpec hround
      · intro k hk l hl he
        let d := (chosenArc X k).val
        let d' := (chosenArc X l).val
        have hu : gridOffset X k d = gridOffset X l d' := congrArg Sigma.fst he
        have hq : d.q = d'.q := congrArg (fun z => z.2.1) he
        have hc : d.num % d.q = d'.num % d'.q := congrArg (fun z => z.2.2) he
        have hcentre : gridCentre X d.q (d.num % d.q) = gridCentre X d'.q (d'.num % d'.q) :=
          congrArg₂ (gridCentre X) hq hc
        have hdvd : (P X : ℤ) ∣ (k : ℤ) - l := by
          refine ⟨arcShift d - arcShift d', ?_⟩
          unfold gridOffset at hu
          rw [hcentre] at hu
          linear_combination hu
        have hkP := mem_range.mp (mem_filter.mp (mem_filter.mp (show k ∈ srLevel X A i j from hk)).1).1
        have hlP := mem_range.mp (mem_filter.mp (mem_filter.mp (show l ∈ srLevel X A i j from hl)).1).1
        have hz := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
        omega
    let budget := 2 * (Q' : ℝ) ^ 2 * m A + 2 * Q' * m A ^ 2 * (srMaxDiv X : ℝ)
    let height := srEta X * m A / 2
    have hmass : ((srLevel X A i j).card : ℝ) * height ^ 2 ≤ 8 * T * budget := calc
      _ ≤ (((offsets.sigma (offsetFractions X Q' A)).card : ℕ) : ℝ) * height ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
      _ = ∑ u ∈ offsets, ((offsetFractions X Q' A u).card : ℝ) * height ^ 2 := by
        rw [card_sigma, Nat.cast_sum, sum_mul]
      _ ≤ ∑ _u ∈ offsets, budget := sum_le_sum fun u _ => offset_fractions_bound hQ hsub hη u
      _ = (offsets.card : ℝ) * budget := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (by dsimp [budget]; positivity)
    rw [div_le_iff₀ hP]
    apply (mul_le_mul_iff_left₀ (show 0 < height ^ 2 by dsimp [height]; positivity)).mp
    refine hmass.trans_eq ?_
    dsimp only [T, budget, height]
    field_simp
    ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_div]
    positivity

end SieveRangeLevels

open SieveRangeLevels

theorem sr_level_count_of : sr_level_count := by
  intro δ hδ
  obtain ⟨Xd, hXd, hdiv⟩ := sr_divisor_budget_of (δ / 2) (by positivity)
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 1 5 (by norm_num)
  obtain ⟨Xc, _, hconst⟩ := ps_log_budget_of 64 (δ / 2) 0 (by positivity)
  refine ⟨max Xd (max Xl Xc), hXd.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hsub i j
  have hXdX := (le_max_left Xd (max Xl Xc)).trans hX
  have hXlX := (le_max_left Xl Xc).trans ((le_max_right Xd _).trans hX)
  have hXcX := (le_max_right Xl Xc).trans ((le_max_right Xd _).trans hX)
  have hX3 := hXd.trans hXdX
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hpow : 1 ≤ x X ^ (δ / 2) := Real.one_le_rpow hx (by positivity)
  have hmax : (srMaxDiv X : ℝ) ≤ x X ^ (δ / 2) := by
    apply (Nat.le_floor_iff (by positivity)).mp
    refine Finset.sup_le fun n hn => (Nat.le_floor_iff (by positivity)).mpr ?_
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    exact hdiv X hXdX n hn1 (by omega)
  have hc : (64 : ℝ) * x X ^ (δ / 2) ≤ x X ^ δ := calc
    _ ≤ x X ^ (δ / 2) * x X ^ (δ / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using hconst X hXcX
    _ = _ := by rw [← Real.rpow_add hx0, add_halves]
  have hterm : (srMaxDiv X : ℝ) + (2 : ℝ) ^ i / m A ≤ x X ^ (δ / 2) * (1 + (2 : ℝ) ^ i / m A) := calc
    _ ≤ x X ^ (δ / 2) + x X ^ (δ / 2) * ((2 : ℝ) ^ i / m A) :=
      add_le_add hmax (le_mul_of_one_le_left (by positivity) hpow)
    _ = _ := by ring
  calc
    _ ≤ 64 / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * ((srMaxDiv X : ℝ) + (2 : ℝ) ^ i / m A) :=
      level_count hX3 hA hsub (by simpa using hlog X hXlX) i j
    _ ≤ 64 / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * (x X ^ (δ / 2) * (1 + (2 : ℝ) ^ i / m A)) :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (64 * x X ^ (δ / 2)) / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * (1 + (2 : ℝ) ^ i / m A) := by ring
    _ ≤ _ := by gcongr

end
end Goldbach
