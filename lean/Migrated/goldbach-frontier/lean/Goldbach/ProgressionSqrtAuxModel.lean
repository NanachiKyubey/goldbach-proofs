import Goldbach.ProgressionSqrtAuxApprox
import Goldbach.ProgressionAuxModelCount
import Goldbach.ProgressionAuxUnits

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

/-- A second-moment estimate valid for any cutoff with `R ^ 4 ≤ H`. -/
lemma model_row_second_moment {X d H R : ℕ} (c : ℕ) (hX : 3 ≤ X) (hd : 0 < d)
    (hH : 0 < H) (hshort : d * (4 * H) ≤ X) (hR : 1 ≤ R) (hR4 : R ^ 4 ≤ H) :
    ∑ t ∈ range (4 * H), (rowModel R d (c + d * t)) ^ 2 ≤
      6048 * (H : ℝ) * Real.log (2 * (X : ℝ)) ^ 3 := by
  let L := Real.log (2 * (X : ℝ))
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hHX : H ≤ X := (show H ≤ 4 * H by omega).trans
    ((Nat.le_mul_of_pos_left _ hd).trans hshort)
  have hdX := (Nat.le_mul_of_pos_right d (show 0 < 4 * H by omega)).trans hshort
  have hRX : R ≤ X := (Nat.le_self_pow (by decide : 4 ≠ 0) R).trans (hR4.trans hHX)
  have hscale : rowScale d ≤ 6 * L := row_scale_le_log hX hd hdX
  have hS : progressionSingular R d 0 ≤ 6 * L :=
    (singular_zero_le R d).trans ((ModelCount.selbergG_le R hR).trans (by linarith [row_log_le hR hRX]))
  have hm : weightMass R d ^ 2 ≤ 144 * (H : ℝ) := by
    have hp : (R : ℝ) ^ 4 ≤ (H : ℝ) := by exact_mod_cast hR4
    have hw := pow_le_pow_left₀ (weightMass_nonneg R d) (weight_mass_coarse R d hR) 2
    nlinarith only [hw, hp]
  by_cases hc : c.Coprime d
  · have happrox := model_row_pair_approx .difference R d c 0 (4 * H) (by
      intro t ht h
      cases h)
    simp only [secondAt, Nat.add_zero, ← pow_two] at happrox
    have hp := (abs_le.mp happrox).2
    have he : ∑ t ∈ range (4 * H), progressionModel R d (c + d * t) ^ 2 ≤ 168 * (H : ℝ) * L := by
      have hs := mul_le_mul_of_nonneg_left hS (show 0 ≤ ((4 * H : ℕ) : ℝ) by positivity)
      have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 144 * (H : ℝ) by positivity)
      push_cast at hp hs
      linarith only [hp, hs, hh, hm]
    simp only [rowModel, Nat.coprime_add_mul_left_left, if_pos hc, mul_pow, ← mul_sum]
    have hf := mul_le_mul (pow_le_pow_left₀ (rowScale_nonneg d) hscale 2) he
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine hf.trans_eq ?_
    ring
  · simp only [rowModel, Nat.coprime_add_mul_left_left, if_neg hc, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
    have := log_scale_ge_one hX
    positivity


/-- The logarithmic weight-mass bound gives a lower-order endpoint error at the
fourth-root cutoff. -/
private lemma model_mass_sq_le (d : ℕ) {R : ℕ} (hR : 22500 ≤ R) :
    weightMass R d ^ 2 ≤ (R : ℝ) ^ 4 / 4 := by
  let y := (R : ℝ) ^ (1 / 4 : ℝ)
  have hRr : (22500 : ℝ) ≤ R := by exact_mod_cast hR
  have hy : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hy2 : y ^ 2 = Real.sqrt R := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R), Real.sqrt_eq_rpow]
    norm_num
  have hlog : 1 + Real.log (R : ℝ) ≤ 5 * y := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg R) (by norm_num : (0 : ℝ) < 1 / 4)
    change Real.log (R : ℝ) ≤ y / (1 / 4) at h
    linarith
  have hsq := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg R]) hlog 2
  have hw : weightMass R d ≤ 75 * (R : ℝ) * Real.sqrt R := by
    refine (weight_mass_le R d).trans ?_
    calc
      _ ≤ (3 * (R : ℝ)) * (5 * y) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by rw [mul_pow, hy2]; ring
  calc
    _ ≤ (75 * (R : ℝ) * Real.sqrt R) ^ 2 := pow_le_pow_left₀ (weightMass_nonneg R d) hw 2
    _ = 5625 * (R : ℝ) ^ 3 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]; ring
    _ ≤ ((R : ℝ) / 4) * (R : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hRr]) (by positivity)
    _ = _ := by ring

private def residueAt (kind : PairKind) (d s : ℕ) : ZMod d ≃ ZMod d :=
  let e := Equiv.addLeft ((s : ZMod d) + 1)
  match kind with
  | .sum => e.trans (Equiv.neg _)
  | .difference => e

private lemma row_units_iff (kind : PairKind) (d n s b t : ℕ)
    (hpos : kind = .sum → point s d b t ≤ n) :
    (point s d b t).Coprime d ∧ (secondAt kind n (point s d b t)).Coprime d ↔
      goodResidue d n (residueAt kind d s (b : ZMod d)) := by
  have hcast : (point s d b t : ZMod d) = (s : ZMod d) + 1 + (b : ZMod d) := by
    simp [point, Nat.cast_add, Nat.cast_mul]
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, goodResidue]
  cases kind
  · have he : (secondAt .sum n (point s d b t) : ZMod d) =
        (n : ZMod d) - (point s d b t : ZMod d) :=
      Nat.cast_sub (hpos rfl)
    rw [he, hcast]
    change _ ↔ IsUnit (-((s : ZMod d) + 1 + (b : ZMod d))) ∧
      IsUnit (-((s : ZMod d) + 1 + (b : ZMod d)) + (n : ZMod d))
    simp only [IsUnit.neg_iff, sub_eq_add_neg, add_comm (n : ZMod d)]
  · simp only [secondAt, Nat.cast_add, hcast]
    rfl

/-- At a selected even target the folded model coefficient is at least `XdH / 32`. -/
lemma model_coefficient_lower (kind : PairKind) {R X n₀ d H j : ℕ}
    (hX : 3 ≤ X) (hd : 0 < d) (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀)
    (hj : j < H) (hRlarge : 22500 ≤ R) (hR4 : R ^ 4 ≤ H) (hEven : Even (n₀ + d * j)) :
    (1 / 32 : ℝ) * (X : ℝ) * d * H ≤
      (coefficients kind (rowModel R d) X n₀ d H (degree kind H j)).re := by
  let n := n₀ + d * j
  let J := overlap kind H j
  let μ := rowScale d
  let : NeZero d := ⟨hd.ne'⟩
  have hH : 0 < H := by omega
  have hn0 : 0 < n := by dsimp [n]; omega
  have hR : 1 ≤ R := by omega
  have hpos (s b t : ℕ) (hs : s ∈ origins X) (hb : b ∈ range d) (ht : t < J)
      (hc : kind = .sum) :
      point s d b t ≤ n := by
    subst kind
    have he := sum_point_relation (i := (s,b)) hd hH hshort hn (mem_product.mpr ⟨hs,hb⟩) ht
    dsimp [n]
    exact Nat.le.intro (k := _) he
  have hmass : weightMass R d ^ 2 ≤ (H : ℝ) / 4 :=
    (model_mass_sq_le d hRlarge).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast hR4) (by norm_num))
  have hper (s b : ℕ) (hs : s ∈ origins X) (hb : b ∈ range d) :
      (if goodResidue d n (residueAt kind d s (b : ZMod d)) then μ ^ 2 * (H : ℝ) / 4 else 0) ≤
      ∑ t ∈ range J, rowModel R d (point s d b t) *
        rowModel R d (secondAt kind n (point s d b t)) := by
    let c := s + 1 + b
    have hpoint (t : ℕ) : point s d b t = c + d * t := by unfold point c; omega
    have happrox := model_row_pair_approx kind R d c n J (by
      intro t ht hc
      simpa only [← hpoint] using hpos s b t hs hb ht hc)
    have hsing := progression_singular_ge_half (d := d) hR hn0 hEven
    have hJ : (H : ℝ) ≤ J := Nat.cast_le.mpr (overlap_bounds kind hj).1
    have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    have hbelow : (H : ℝ) / 4 ≤ ∑ t ∈ range J,
        progressionModel R d (c + d * t) * progressionModel R d (secondAt kind n (c + d * t)) := by
      have hs := mul_le_mul_of_nonneg_left hsing hJ₀
      linarith only [(abs_le.mp happrox).1, hs, hmass, hJ]
    by_cases hbGood : goodResidue d n (residueAt kind d s (b : ZMod d))
    · have hsum :
          (∑ t ∈ range J, rowModel R d (point s d b t) *
            rowModel R d (secondAt kind n (point s d b t))) =
          μ ^ 2 * ∑ t ∈ range J, progressionModel R d (c + d * t) *
            progressionModel R d (secondAt kind n (c + d * t)) := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨hu,hv⟩ := (row_units_iff kind d n s b t (hpos s b t hs hb (mem_range.mp ht))).mpr hbGood
        simp only [rowModel, if_pos hu, if_pos hv, μ]
        rw [hpoint]
        ring
      rw [if_pos hbGood, hsum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hbelow (sq_nonneg μ)
    · rw [if_neg hbGood]
      apply sum_nonneg
      intro t ht
      have he := mt (row_units_iff kind d n s b t (hpos s b t hs hb (mem_range.mp ht))).mp hbGood
      by_cases hu : (point s d b t).Coprime d
      · have hv : ¬ (secondAt kind n (point s d b t)).Coprime d := fun hv => he ⟨hu,hv⟩
        simp [rowModel, hv]
      · simp [rowModel, hu]
  have hrow (s : ℕ) (hs : s ∈ origins X) :
      (d : ℝ) * (H : ℝ) / 8 ≤ ∑ b ∈ range d, ∑ t ∈ range J,
        rowModel R d (point s d b t) * rowModel R d (secondAt kind n (point s d b t)) := by
    have hg := good_residue_lower hd hEven
    have hcnt := good_residue_enumerate d n (residueAt kind d s)
    calc
      _ ≤ (μ ^ 2 * (goodResidueCount d n : ℝ)) * ((H : ℝ) / 4) := by
        convert mul_le_mul_of_nonneg_right hg (show 0 ≤ (H : ℝ) / 4 by positivity) using 1
        all_goals first | rfl | ring
      _ = ∑ b ∈ range d, if goodResidue d n (residueAt kind d s (b : ZMod d))
          then μ ^ 2 * (H : ℝ) / 4 else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, hcnt]
        ring
      _ ≤ _ := sum_le_sum fun b hb => hper s b hs hb
  rw [coefficient_pairs kind _ hd hshort hn hj, rows, sum_product]
  change 1 / 32 * (X : ℝ) * d * H ≤ ∑ s ∈ origins X, ∑ b ∈ range d, ∑ t ∈ range J,
    rowModel R d (point s d b t) * rowModel R d (secondAt kind n (point s d b t))
  have hcard : (X : ℝ) / 4 ≤ ((origins X).card : ℝ) := by
    have hN : X ≤ 4 * (origins X).card := by rw [origins, Nat.card_Icc]; omega
    have hN' : (X : ℝ) ≤ 4 * ((origins X).card : ℝ) := by exact_mod_cast hN
    linarith
  calc
    _ ≤ ((origins X).card : ℝ) * ((d : ℝ) * (H : ℝ) / 8) := by
      convert mul_le_mul_of_nonneg_right hcard (show 0 ≤ (d : ℝ) * (H : ℝ) / 8 by positivity)
        using 1
      all_goals first | rfl | ring
    _ = ∑ _s ∈ origins X, (d : ℝ) * (H : ℝ) / 8 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hrow

end Goldbach.ProgressionSqrt
