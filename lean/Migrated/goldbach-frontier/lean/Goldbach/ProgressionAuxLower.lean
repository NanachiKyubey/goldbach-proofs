import Goldbach.ProgressionAuxModelCount
import Goldbach.ProgressionAuxUnits

namespace Goldbach.Progression

open Finset
open scoped Classical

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

/-- Every selected even model coefficient is at least a fixed multiple of `XdH`. -/
theorem model_pair_lower_bound (kind : PairKind) : ModelPairLowerBound kind := by
  refine ⟨1 / 32, 24, by norm_num, ?_⟩
  intro X n₀ d H j hX hd hshort hn hn' hj hR24 hEven
  let R := Nat.nthRoot 6 H
  let n := n₀ + d * j
  let J := overlap kind H j
  let μ := rowScale d
  let : NeZero d := ⟨hd.ne'⟩
  have hH : 0 < H := by omega
  have hn0 : 0 < n := by dsimp [n]; omega
  have hR : 1 ≤ R := (by norm_num : 1 ≤ 24).trans hR24
  have hpos (s b t : ℕ) (hs : s ∈ origins X) (hb : b ∈ range d) (ht : t < J)
      (hc : kind = .sum) :
      point s d b t ≤ n := by
    subst kind
    have he := sum_point_relation (i := (s,b)) hd hH hshort hn (mem_product.mpr ⟨hs,hb⟩) ht
    dsimp [n]
    exact Nat.le.intro (k := _) he
  have hmass : weightMass R d ^ 2 ≤ (H : ℝ) / 4 := by
    have hR' : (24 : ℝ) ≤ R := by exact_mod_cast hR24
    have hRH : (R : ℝ) ^ 6 ≤ H := by exact_mod_cast (floor_cutoff_facts hH).2.1
    have hR2 : (576 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith [sq_nonneg ((R : ℝ) - 24)]
    have hh := mul_le_mul_of_nonneg_right hR2 (show 0 ≤ (R : ℝ) ^ 4 by positivity)
    have hw := pow_le_pow_left₀ (weightMass_nonneg R d) (weight_mass_coarse R d hR) 2
    nlinarith only [hh, hw, hRH]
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

end Goldbach.Progression
