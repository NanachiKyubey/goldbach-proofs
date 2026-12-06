import Goldbach.SubrootQuarterProgression

/-! Covering a progression in the sixfold difference set. -/

namespace Goldbach.SubrootQuarter
open Finset
open scoped Classical Pointwise

private theorem card_four_sub_three (B : Finset ℤ) (hB : B.Nonempty) {D : ℝ}
    (hD : ((B-B).card : ℝ) ≤ D * B.card) :
    (((B+B+B+B)-(B+B+B)).card : ℝ) ≤ D^7 * B.card := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 4 3
  have hfour : (4 : ℕ) • B = B+B+B+B := by rw [show 4 = (3 : ℕ)+1 by decide, succ_nsmul, three'_nsmul]
  rw [hfour, three'_nsmul] at h
  have hh : (((B+B+B+B)-(B+B+B)).card : ℝ) ≤
      (((B-B).card : ℝ) / B.card)^7 * B.card := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr h
  have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  apply hh.trans
  gcongr
  exact (div_le_iff₀ hpos).mpr hD

/-- The `|B| H` pairs land in `4B-3B`; one translate contains at least
`H/D^7` elements of `B`. -/
private theorem dense_translate {B : Finset ℤ} (hB : B.Nonempty) {D : ℝ} (hD : 1 ≤ D)
    (hdiff : ((B-B).card : ℝ) ≤ D * B.card) (a d : ℤ) (H : ℕ)
    (hside : ∀ j : ℕ, j < H → a+d*(j : ℤ) ∈ (B+B+B)-(B+B+B)) :
    ∃ z : ℤ, (H : ℝ) ≤ D ^ 7 * (((range H).filter (fun j : ℕ => z + d * (j : ℤ) ∈ B)).card : ℝ) := by
  let T := (B+B+B+B)-(B+B+B)
  let count (t : ℤ) := ((range H).filter fun j : ℕ => t + a + d * (j : ℤ) ∈ B).card
  have hT : T.Nonempty := (((hB.add hB).add hB).add hB).sub ((hB.add hB).add hB)
  have hm (j : ℕ) (hj : j < H) (b : ℤ) (hb : b ∈ B) : b-(a+d*(j : ℤ)) ∈ T := by
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp (hside j hj)
    rw [← he, show b-(u-v) = (v+b)-u by abel]
    exact sub_mem_sub (add_mem_add hv hb) hu
  have hsum : (H : ℝ) * B.card ≤ ∑ t ∈ T, (count t : ℝ) := by exact_mod_cast ACInput.sum_card_ge hm
  have hTcard : (T.card : ℝ) ≤ D^7 * B.card := card_four_sub_three B hB hdiff
  have hle : ∑ _t ∈ T, (H : ℝ) ≤ ∑ t ∈ T, D ^ 7 * (count t : ℝ) := by
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
    calc
      _ ≤ (D ^ 7 * B.card) * H := mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg _)
      _ = D^7 * ((H : ℝ) * B.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (pow_nonneg (zero_le_one.trans hD) 7)
  obtain ⟨t, _, ht⟩ := exists_le_of_sum_le hT hle
  exact ⟨t+a, ht⟩

theorem covered_quarter : ∃ W : ℝ, 0 < W ∧ Covered 4 W := by
  refine ⟨9 + (2 : ℝ)^40 * 202^3 * (128*202 + 1), by positivity, ?_⟩
  intro B D hB hD hdiff
  obtain ⟨e, L, he, hmem, hlog⟩ := integer_progression B D hB hD hdiff
  obtain ⟨a₀, d, hd, hside⟩ := ACInput.exists_translate_of_homogeneous he hmem
  obtain ⟨a, hcover⟩ := dense_translate hB hD hdiff a₀ d _ hside
  refine ⟨a, d, 2*L+1, hd, by omega, ?_, hcover⟩
  push_cast
  exact hlog

end Goldbach.SubrootQuarter
