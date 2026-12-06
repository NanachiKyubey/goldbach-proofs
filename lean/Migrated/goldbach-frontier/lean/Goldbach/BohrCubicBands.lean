import Goldbach.BohrCubicLevels
import Goldbach.BohrCubicSampling

/-! Error in an empirical level set, summed on the inner, boundary and outer bands. -/

namespace Goldbach.BohrCubic
open Finset Bogolyubov
open scoped Classical BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def empirical {m : ℕ} (f : G → ℝ) (v : ℝ) (w : Fin m → G) (x : G) : ℝ :=
  bit ((m : ℝ) * v ≤ sampleSum w f x)

noncomputable def mismatch {m : ℕ} (f : G → ℝ) (v : ℝ) (V : Finset G) (w : Fin m → G) : ℝ :=
  ∑ x, |empirical f v w x - bit (x ∈ V)|

omit [AddCommGroup G] in
private theorem bit_sum (V : Finset G) (a : ℝ) :
    ∑ x : G, (if x ∈ V then a else 0) = V.card * a := by
  rw [← sum_filter]; simp [nsmul_eq_mul]

/-- The expected error at `x` is charged to the first outer band containing it,
or to its inner or boundary band. -/
private theorem point_error (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (b : ℕ) (hb : 0 < b) (j : ℕ) (x : G) :
    let V := level (averageShift A f) b
    let v := threshold b (j+1)
    (𝔼 w ∈ tuples A (sampleCount b), |empirical f v w x - bit (x ∈ V (j+1))|) ≤
      (if x ∈ V j then tailWeight 0 else 0) +
      (if x ∈ V (j+2) \ V j then 1 else 0) +
      ∑ l ∈ range (b+1), (if x ∈ V (j+(3+l)) then tailWeight l else 0) := by
  intro V v
  let m := sampleCount b
  have hs : 0 ≤ ∑ l ∈ range (b+1), (if x ∈ V (j+(3+l)) then tailWeight l else 0) :=
    sum_nonneg (fun _ _ => by split <;> positivity)
  by_cases hj : x ∈ V j
  · have hj₁ : x ∈ V (j+1) := level_mono _ b (by omega : j ≤ j+1) hj
    have hx : v + 1 / b ≤ averageShift A f x := by
      apply le_trans _ (mem_level.mp hj)
      dsimp [v, threshold]; push_cast; ring_nf; rfl
    have h (w : Fin m → G) : |empirical f v w x - bit (x ∈ V (j+1))| =
        bit (sampleSum w f x < (m : ℝ) * v) := by
      by_cases h : (m : ℝ) * v ≤ sampleSum w f x <;>
        simp [empirical, bit, hj₁, h, not_lt.mpr, lt_of_not_ge]
    simp only [h, mem_sdiff, hj, not_true_eq_false, and_false, if_false, add_zero]
    exact (lower_tail A hA f hf x b hb v hx).trans (le_add_of_nonneg_right hs)
  by_cases hj₂ : x ∈ V (j+2)
  · have hm (w : Fin m → G) : |empirical f v w x - bit (x ∈ V (j+1))| ≤ 1 := by
      unfold empirical bit; split <;> split <;> norm_num
    have hT : (tuples A m).Nonempty := card_pos.mp (by
      rw [show (tuples A m).card = A.card ^ m from Fintype.card_piFinset_const _ _]
      exact pow_pos hA.card_pos _)
    simp only [hj, if_false, if_pos (mem_sdiff.mpr ⟨hj₂, hj⟩), zero_add]
    exact (expect_le hT (fun w _ => hm w)).trans (le_add_of_nonneg_right hs)
  · have hj₁ : x ∉ V (j+1) := fun hh => hj₂ (level_mono _ b (by omega : j+1 ≤ j+2) hh)
    have hfull (l : ℕ) (hl : b ≤ j+(3+l)) : x ∈ V (j+(3+l)) := by
      change x ∈ level _ b _
      rw [level_full (g := averageShift A f) (fun y => expect_nonneg (fun a _ => (hf (y+a)).1)) hb hl]
      exact mem_univ _
    have hex : ∃ l : ℕ, x ∈ V (j+(3+l)) := ⟨b, hfull b (by omega)⟩
    let l := Nat.find hex
    have hl := Nat.find_spec hex
    have hlb : l ≤ b := Nat.find_min' hex (hfull b (by omega))
    have hprevious : x ∉ V (j+(2+l)) := by
      by_cases hl0 : l = 0
      · simpa [hl0] using hj₂
      · have hh := Nat.find_min hex (show l-1 < l by omega)
        have hh' : j + (3 + (l-1)) = j + (2+l) := by omega
        rwa [hh'] at hh
    have hx : averageShift A f x ≤ v - ((l : ℝ)+1)/b := by
      have hp : averageShift A f x < threshold b (j+(2+l)) := lt_of_not_ge (fun hh => hprevious (mem_level.mpr hh))
      refine hp.le.trans_eq ?_
      dsimp [v, threshold]; push_cast; ring
    have he (w : Fin m → G) : |empirical f v w x - bit (x ∈ V (j+1))| =
        bit ((m : ℝ) * v ≤ sampleSum w f x) := by
      simp [empirical, bit, hj₁]; split <;> norm_num
    have hterm := single_le_sum (f := fun k : ℕ => if x ∈ V (j+(3+k)) then tailWeight k else 0)
      (fun k (_ : k ∈ range (b+1)) => by split <;> positivity) (show l ∈ range (b+1) by simp; omega)
    rw [if_pos (show x ∈ V (j+(3+l)) from hl)] at hterm
    simp only [he, hj, hj₂, mem_sdiff, false_and, if_false, zero_add]
    exact (upper_tail A hA f hf x b hb l v hx).trans hterm

/-- Summing the geometric tails only costs a constant multiple of the
cardinality at the maximizing level, independently of the ambient density. -/
theorem band_error (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (b : ℕ) (hb : 0 < b) (j : ℕ)
    (hg : ∀ l : ℕ, ((level (averageShift A f) b (j+l)).card : ℝ) ≤
      tilt ^ l * (level (averageShift A f) b j).card) :
    (𝔼 w ∈ tuples A (sampleCount b),
      mismatch f (threshold b (j+1)) (level (averageShift A f) b (j+1)) w) ≤
      ((level (averageShift A f) b (j+1)).card : ℝ) / 128 := by
  let V := level (averageShift A f) b
  let n : ℝ := (V j).card
  let v := threshold b (j+1)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hterm (l : ℕ) : ((V (j+(3+l))).card : ℝ) * tailWeight l ≤
      (8 / 4096 * n) * (1/2 : ℝ)^l := by
    have ht : tilt ^ (3+l) ≤ (2 : ℝ)^(3+l) := pow_le_pow_left₀ (by norm_num [tilt]) (by norm_num [tilt]) _
    have hh := (hg (3+l)).trans (mul_le_mul_of_nonneg_right ht hn)
    calc
      _ ≤ ((2 : ℝ)^(3+l) * n) * tailWeight l := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by
        rw [pow_add, tailWeight, show (1/2 : ℝ) = 2 * (1/4) by norm_num, mul_pow]; ring
  have hgeom (k : ℕ) : ∑ l ∈ range k, (1/2 : ℝ)^l ≤ 2 := by
    have hh := geom_sum_mul (1/2 : ℝ) k
    linarith only [hh, pow_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)) k]
  have htail : ∑ l ∈ range (b+1), ((V (j+(3+l))).card : ℝ) * tailWeight l ≤ (16 / 4096) * n := calc
    _ ≤ ∑ l ∈ range (b+1), (8 / 4096 * n) * (1/2 : ℝ)^l := sum_le_sum fun l _ => hterm l
    _ = _ := (mul_sum ..).symm
    _ ≤ (8 / 4096 * n) * 2 := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
    _ = _ := by ring
  have hnest : V j ⊆ V (j+2) := level_mono _ b (by omega)
  have hband : ((V (j+2) \ V j).card : ℝ) ≤ (tilt^2 - 1) * n := by
    have hh : ((V (j+2) \ V j).card : ℝ) + n = (V (j+2)).card := by
      dsimp only [n]; exact_mod_cast card_sdiff_add_card_eq_card hnest
    linarith only [hh, hg 2]
  have hsum := sum_le_sum (s := (univ : Finset G)) (fun x _ => point_error A hA f hf b hb j x)
  change (∑ x, 𝔼 w ∈ tuples A (sampleCount b), |empirical f v w x - bit (x ∈ V (j+1))|) ≤ _ at hsum
  simp only [sum_add_distrib, bit_sum] at hsum
  rw [sum_comm] at hsum
  simp only [bit_sum, mul_one] at hsum
  simp only [mismatch, expect_sum_comm]
  have hnn : n ≤ ((V (j+1)).card : ℝ) := Nat.cast_le.mpr (card_le_card (level_mono _ _ (by omega : j ≤ j+1)))
  change _ ≤ ((V (j+1)).card : ℝ) / 128
  change _ ≤ n * tailWeight 0 + ((V (j+2) \ V j).card : ℝ) + _ at hsum
  norm_num only [tilt, tailWeight, pow_zero, mul_one] at hband hsum
  linarith only [hsum, hband, htail, hn, hnn]

end Goldbach.BohrCubic
