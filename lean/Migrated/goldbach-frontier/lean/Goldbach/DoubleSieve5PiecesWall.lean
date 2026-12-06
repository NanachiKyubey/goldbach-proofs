import Goldbach.DoubleSieve5Defs
import Goldbach.SieveRangePiecesAuxBasic

/-! Count every output near a moving proper-power boundary in one global exceptional set. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DS5Pieces

/-- A finite set of integer points in a real interval of length `hi - lo`. -/
theorem card_nat_interval_le (S : Finset ℕ) {lo hi : ℝ} (hle : lo ≤ hi)
    (hS : ∀ n ∈ S, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) :
    (S.card : ℝ) ≤ hi - lo + 1 := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    have ha := (hS _ (min'_mem S h)).1
    have hb := (hS _ (max'_mem S h)).2
    have hab : a ≤ b := min'_le _ _ (max'_mem S h)
    have hsub : S ⊆ Icc a b :=
      fun n hn => mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
    have hcard : S.card ≤ b + 1 - a := (card_le_card hsub).trans_eq (Nat.card_Icc a b)
    have hcast := (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ))
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
    change lo ≤ (a : ℝ) at ha
    change (b : ℝ) ≤ hi at hb
    linarith
  · simp [not_nonempty_iff_eq_empty.mp h]
    linarith

theorem card_multiples_near_le (S : Finset ℕ) {d : ℕ} (hd : 0 < d)
    {y w : ℝ} (hw : 0 ≤ w)
    (hS : ∀ n ∈ S, d ∣ n ∧ |(n : ℝ) - y| ≤ w) :
    (S.card : ℝ) ≤ 1 + 2 * w / d := by
  have hinj : Set.InjOn (fun n : ℕ => n / d) S := by
    intro n hn m hm he
    change n / d = m / d at he
    calc
      n = n / d * d := (Nat.div_mul_cancel (hS n hn).1).symm
      _ = m / d * d := by rw [he]
      _ = m := Nat.div_mul_cancel (hS m hm).1
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcount := card_nat_interval_le (S.image fun n => n / d)
    (lo := (y - w) / d) (hi := (y + w) / d) (by gcongr; linarith) (by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
      obtain ⟨hdvd, hnear⟩ := hS n hn
      have hn' : ((n / d : ℕ) : ℝ) * d = n := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      obtain ⟨hl, hu⟩ := abs_le.mp hnear
      exact ⟨(div_le_iff₀ hd').mpr (by linarith), (le_div_iff₀ hd').mpr (by linarith)⟩)
  rw [card_image_of_injOn hinj] at hcount
  convert hcount using 1
  ring

/-- The exceptional set for one exponent, over the whole output support. -/
def wall (X : ℕ) (γ ξ K : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun n : ℕ => ∃ d ∈ n.divisors,
    x X / 16 ≤ (d : ℝ) ^ (1 / γ) ∧ (d : ℝ) ^ (1 / γ) ≤ 4 * x X ∧
    |(n : ℝ) - (d : ℝ) ^ (1 / γ)| ≤ K * x X ^ (1 - ξ)

/-- Counting the quotient in each divisor progression suffices because the divisors lie
in a fixed-ratio band. The count applies uniformly across all output intervals. -/
theorem wall_card_le {X : ℕ} (hX : 3 ≤ X) {γ ξ K : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) :
    ((wall X γ ξ K).card : ℝ) ≤
      (4 : ℝ) ^ γ * x X ^ γ + (4 : ℝ) ^ γ * (2 * K * (16 : ℝ) ^ γ) * x X ^ (1 - ξ) := by
  have hx : 0 < x X := (zero_lt_one.trans (SieveRangePieces.one_lt_x hX))
  let a := (x X / 16) ^ γ
  let b := (4 * x X) ^ γ
  let w := K * x X ^ (1 - ξ)
  let D := (Icc 1 ⌊b⌋₊).filter fun d : ℕ => a ≤ (d : ℝ)
  let V := fun d : ℕ => (Icc 1 (Y X)).filter fun n : ℕ =>
    d ∣ n ∧ |(n : ℝ) - (d : ℝ) ^ (1 / γ)| ≤ w
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 ≤ w := mul_nonneg (by linarith) (Real.rpow_nonneg hx.le _)
  have hD : (D.card : ℝ) ≤ b := calc
    _ ≤ ((Icc 1 ⌊b⌋₊).card : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
    _ = (⌊b⌋₊ : ℕ) := by simp [Nat.card_Icc]
    _ ≤ b := Nat.floor_le hb.le
  have hsub : wall X γ ξ K ⊆ D.biUnion V := by
    intro n hn
    obtain ⟨hnI, d, hd, hdl, hdu, hwall⟩ := mem_filter.mp hn
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_dvd_of_pos hdvd (mem_Icc.mp hnI).1
    have he : ((d : ℝ) ^ (1 / γ)) ^ γ = d := by
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
    have hda : a ≤ (d : ℝ) :=
      (Real.rpow_le_rpow (show 0 ≤ x X / 16 by positivity) hdl hγ.le).trans_eq he
    have hdb : (d : ℝ) ≤ b :=
      he ▸ Real.rpow_le_rpow (show 0 ≤ (d : ℝ) ^ (1 / γ) by positivity) hdu hγ.le
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.le_floor hdb⟩, hda⟩,
      mem_filter.mpr ⟨hnI, hdvd, hwall⟩⟩
  have hV (d : ℕ) (hd : d ∈ D) : ((V d).card : ℝ) ≤ 1 + 2 * w / a := by
    obtain ⟨hdI, hda⟩ := mem_filter.mp hd
    refine (card_multiples_near_le (V d) (mem_Icc.mp hdI).1 hw
      (fun n hn => (mem_filter.mp hn).2)).trans ?_
    have hdiv : 2 * w / (d : ℝ) ≤ 2 * w / a :=
      div_le_div_of_nonneg_left (by positivity) ha hda
    linarith only [hdiv]
  calc
    _ ≤ ∑ d ∈ D, ((V d).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _d ∈ D, (1 + 2 * w / a) := sum_le_sum hV
    _ = (D.card : ℝ) * (1 + 2 * w / a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ b * (1 + 2 * w / a) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by
      dsimp [a, b, w]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx.le,
        Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 16)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hx γ),
        ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 16) γ)]

end DS5Pieces

theorem ds5_wall_count : DS5Plan.wallCount := by
  intro γ ξ K hγ _ _ hK
  let A := (4 : ℝ) ^ γ
  let B := A * (2 * K * (16 : ℝ) ^ γ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    dsimp [B]
    have : 0 < K := by linarith
    positivity
  refine ⟨A + B, by positivity, 3, le_rfl, fun X hX => ?_⟩
  change ((DS5Pieces.wall X γ ξ K).card : ℝ) ≤
    (A + B) * (x X ^ (1 - ξ) + x X ^ γ)
  refine (DS5Pieces.wall_card_le hX hγ hK).trans ?_
  have hx : 0 < x X := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  nlinarith only [mul_nonneg hA.le (Real.rpow_nonneg hx.le (1 - ξ)),
    mul_nonneg hB.le (Real.rpow_nonneg hx.le γ)]

end
end Goldbach
