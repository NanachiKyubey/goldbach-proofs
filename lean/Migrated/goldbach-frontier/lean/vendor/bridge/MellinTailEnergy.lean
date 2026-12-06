import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

namespace GoldbachBridge.MellinGrid

open Finset

/-- The bins k and -k-1 have the same nonnegative index. -/
private def tailBin : ℤ → ℕ
  | .ofNat k => k
  | .negSucc k => k

private theorem tail_bin_eq (z : ℤ) (k : ℕ) :
    tailBin z=k ↔ z=(k : ℤ) ∨ z=-(k : ℤ)-1 := by
  cases z with
  | ofNat j =>
    change j=k ↔ (j : ℤ)=k ∨ (j : ℤ)=-(k : ℤ)-1
    omega
  | negSucc j =>
    simp only [tailBin,Int.negSucc_eq]
    omega

private theorem tail_bin_le (x : ℝ) : (tailBin ⌊x⌋ : ℝ) ≤ |x| := by
  rcases hz : ⌊x⌋ with k | k
  · have h := Int.floor_le x
    rw [hz] at h
    exact h.trans (le_abs_self x)
  · have h := Int.lt_floor_add_one x
    rw [hz,Int.cast_negSucc] at h
    push_cast at h
    change (k : ℝ) ≤ |x|
    linarith only [h,neg_le_abs x]

private theorem tail_bin_mass {ι : Type*} (S : Finset ι) (f : ι → ℝ) (m : ι → ℕ)
    (B k : ℕ) (hbin : ∀ l : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=l), m i ≤ B) :
    ∑ i ∈ S.filter (fun i => tailBin ⌊f i⌋=k), m i ≤ 2*B := by
  classical
  have eqn : S.filter (fun i => tailBin ⌊f i⌋=k) =
      S.filter (fun i => ⌊f i⌋=(k : ℤ)) ∪ S.filter (fun i => ⌊f i⌋=-(k : ℤ)-1) := by
    ext i
    simp only [mem_filter,mem_union,tail_bin_eq,and_or_left]
  have hdis : Disjoint (S.filter (fun i => ⌊f i⌋=(k : ℤ)))
      (S.filter (fun i => ⌊f i⌋=-(k : ℤ)-1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hk := (mem_filter.mp hi).2
    have hl := (mem_filter.mp hj).2
    omega
  rw [eqn, sum_union hdis]
  linarith only [hbin (k : ℤ),hbin (-(k : ℤ)-1)]

/-- A finite inverse-square sum uses only twice the reciprocal of its left endpoint. -/
theorem mellin_reciprocal_square_sum (a : ℝ) (ha : 1 ≤ a) (D : ℕ) :
    ∑ k ∈ range D, 1/(a+(k : ℝ))^2 ≤ 2/a := by
  have ha0 := zero_lt_one.trans_le ha
  have term (k : ℕ) : 1/(a+(k : ℝ))^2 ≤
      2*(1/(a+k)-1/(a+(k+1 : ℕ))) := by
    let u := a+(k : ℝ)
    have hu : 1 ≤ u := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hu0 := zero_lt_one.trans_le hu
    have hv : 0 < u+1 := by positivity
    change 1/u^2 ≤ 2*(1/u-1/(a+↑(k+1)))
    rw [show a+↑(k+1) = u+1 by push_cast; dsimp [u]; ring]
    have hd : 1/u-1/(u+1) = 1/(u*(u+1)) := by field_simp; ring
    rw [hd, mul_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hu0) (mul_pos hu0 hv)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu hu0.le]
  have telescope (L : ℕ) : (∑ k ∈ range L, (1/(a+k)-1/(a+↑(k+1)))) =
      1/a-1/(a+L) := by
    induction L with
    | zero => simp
    | succ L ih => rw [sum_range_succ,ih]; ring
  calc
    _ ≤ ∑ k ∈ range D, 2*(1/(a+k)-1/(a+↑(k+1))) := sum_le_sum (fun k _ => term k)
    _ = 2*(1/a-1/(a+D)) := by rw [← mul_sum,telescope]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) zero_le_two).trans_eq
      (by ring)

/-- For coefficients capped by δ at zero and by 3/|f| off zero, the entire
multiplicity-weighted energy is small independently of the largest frequency. -/
theorem mellin_tail_energy {ι : Type*} (S : Finset ι) (f : ι → ℝ) (m : ι → ℕ)
    (b : ι → ℂ) (B : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbin : ∀ k : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=k), m i ≤ B)
    (hcap : ∀ i ∈ S, ‖b i‖ ≤ δ)
    (htail : ∀ i ∈ S, 0 < |f i| → ‖b i‖ ≤ 3/|f i|) :
    ∑ i ∈ S, (m i : ℝ)*‖b i‖^2 ≤ 64*(B : ℝ)*δ := by
  classical
  let a := 1/δ
  have ha : 1 ≤ a := (one_le_div hδ).mpr hδ₁
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have haδ : a*δ=1 := one_div_mul_cancel hδ.ne'
  let index (i : ι) := tailBin ⌊f i⌋
  let D := S.sup index + 1
  have member : ∀ i ∈ S, index i ∈ range D := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := index) hi))
  have major (i : ι) (hi : i ∈ S) : ‖b i‖^2 ≤ 16/(a+(index i : ℝ))^2 := by
    have low := (mul_le_mul_of_nonneg_left (hcap i hi) ha0.le).trans_eq haδ
    have high : ‖b i‖*|f i| ≤ 3 := by
      by_cases hp : 0 < |f i|
      · exact (le_div_iff₀ hp).mp (htail i hi hp)
      · rw [le_antisymm (le_of_not_gt hp) (abs_nonneg _),mul_zero]
        norm_num
    have hi₀ : (index i : ℝ) ≤ |f i| := tail_bin_le (f i)
    have hindexed := mul_le_mul_of_nonneg_left hi₀ (norm_nonneg (b i))
    have hsingle : ‖b i‖ ≤ 4/(a+(index i : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [low, high, hindexed]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsingle 2).trans_eq (by rw [div_pow]; norm_num)
  have per (k : ℕ) :
      (∑ i ∈ S.filter (fun i => index i=k), (m i : ℝ)*‖b i‖^2) ≤
        32*B*(1/(a+(k : ℝ))^2) := by
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => index i=k), (m i : ℝ)*(16/(a+(k : ℝ))^2) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hin,hk⟩ := mem_filter.mp hi
        exact mul_le_mul_of_nonneg_left (hk ▸ major i hin) (Nat.cast_nonneg _)
      _ = ((∑ i ∈ S.filter (fun i => index i=k), m i : ℕ) : ℝ)*(16/(a+(k : ℝ))^2) := by
        rw [Nat.cast_sum,sum_mul]
      _ ≤ (2*(B : ℝ))*(16/(a+(k : ℝ))^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast tail_bin_mass S f m B k hbin
      _ = _ := by ring
  calc
    _ = ∑ k ∈ range D, ∑ i ∈ S.filter (fun i => index i=k), (m i : ℝ)*‖b i‖^2 :=
      (sum_fiberwise_of_maps_to member _).symm
    _ ≤ ∑ k ∈ range D, 32*B*(1/(a+(k : ℝ))^2) := sum_le_sum (fun k _ => per k)
    _ = (32*B)*(∑ k ∈ range D, 1/(a+(k : ℝ))^2) := (mul_sum ..).symm
    _ ≤ (32*B)*(2/a) := mul_le_mul_of_nonneg_left (mellin_reciprocal_square_sum a ha D)
      (by positivity)
    _ = _ := by dsimp [a]; field_simp; ring

end GoldbachBridge.MellinGrid
