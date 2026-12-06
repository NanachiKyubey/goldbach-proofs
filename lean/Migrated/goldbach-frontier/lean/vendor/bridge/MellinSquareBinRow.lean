import MellinTailEnergy

namespace GoldbachBridge.MellinGrid

open Finset
open scoped Classical

/-- Translating real ordinates splits each integer unit bin between at most
two of the original bins, including when an ordinate sits on a boundary. -/
theorem mellin_translated_bin_count {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (m : ι → ℕ) (B : ℕ) (x : ℝ)
    (hbin : ∀ k : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=k), m i ≤ B) (k : ℤ) :
    ∑ i ∈ S.filter (fun i => ⌊f i-x⌋=k), m i ≤ 2*B := by
  classical
  let a := k+⌊x⌋
  have locate (i : ι) (hi : ⌊f i-x⌋=k) : ⌊f i⌋=a ∨ ⌊f i⌋=a+1 := by
    have h₀ := Int.floor_le (f i-x)
    have h₁ := Int.lt_floor_add_one (f i-x)
    rw [hi] at h₀ h₁
    have ha : (a:ℝ) ≤ f i := by dsimp [a]; push_cast; linarith [Int.floor_le x]
    have hb : f i < (a:ℝ)+2 := by dsimp [a]; push_cast; linarith [Int.lt_floor_add_one x]
    have hfloor₀ : a ≤ ⌊f i⌋ := Int.le_floor.mpr ha
    have hfloor₁ : ⌊f i⌋ < a+2 := Int.floor_lt.mpr (by exact_mod_cast hb)
    omega
  calc
    _ ≤ (∑ i ∈ S.filter (fun i => ⌊f i⌋=a), m i) +
        (∑ i ∈ S.filter (fun i => ⌊f i⌋=a+1), m i) := by
      simp only [sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases hi : ⌊f i-x⌋=k
      · rw [if_pos hi]
        rcases locate i hi with h | h <;> simp [h]
      · simp [hi]
    _ ≤ _ := by linarith [hbin a,hbin (a+1)]

/-- Uniform row bound for the squared (Fejér) kernel with zero multiplicities. -/
theorem mellin_square_bin_row {ι : Type*} (S : Finset ι) (f : ι → ℝ) (m : ι → ℕ)
    (B : ℕ) (x : ℝ) (hbin : ∀ k : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=k), m i ≤ B) :
    ∑ i ∈ S, (m i:ℝ)*(1/(1+|f i-x|))^2 ≤ 128*(B:ℝ) := by
  let g (i : ι) := f i-x
  let b (i : ι) := ((1/(1+|g i|):ℝ):ℂ)
  have eqn (i : ι) : ‖b i‖ = 1/(1+|g i|) := Complex.norm_of_nonneg (by positivity)
  have cap (i : ι) (_ : i∈S) : ‖b i‖ ≤ 1 := by
    rw [eqn]
    exact (div_le_one (by positivity : 0 < 1+|g i|)).mpr (by linarith [abs_nonneg (g i)])
  have tail (i : ι) (_ : i∈S) (hi : 0 < |g i|) : ‖b i‖ ≤ 3/|g i| := by
    rw [eqn]
    exact (one_div_le_one_div_of_le hi (by linarith)).trans
      (div_le_div_of_nonneg_right (by norm_num) hi.le)
  have h := mellin_tail_energy S g m b (2*B) 1 (by norm_num) le_rfl
    (mellin_translated_bin_count S f m B x hbin) cap tail
  simpa only [eqn,g,Nat.cast_mul,Nat.cast_ofNat,mul_one,show (128:ℝ)=64*2 by norm_num,mul_assoc] using h

end GoldbachBridge.MellinGrid
