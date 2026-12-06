import GoldbachBridge.RoughPrimeReciprocals
import Mathlib.Data.Finset.NAry

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Seven-factor products up to `Y` whose final three factors satisfy the given
one-sided dyadic ratio restriction. Each product is counted once. -/
noncomputable def crossingBandProducts (Y : ℕ) (S : Finset ℕ) (B : ℝ) : Finset ℕ :=
  (range (Y+1)).filter (fun m => ∃ f : Fin 5 → ℕ, (∀ i, f i ∈ S) ∧
    ∃ y ∈ S, ∃ z ∈ S, (∏ i, f i)*y*z = m ∧
      B*(z : ℝ) ≤ (f 4 : ℝ)*y ∧ (f 4 : ℝ)*y ≤ 2*B*z)

private theorem scaled_sqrt_sq {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t) :
    t * Real.sqrt (P/t)^2 = P := by
  rw [Real.sq_sqrt (div_nonneg hP ht.le)]
  field_simp

private theorem crossing_rectangle {P t y z : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hprod : y*z ≤ P) (hl : z ≤ t*y) (hu : t*y ≤ 2*z) :
    let R := Real.sqrt (P/t)
    y ≤ 2*R ∧ z ≤ t*R := by
  intro R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have he : t*R^2 = P := scaled_sqrt_sq hP ht
  constructor
  · apply (sq_le_sq₀ hy (by positivity : 0 ≤ 2*R)).mp
    apply le_of_mul_le_mul_left (a := t) _ ht
    nlinarith only [mul_le_mul_of_nonneg_right hu hy, hprod, he, mul_nonneg ht.le (sq_nonneg R)]
  · apply (sq_le_sq₀ hz (mul_nonneg ht.le hR)).mp
    calc z^2 ≤ t*(y*z) := by nlinarith only [mul_le_mul_of_nonneg_right hl hz]
         _ ≤ t*P := mul_le_mul_of_nonneg_left hprod ht.le
         _ = (t*R)^2 := by rw [← he]; ring

/-- For any fixed positive dyadic scale, the seven-factor products in the crossing band
cost at most two logarithmic denominators and a fifth power of the prime reciprocal sum. -/
theorem crossing_band_products_card {Y : ℕ} {S : Finset ℕ} {K B : ℝ}
    (hL : 0 < Real.log Y) (hK : 0 < K) (hB : 0 < B)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Real.log Y ≤ K*Real.log p) :
    ((crossingBandProducts Y S B).card : ℝ) ≤
      8*K^2*(Y : ℝ)/(Real.log Y)^2*(∑ p ∈ S, 1/(p : ℝ))^5 := by
  let F := Fintype.piFinset fun _ : Fin 5 => S
  let D := fun f : Fin 5 → ℕ => ∏ i, f i
  let t := fun f : Fin 5 → ℕ => (f 4 : ℝ)/B
  let P := fun f : Fin 5 → ℕ => (Y : ℝ)/(D f : ℝ)
  let R := fun f : Fin 5 → ℕ => Real.sqrt (P f / t f)
  let left := fun f : Fin 5 → ℕ => S.filter (fun y : ℕ => (y : ℝ) ≤ 2*R f)
  let right := fun f : Fin 5 → ℕ => S.filter (fun z : ℕ => (z : ℝ) ≤ t f*R f)
  let slices := fun f : Fin 5 → ℕ => image₂ (fun y z => D f*y*z) (left f) (right f)
  have hD {f : Fin 5 → ℕ} (hf : f ∈ F) : 0 < (D f : ℝ) := by
    exact_mod_cast Finset.prod_pos (s := univ) (f := f) fun i _ =>
      (hS (f i) (Fintype.mem_piFinset.mp hf i)).1.pos
  have ht {f : Fin 5 → ℕ} (hf : f ∈ F) : 0 < t f :=
    div_pos (Nat.cast_pos.mpr (hS (f 4) (Fintype.mem_piFinset.mp hf 4)).1.pos) hB
  have hP (f : Fin 5 → ℕ) : 0 ≤ P f := div_nonneg (Nat.cast_nonneg Y) (Nat.cast_nonneg _)
  have hR (f : Fin 5 → ℕ) : 0 ≤ R f := Real.sqrt_nonneg _
  have cover : crossingBandProducts Y S B ⊆ F.biUnion slices := by
    intro m hm
    obtain ⟨hm, f, hf, y, hy, z, hz, hprod, hlo, hhi⟩ := mem_filter.mp hm
    have hf' : f ∈ F := Fintype.mem_piFinset.mpr hf
    have hyz : D f*y*z ≤ Y := hprod ▸ Nat.le_of_lt_succ (mem_range.mp hm)
    have hyz' : (D f : ℝ)*y*z ≤ Y := by exact_mod_cast hyz
    have harea : (y : ℝ)*z ≤ P f := (le_div_iff₀ (hD hf')).mpr (by linarith only [hyz'])
    have lower : (z : ℝ) ≤ t f*y := calc
      (z : ℝ) ≤ (f 4 : ℝ)*y/B := (le_div_iff₀ hB).mpr (by linarith only [hlo])
      _ = t f*y := by dsimp only [t]; ring
    have upper : t f*y ≤ 2*(z : ℝ) := calc
      t f*y = (f 4 : ℝ)*y/B := by dsimp only [t]; ring
      _ ≤ 2*(z : ℝ) := (div_le_iff₀ hB).mpr (by linarith only [hhi])
    have hb := crossing_rectangle (hP f) (ht hf') (Nat.cast_nonneg y) (Nat.cast_nonneg z)
      harea lower upper
    exact mem_biUnion.mpr ⟨f, hf', mem_image₂.mpr
      ⟨y, mem_filter.mpr ⟨hy,hb.1⟩, z, mem_filter.mpr ⟨hz,hb.2⟩, hprod⟩⟩
  let C := 8*K^2*(Y : ℝ)/(Real.log Y)^2
  have slice_bound (f : Fin 5 → ℕ) (hf : f ∈ F) :
      ((slices f).card : ℝ) ≤ C*(∏ i, 1/(f i : ℝ)) := by
    have hl : ((left f).card : ℝ) ≤ 2*K*(2*R f)/Real.log Y :=
      rough_prime_window_card hL hK (by positivity [hR f]) hS
    have hr : ((right f).card : ℝ) ≤ 2*K*(t f*R f)/Real.log Y :=
      rough_prime_window_card hL hK (mul_nonneg (ht hf).le (hR f)) hS
    have hrec : (∏ i, 1/(f i : ℝ)) = 1/(D f : ℝ) := by
      simp [D]
    calc
      ((slices f).card : ℝ) ≤ ((left f).card : ℝ)*(right f).card := by
        exact_mod_cast Finset.card_image₂_le (fun y z => D f*y*z) (left f) (right f)
      _ ≤ (2*K*(2*R f)/Real.log Y)*(2*K*(t f*R f)/Real.log Y) :=
        mul_le_mul hl hr (Nat.cast_nonneg _) (by positivity [hR f])
      _ = 8*K^2/(Real.log Y)^2 * (t f*(R f)^2) := by ring
      _ = C*(∏ i, 1/(f i : ℝ)) := by
        rw [show t f*(R f)^2 = P f from scaled_sqrt_sq (hP f) (ht hf), hrec]
        dsimp only [C,P]
        ring
  calc
    ((crossingBandProducts Y S B).card : ℝ) ≤ ∑ f ∈ F, ((slices f).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ f ∈ F, C*(∏ i, 1/(f i : ℝ)) := sum_le_sum slice_bound
    _ = _ := by rw [← mul_sum, Finset.sum_pow']

end GoldbachBridge.RoughReflection
