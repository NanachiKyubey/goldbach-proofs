import Goldbach.DoubleSieve4Defs

/-! Module E2 of the double sieve at `83/641`: the two supports `(X/4, X/2]` and `(X/2, X]` of the weights.

Bounds on the support `dsIv plus X`, the splitting of a product `k * s` into the interval of the
cofactor, and the coordinates of the rectangles. Both supports lie in `(X/4, X]`. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DoubleSieve4Pieces

theorem lo_ge (plus : Bool) (X : ℕ) : X / 4 ≤ dsLo plus X := by
  unfold dsLo
  split_ifs <;> omega

theorem hi_le (plus : Bool) (X : ℕ) : dsHi plus X ≤ X := by
  unfold dsHi
  split_ifs <;> omega

theorem iv_le {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : n ≤ X :=
  (mem_Ioc.mp hn).2.trans (hi_le plus X)

theorem iv_bounds {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : 1 ≤ n ∧ n ≤ Y X := by
  have h := mem_Ioc.mp hn
  have h2 := hi_le plus X
  unfold Y
  omega

theorem mem_prod_iv {plus : Bool} {X k s : ℕ} (hk : 0 < k) :
    k * s ∈ dsIv plus X ↔ s ∈ Ioc (dsLo plus X / k) (dsHi plus X / k) := by
  simp only [dsIv, mem_Ioc, Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk,
    Nat.mul_comm s k]

theorem factor_bounds {plus : Bool} {X k s : ℕ} (h : k * s ∈ dsIv plus X) :
    k ∈ Icc 1 (Y X) ∧ s ∈ Icc 1 (Y X) := by
  obtain ⟨hpos, hbound⟩ := iv_bounds h
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by simp [hk] at hpos
  have hs : 0 < s := Nat.pos_of_ne_zero fun hs => by simp [hs] at hpos
  exact ⟨mem_Icc.mpr ⟨hk, (Nat.le_mul_of_pos_right _ hs).trans hbound⟩,
    mem_Icc.mpr ⟨hs, (Nat.le_mul_of_pos_left _ hk).trans hbound⟩⟩

theorem rect_coordinates {plus : Bool} {X : ℕ} {p : DS4Params} {b : ℕ × ℕ}
    (hb : b ∈ ds4Rects plus X p) :
    (∀ v ∈ J_N b.1, 1 ≤ v ∧ v ≤ Y X) ∧ (∀ s ∈ J_N b.2, 1 ≤ s ∧ s ≤ Y X) := by
  obtain ⟨hsides, k, hk, s, hs, _, hi⟩ := mem_filter.mp hb
  obtain ⟨hM, hN⟩ := mem_product.mp hsides
  have hM0 := (SieveRangePieces.mem_sides_bounds hM).1
  have hN0 := (SieveRangePieces.mem_sides_bounds hN).1
  have hk0 := hM0.trans_le (mem_Ico.mp hk).1
  have hs0 := hN0.trans_le (mem_Ico.mp hs).1
  have hi' := iv_le hi
  have hM' := (mem_Ico.mp hk).1.trans ((Nat.le_mul_of_pos_right _ hs0).trans hi')
  have hN' := (mem_Ico.mp hs).1.trans ((Nat.le_mul_of_pos_left _ hk0).trans hi')
  constructor <;> intro j hj <;> obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  · change j < 2 * b.1 at hhi
    unfold Y
    omega
  · change j < 2 * b.2 at hhi
    unfold Y
    omega

end DoubleSieve4Pieces

end
end Goldbach
