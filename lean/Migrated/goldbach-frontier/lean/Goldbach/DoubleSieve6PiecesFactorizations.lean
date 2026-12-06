import Goldbach.DoubleSieve6PiecesSums

/-! Enumerate the bare two-prefix sum by positive factors. The product cap
stays on the complete product at each reindexing. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

theorem sum_factor_triples {R : Type*} [AddCommMonoid R] (Y : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 Y, ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors, F q u (n / q / u)) =
      ∑ q ∈ Icc 1 Y, ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y,
        if q * u * v ≤ Y then F q u v else 0 := by
  rw [sum_factor_pairs Y (fun q m => ∑ u ∈ m.divisors, F q u (m / u))]
  refine sum_congr rfl fun q hq => ?_
  let G (u v : ℕ) := if q * u * v ≤ Y then F q u v else 0
  calc
    _ = ∑ m ∈ Icc 1 Y, ∑ u ∈ m.divisors, G u (m / u) := by
      refine sum_congr rfl fun m _ => ?_
      have hterm (u : ℕ) (hu : u ∈ m.divisors) :
          G u (m / u) = if q * m ≤ Y then F q u (m / u) else 0 := by
        simp only [G, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
      rw [sum_congr rfl hterm]
      split_ifs <;> simp
    _ = _ := by
      rw [sum_factor_pairs Y G]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases huv : u * v ≤ Y
      · simp only [huv, if_true, G]
      · have h : ¬q * u * v ≤ Y := fun hv =>
          huv ((Nat.le_mul_of_pos_left _ (mem_Icc.mp hq).1).trans (by rwa [← mul_assoc]))
        simp [huv, h]

theorem sum_split_sides {R : Type*} [AddCommMonoid R] (Y q : ℕ) (hq : 0 < q)
    (F : ℕ → ℕ → ℕ → ℕ → R) :
    (∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, if q * u * v ≤ Y then
      ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, F a b (u / a) (v / b) else 0) =
    ∑ a ∈ Icc 1 Y, ∑ u ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y,
      if q * (a * u) * (b * v) ≤ Y then F a b u v else 0 := by
  let G (a u v : ℕ) := if q * (a * u) * v ≤ Y then
    ∑ b ∈ v.divisors, F a b u (v / b) else 0
  calc
    _ = ∑ U ∈ Icc 1 Y, ∑ a ∈ U.divisors, ∑ v ∈ Icc 1 Y, G a (U / a) v := by
      refine sum_congr rfl fun U _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hterm (a : ℕ) (ha : a ∈ U.divisors) :
          G a (U / a) v = if q * U * v ≤ Y then
            ∑ b ∈ v.divisors, F a b (U / a) (v / b) else 0 := by
        dsimp only [G]
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      rw [sum_congr rfl hterm]
      split_ifs <;> simp
    _ = ∑ a ∈ Icc 1 Y, ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, G a u v := by
      rw [sum_factor_pairs Y (fun a u => ∑ v ∈ Icc 1 Y, G a u v)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
      by_cases h : a * u ≤ Y
      · simp [h]
      · rw [if_neg h]
        symm
        refine sum_eq_zero fun v hv => ?_
        exact if_neg fun hv' => h (calc
          _ ≤ q * (a * u) := Nat.le_mul_of_pos_left _ hq
          _ ≤ q * (a * u) * v := Nat.le_mul_of_pos_right _ (mem_Icc.mp hv).1
          _ ≤ Y := hv')
    _ = _ := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun u hu => ?_
      let H (b v : ℕ) := if q * (a * u) * (b * v) ≤ Y then F a b u v else 0
      calc
        _ = ∑ V ∈ Icc 1 Y, ∑ b ∈ V.divisors, H b (V / b) := by
          refine sum_congr rfl fun V _ => ?_
          have hterm (b : ℕ) (hb : b ∈ V.divisors) :
              H b (V / b) = if q * (a * u) * V ≤ Y then F a b u (V / b) else 0 := by
            dsimp only [H]
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
          rw [sum_congr rfl hterm]
          by_cases h : q * (a * u) * V ≤ Y <;> simp [G, h]
        _ = _ := by
          rw [sum_factor_pairs Y H]
          refine sum_congr rfl fun b _ => sum_congr rfl fun v _ => ?_
          by_cases h : b * v ≤ Y
          · simp only [h, if_true, H]
          · have hpos : 0 < q * (a * u) :=
              Nat.mul_pos hq (Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hu).1)
            have hcap : ¬q * (a * u) * (b * v) ≤ Y :=
              fun h' => h ((Nat.le_mul_of_pos_left _ hpos).trans h')
            simp [H, h, hcap]

end

end Goldbach.DS6.Pieces
