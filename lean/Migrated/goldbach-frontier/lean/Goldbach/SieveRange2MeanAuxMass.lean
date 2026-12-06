import Goldbach.SieveRange2MeanAuxSigns

/-! Exact reindexing of the marked cofactor sum. -/

namespace Goldbach.SieveRange2Mean

open Finset
open scoped Classical

noncomputable section

private lemma cofactor_interval (X q : ℕ) :
    sr2Interval (x X / (q : ℝ)) (1 / 4) (1 / 2) = Ioc (X / 4 / q) (X / 2 / q) := by
  have hfloor (d : ℕ) : ⌊(1 / (d : ℝ)) * (x X / (q : ℝ))⌋₊ = X / d / q := by
    rw [show (1 / (d : ℝ)) * (x X / (q : ℝ)) = (x X / (d : ℝ)) / (q : ℝ) by ring,
      Nat.floor_div_natCast, x, Nat.floor_div_eq_div]
  simpa only [sr2Interval, Nat.cast_ofNat] using congrArg₂ Ioc (hfloor 4) (hfloor 2)

private lemma marked_sum_eq (X : ℕ) (t : ℝ) :
    (∑ n ∈ srI X, ∑ q ∈ sr2Marks X t n, srPhi (sr2Z X t) (n / q)) =
      ∑ q ∈ sr2Band X t, sr2RoughCount X t (x X / (q : ℝ)) (1 / 4) (1 / 2) := by
  calc
    _ = ∑ n ∈ srI X, ∑ q ∈ sr2Band X t, if q ∣ n then srPhi (sr2Z X t) (n / q) else 0 := by
      apply sum_congr rfl
      intro n hn
      have hn₀ : n ≠ 0 := (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1).ne'
      rw [← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext q
      rw [mem_marks_iff hn₀, mem_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      have hp := (mem_filter.mp hq).2
      rw [← sum_filter, sr2RoughCount, cofactor_interval]
      refine sum_nbij' (fun n => n / q) (fun k => q * k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        apply (SieveRangePieces.mem_prod_I hp.pos).mp
        rwa [Nat.mul_div_cancel' hdiv]
      · intro k hk
        exact mem_filter.mpr ⟨(SieveRangePieces.mem_prod_I hp.pos).mpr hk, dvd_mul_right _ _⟩
      · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun k _ => Nat.mul_div_cancel_left k hp.pos

private lemma mass_eq (X : ℕ) (t : ℝ) :
    sr2Mass X t = Real.log (x X) * (sr2RoughCount X t (x X) (1 / 4) (1 / 2) -
      ∑ q ∈ sr2Band X t, sr2RoughCount X t (x X / (q : ℝ)) (1 / 4) (1 / 2)) := by
  have hI : sr2Interval (x X) (1 / 4) (1 / 2) = srI X := by
    simpa only [Nat.cast_one, div_one, Nat.div_one, srI] using cofactor_interval X 1
  rw [sr2Mass, ← marked_sum_eq, sr2RoughCount, hI, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun n hn => if_pos hn

def sliceMean (X : ℕ) (t y : ℝ) : ℝ :=
  Real.log (x X) * sr2RoughCount X t y (1 / 4) (1 / 2) / (y / 4)

lemma mass_div_eq {X : ℕ} (hX : 0 < X) (t : ℝ) :
    sr2Mass X t / (x X / 4) = sliceMean X t (x X) -
      ∑ q ∈ sr2Band X t, sliceMean X t (x X / (q : ℝ)) / (q : ℝ) := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  unfold sliceMean
  rw [mass_eq, mul_sub, sub_div, mul_sum, sum_div]
  congr 1
  apply sum_congr rfl
  intro q hq
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp hq).2.ne_zero
  field_simp [hx.ne', hq₀]

end
end Goldbach.SieveRange2Mean
