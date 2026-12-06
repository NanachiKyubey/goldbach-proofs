import Goldbach.DoubleSieve6PiecesFrozenBox

/-! The dyadic partition of the dilated short atom and of the two divided sides. -/

namespace Goldbach.DS6.Pieces

open Finset
open DS5Plan (dyad)
open DS5Pieces (undilatedDyad mem_undilatedDyad)
open scoped Classical

noncomputable section

private theorem dyad_nat {X D n : ℕ} :
    n ∈ dyad X D ↔ n ∈ Icc 1 (Y X) ∧ n ∈ J_N D := by
  simp only [dyad, mem_filter, J_N, mem_Ico]
  norm_cast

private theorem sum_dilated_dyads {R : Type*} [AddCommMonoid R] (X : ℕ) {l : ℕ}
    (hl : 0 < l) (F : ℕ → R) (hF : ∀ n, l * n ∉ Icc 1 (Y X) → F n = 0) :
    (∑ q ∈ Icc 1 (Y X), F q) =
      ∑ D ∈ srSides X, ∑ q ∈ undilatedDyad X l D, F q := by
  calc
    _ = ∑ q ∈ Icc 1 (Y X), ∑ D ∈ srSides X,
        if q ∈ undilatedDyad X l D then F q else 0 := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : l * q ∈ Icc 1 (Y X)
      · obtain ⟨D, hD, hmem, huniq⟩ := SieveRangePieces.dyadic_mem hq
        have hu : q ∈ undilatedDyad X l D := (mem_undilatedDyad hl).mpr (dyad_nat.mpr ⟨hq, hmem⟩)
        symm
        rw [sum_eq_single_of_mem D hD, if_pos hu]
        intro D' hD' hne
        exact if_neg fun hm => hne (huniq D' hD' ((dyad_nat.mp ((mem_undilatedDyad hl).mp hm)).2))
      · simp [hF q hq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext q
      refine ⟨fun h => (mem_filter.mp h).2, fun hu => mem_filter.mpr ⟨?_, hu⟩⟩
      have h := mem_Icc.mp (dyad_nat.mp ((mem_undilatedDyad hl).mp hu)).1
      have hq0 : 0 < q := Nat.pos_of_ne_zero (fun he => by simp [he] at h)
      exact mem_Icc.mpr ⟨hq0, (Nat.le_mul_of_pos_left _ hl).trans h.2⟩

private theorem sum_dyads {R : Type*} [AddCommMonoid R] (X : ℕ) (F : ℕ → R)
    (hF : ∀ n, n ∉ Icc 1 (Y X) → F n = 0) :
    (∑ n ∈ Icc 1 (Y X), F n) = ∑ D ∈ srSides X, ∑ n ∈ dyad X D, F n := by
  have he (D : ℕ) : undilatedDyad X 1 D = dyad X D := by
    ext n
    rw [mem_undilatedDyad Nat.one_pos, one_mul]
  simpa only [one_mul, he] using
    sum_dilated_dyads X Nat.one_pos F (fun n h => hF n (by simpa only [one_mul] using h))

theorem sum_dyadic_triples (X : ℕ) {l : ℕ} (hl : 0 < l) (F : ℕ → ℕ → ℕ → ℂ)
    (hs : ∀ q u v, F q u v ≠ 0 →
      l * q ∈ Icc 1 (Y X) ∧ u ∈ Icc 1 (Y X) ∧ v ∈ Icc 1 (Y X)) :
    (∑ q ∈ Icc 1 (Y X), ∑ u ∈ Icc 1 (Y X), ∑ v ∈ Icc 1 (Y X), F q u v) =
      ∑ Q ∈ srSides X, ∑ U ∈ srSides X, ∑ V ∈ srSides X,
        ∑ q ∈ undilatedDyad X l Q, ∑ u ∈ dyad X U, ∑ v ∈ dyad X V, F q u v := by
  rw [sum_dilated_dyads X hl (fun q => ∑ u ∈ Icc 1 (Y X), ∑ v ∈ Icc 1 (Y X), F q u v)
    (fun q hq => sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
      not_not.mp (fun h => hq (hs q u v h).1))]
  calc
    _ = ∑ Q ∈ srSides X, ∑ q ∈ undilatedDyad X l Q,
        ∑ U ∈ srSides X, ∑ u ∈ dyad X U, ∑ V ∈ srSides X, ∑ v ∈ dyad X V, F q u v := by
      refine sum_congr rfl fun Q _ => sum_congr rfl fun q _ => ?_
      rw [sum_dyads X (fun u => ∑ v ∈ Icc 1 (Y X), F q u v)
        (fun u hu => sum_eq_zero fun v _ => not_not.mp fun h => hu (hs q u v h).2.1)]
      refine sum_congr rfl fun U _ => sum_congr rfl fun u _ => ?_
      exact sum_dyads X (F q u) (fun v hv => not_not.mp fun h => hv (hs q u v h).2.2)
    _ = _ := by
      refine sum_congr rfl fun Q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun U _ => ?_
      calc
        _ = ∑ q ∈ undilatedDyad X l Q, ∑ V ∈ srSides X,
            ∑ u ∈ dyad X U, ∑ v ∈ dyad X V, F q u v := by
          exact sum_congr rfl fun q _ => sum_comm
        _ = _ := sum_comm

end

end Goldbach.DS6.Pieces
