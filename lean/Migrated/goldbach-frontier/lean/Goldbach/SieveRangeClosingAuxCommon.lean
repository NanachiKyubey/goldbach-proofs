import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingGapAuxPrime

/-! Parameter bounds and support facts for the closing argument. -/

namespace Goldbach.SieveRangeClosing

open Finset
open scoped Classical

lemma x_pos {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

lemma one_le_x {X : ℕ} (hX : 3 ≤ X) : 1 ≤ x X :=
  Nat.one_le_cast.mpr (by omega)

lemma L_pos (X : ℕ) : 0 < L X :=
  zero_lt_one.trans_le (PowerSavingGap.one_le_L X)

lemma r_pos (p : SRParams) : 0 < srR p :=
  div_pos (sub_pos.mpr p.t_lt_a) (by norm_num)

lemma lambda_pos (p : SRParams) : 0 < srLambda p :=
  div_pos (r_pos p) (by norm_num)

lemma eps_pos (p : SRParams) : 0 < srEps p :=
  div_pos (lambda_pos p) (by norm_num)

lemma targets_subset {X : ℕ} {p : SRParams} {A : Finset ℕ} (hA : srTargets X p A) :
    A ⊆ Icc X (Y X) :=
  hA.1.trans (filter_subset _ _)

lemma target_card_lower {X : ℕ} {p : SRParams} {A : Finset ℕ} (hA : srTargets X p A) :
    x X ^ p.a ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

lemma target_card_pos {X : ℕ} {p : SRParams} {A : Finset ℕ} (hX : 3 ≤ X)
    (hA : srTargets X p A) : 0 < m A :=
  (Real.rpow_pos_of_pos (x_pos hX) _).trans_le (target_card_lower hA)

lemma targets_support {X : ℕ} {p : SRParams} {A : Finset ℕ} (hA : srTargets X p A) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro j hj
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (targets_subset hA hn)
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((Y X : ℕ) : ℤ)
    exact_mod_cast hhi

lemma targets_support_nonneg {X : ℕ} {p : SRParams} {A : Finset ℕ} (hA : srTargets X p A) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

lemma usable_subset_grid (X : ℕ) (p : SRParams) (A : Finset ℕ) :
    srUsable X p A ⊆ grid (P X) :=
  (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))

end Goldbach.SieveRangeClosing
