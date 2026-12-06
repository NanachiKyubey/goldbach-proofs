import Goldbach.SieveRange2Defs

/-! Support and cardinality of the physical target set. -/

namespace Goldbach.SieveRange2Closing

open Finset
open scoped Classical

lemma targets_subset {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hA : sr2Targets X p A) :
    A ⊆ Icc X (Y X) :=
  hA.1.trans (filter_subset _ _)

lemma target_card_lower {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hA : sr2Targets X p A) :
    x X ^ p.a ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

lemma target_card_pos {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hX : 3 ≤ X)
    (hA : sr2Targets X p A) : 0 < m A :=
  (Real.rpow_pos_of_pos (SieveRangeClosing.x_pos hX) _).trans_le (target_card_lower hA)

lemma targets_support {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hA : sr2Targets X p A) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro j hj
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (targets_subset hA hn)
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((Y X : ℕ) : ℤ)
    exact_mod_cast hhi

lemma targets_support_nonneg {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hA : sr2Targets X p A) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

end Goldbach.SieveRange2Closing
