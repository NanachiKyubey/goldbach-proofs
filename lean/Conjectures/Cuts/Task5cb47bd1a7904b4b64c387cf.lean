import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt

theorem Conjectures.Cuts.Task5cb47bd1a7904b4b64c387cf : (∀ (x1 : ℕ), {x2 ∈ Finset.range (x1 + (1 : ℕ)) | IsPrimePow x2 ∧ ¬Nat.Prime x2}.card ≤ (x1.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) (x1 + (1 : ℕ)) + (1 : ℕ))) := by
  intro n
  let pairs := (Finset.range (n.sqrt + 1)).product (Finset.range (Nat.log 2 (n + 1) + 1))
  let value (a : ℕ × ℕ) := a.1 ^ a.2
  have covered : ((Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬m.Prime)) ⊆
      pairs.image value := by
    intro m hm
    obtain ⟨hRange, hPower, hNotPrime⟩ := Finset.mem_filter.mp hm
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hRange)
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m).mp hPower
    have hk_two : 2 ≤ k := by
      by_contra! hk_small
      have hk_one : k = 1 := by omega
      exact hNotPrime (by simpa [← hpk, hk_one] using hp)
    have hpk_le : p ^ k ≤ n := by simpa only [hpk] using hm_le
    have hp_sq : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos hk_two).trans hpk_le
    have hp_le : p ≤ n.sqrt := Nat.le_sqrt'.mpr hp_sq
    have hTwoPower : 2 ^ k ≤ n + 1 := calc
      2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le _
      _ = m := hpk
      _ ≤ n + 1 := hm_le.trans (Nat.le_succ _)
    have hk_le : k ≤ Nat.log 2 (n + 1) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.succ_ne_zero n)).mpr hTwoPower
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)⟩, hpk⟩
  calc
    _ ≤ (pairs.image value).card := Finset.card_le_card covered
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]
