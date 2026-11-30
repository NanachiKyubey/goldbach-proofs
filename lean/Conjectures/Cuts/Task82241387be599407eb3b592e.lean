import Mathlib

open Finset

theorem Conjectures.Cuts.Task82241387be599407eb3b592e : (∀ (x1 : ℕ), {x2 ∈ Finset.range (x1 + (1 : ℕ)) | IsPrimePow x2 ∧ IsPrimePow (x1 - x2) ∧ ¬(Nat.Prime x2 ∧ Nat.Prime (x1 - x2))}.card ≤ (2 : ℕ) * x1.sqrt * Nat.log (2 : ℕ) x1) := by
  classical
  intro n
  let box := (Icc 1 n.sqrt) ×ˢ (Icc 1 (Nat.log 2 n))
  let powers := box.image (fun z : ℕ × ℕ => z.1 ^ z.2)
  have cover (k : ℕ) (hk : k ≤ n) (hpow : IsPrimePow k) (hnp : ¬ k.Prime) : k ∈ powers := by
    obtain ⟨a, hal, ha, p, _, he, hp⟩ := (isPrimePow_nat_iff_bounded_log k).mp hpow
    have ha2 : 2 ≤ a := by
      by_contra! h
      have ha1 : a = 1 := by omega
      simp [ha1] at he
      exact hnp (he ▸ hp)
    have hsq : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos ha2).trans (he.symm.le.trans hk)
    exact mem_image.mpr ⟨(p,a), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr hsq⟩,
       mem_Icc.mpr ⟨by omega, hal.trans (Nat.log_mono_right hk)⟩⟩, he.symm⟩
  have bound : powers.card ≤ n.sqrt * Nat.log 2 n := by
    calc
      powers.card ≤ box.card := card_image_le
      _ = _ := by simp [box]
  calc
    _ ≤ (powers ∪ powers.image (fun k => n - k)).card := by
      apply card_le_card
      intro k hk
      obtain ⟨hr, hkpow, hrest, hbad⟩ := mem_filter.mp hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hr)
      by_cases hprime : k.Prime
      · apply mem_union_right
        exact mem_image.mpr ⟨n-k, cover _ (Nat.sub_le _ _) hrest (fun hp => hbad ⟨hprime,hp⟩),
          by omega⟩
      · exact mem_union_left _ (cover k hkn hkpow hprime)
    _ ≤ powers.card + (powers.image (fun k => n - k)).card := card_union_le _ _
    _ ≤ n.sqrt * Nat.log 2 n + n.sqrt * Nat.log 2 n := add_le_add bound (card_image_le.trans bound)
    _ = _ := by ring
