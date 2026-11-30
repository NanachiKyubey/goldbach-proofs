import Mathlib

open Finset

private def digitBlock (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.Ico (b ^ k) (b ^ (k + 1))).filter
    (fun n => (b.digits n).all (fun d => decide (d ∈ D)))

private theorem block_membership {b : ℕ} {D : Finset ℕ} {k n : ℕ} :
    n ∈ digitBlock b D k ↔ b ^ k ≤ n ∧ n < b ^ (k + 1) ∧
      ∀ d ∈ b.digits n, d ∈ D := by
  simp [digitBlock, and_assoc]

private theorem initial_block {b : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.range b) : digitBlock b D 0 = D.erase 0 := by
  ext n
  rw [block_membership, Finset.mem_erase]
  simp only [pow_zero, zero_add, pow_one]
  constructor
  · rintro ⟨hpos, hlt, hd⟩
    have hne : n ≠ 0 := by omega
    exact ⟨hne, hd n (by simp [Nat.digits_of_lt b n hne hlt])⟩
  · rintro ⟨hne, hmem⟩
    have hlt := Finset.mem_range.mp (hD hmem)
    refine ⟨by omega, hlt, ?_⟩
    simpa [Nat.digits_of_lt b n hne hlt] using hmem

private theorem block_step {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ Finset.range b) (k : ℕ) :
    (digitBlock b D (k + 1)).card = (digitBlock b D k).card * D.card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_bij' (fun z _ => z.2 + b * z.1) (fun n _ => (n / b, n % b))
  · rintro ⟨m, a⟩ hz
    obtain ⟨hm, ha⟩ := Finset.mem_product.mp hz
    obtain ⟨hlo, hhi, hall⟩ := block_membership.mp hm
    have ha' := Finset.mem_range.mp (hD ha)
    have hmpos : 0 < m := (pow_pos (by omega : 0 < b) k).trans_le hlo
    apply block_membership.mpr
    have low := Nat.mul_le_mul_left b hlo
    have high := Nat.mul_le_mul_left b (show m + 1 ≤ b ^ (k + 1) by omega)
    refine ⟨?_, ?_, ?_⟩
    · calc
        b ^ (k + 1) = b * b ^ k := pow_succ' b k
        _ ≤ b * m := low
        _ ≤ a + b * m := by omega
    · change a + b * m < b ^ ((k + 1) + 1)
      rw [pow_succ' b (k + 1)]
      rw [Nat.mul_add, Nat.mul_one] at high
      omega
    · rw [Nat.digits_add b (by omega) a m ha' (Or.inr hmpos.ne')]
      simpa using And.intro ha hall
  · intro n hn
    obtain ⟨hlo, hhi, hall⟩ := block_membership.mp hn
    have hnpos : 0 < n := (pow_pos (by omega : 0 < b) (k + 1)).trans_le hlo
    rw [Nat.digits_of_two_le_of_pos hb hnpos] at hall
    have hrem := hall (n % b) List.mem_cons_self
    refine Finset.mem_product.mpr ⟨block_membership.mpr ⟨?_, ?_, ?_⟩, hrem⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [pow_succ] using hlo)
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [pow_succ b (k + 1)] using hhi)
    · exact fun d hd => hall d (List.mem_cons_of_mem _ hd)
  · rintro ⟨m, a⟩ hz
    have ha := Finset.mem_range.mp (hD (Finset.mem_product.mp hz).2)
    simp [Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt ha,
      Nat.mod_eq_of_lt ha, show 0 < b by omega]
  · intro n _
    exact Nat.mod_add_div n b

theorem Conjectures.Cuts.Task8b7914fda3576b5d83934765 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∀ (x6 : ℕ), {x7 ∈ Finset.Ico (x1 ^ x6) (x1 ^ (x6 + (1 : ℕ))) | ((x1.digits x7).all fun (x8 : ℕ) => Decidable.decide (x8 ∈ x3)) = Bool.true}.card = (x3.erase (0 : ℕ)).card * x3.card ^ x6) := by
  intro b hb D hD _ k
  change (digitBlock b D k).card = _
  induction k with
  | zero => simp [initial_block hD]
  | succ k ih => rw [block_step hb hD, ih, pow_succ, Nat.mul_assoc]
