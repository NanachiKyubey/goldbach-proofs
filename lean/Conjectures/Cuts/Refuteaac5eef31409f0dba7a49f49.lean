import Mathlib

/-!
Refutation of cut `L-goldbach-cut-14bcb4545c036633e9c459ef`.

The statement claims a threshold `x1` such that for all `x2 ≤ x3^2`, `x3 ≤ x2`, `x1 ≤ x2` the
count of Romanov-type odd numbers in `Ico x2 (x2 + x3/4)` is at least `13·x3/100`.

But the counted set is contained in the ODD elements of an interval of length `x3/4`, and an
interval of length `L` contains at most `L/2 + 1` odd numbers.  Hence the count is at most
`x3/8 + 1`, while the conclusion needs `13·x3 ≤ 100·count ≤ 100·(x3/8 + 1)`, i.e.
`13·x3 ≤ 12.5·x3 + 100`, which fails as soon as `x3 > 200`.  The hypotheses are compatible with
arbitrarily large `x3` (take `x2 = x3^2`), so the statement is false.
-/

namespace Refute14bcb4545c036633e9c459ef

/-- An interval of length `L` contains at most `L / 2 + 1` odd numbers. -/
lemma card_odd_Ico_le (a L : ℕ) :
    ((Finset.Ico a (a + L)).filter Odd).card ≤ L / 2 + 1 := by
  classical
  have hMaps : Set.MapsTo (fun x => (x - a) / 2)
      ↑((Finset.Ico a (a + L)).filter Odd) ↑(Finset.range (L / 2 + 1)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_coe, Finset.mem_range]
    change (x - a) / 2 < L / 2 + 1
    have h1 : 2 * ((x - a) / 2) ≤ x - a := Nat.mul_div_le (x - a) 2
    have h2 : x - a < L := by omega
    omega
  have hInj : Set.InjOn (fun x => (x - a) / 2)
      ↑((Finset.Ico a (a + L)).filter Odd) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    obtain ⟨ix, hix⟩ := hx.2
    obtain ⟨iy, hiy⟩ := hy.2
    change (x - a) / 2 = (y - a) / 2 at hxy
    have hxa : x - a = 2 * ((x - a) / 2) + (x - a) % 2 := (Nat.div_add_mod (x - a) 2).symm
    have hya : y - a = 2 * ((y - a) / 2) + (y - a) % 2 := (Nat.div_add_mod (y - a) 2).symm
    have hrx : (x - a) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hry : (y - a) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega
  have hcard := Finset.card_le_card_of_injOn (f := fun x => (x - a) / 2) hMaps hInj
  simpa using hcard

theorem not_statement :
    ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 →
      (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico x2 (x2 + x3 / (4 : ℕ)) | Odd x7 ∧
        (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  rintro ⟨x1, h⟩
  set m := x1 + 26
  set x3 := 8 * m
  set x2 := x3 ^ 2
  have hm : 26 ≤ m := by omega
  have hx3 : 1 ≤ x3 := by omega
  have hle : x3 ≤ x2 := by
    have : x3 ^ 1 ≤ x3 ^ 2 := Nat.pow_le_pow_right hx3 (by omega)
    simpa using this
  have h1 : x1 ≤ x2 := by omega
  have h2 : x2 ≤ x3 ^ (2 : ℕ) := le_rfl
  have hmain := h x2 x3 h1 h2 hle
  have hsub :
      {x7 ∈ Finset.Ico x2 (x2 + x3 / (4 : ℕ)) | Odd x7 ∧
          (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
            Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card} ⊆
        (Finset.Ico x2 (x2 + x3 / (4 : ℕ))).filter Odd := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := card_odd_Ico_le x2 (x3 / 4)
  omega

end Refute14bcb4545c036633e9c459ef

open Refute14bcb4545c036633e9c459ef in
theorem Conjectures.Cuts.Refuteaac5eef31409f0dba7a49f49 : ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico x2 (x2 + x3 / (4 : ℕ)) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  first
  | exact Refute14bcb4545c036633e9c459ef.not_statement
  | exact Refute14bcb4545c036633e9c459ef.card_odd_Ico_le
