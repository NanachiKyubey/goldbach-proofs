import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Task2eb7Aux

open Finset

theorem count_class (a b r : ℕ) (hab : a ≤ b) :
    |((#{x ∈ Ioc a b | x ≡ r [MOD 30]} : ℕ) : ℝ) - ((b : ℝ) - a) / 30| ≤ 1 := by
  have hc := Nat.Ioc_filter_modEq_card a b (by norm_num : 0 < 30) r
  set c := #{x ∈ Ioc a b | x ≡ r [MOD 30]} with hcdef
  set u : ℚ := ((b : ℚ) - r) / ((30 : ℕ) : ℚ) with hu
  set v : ℚ := ((a : ℚ) - r) / ((30 : ℕ) : ℚ) with hv
  have huv : u - v = ((b : ℚ) - a) / 30 := by rw [hu, hv]; push_cast; ring
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  have hF0 : 0 ≤ ⌊u⌋ - ⌊v⌋ := by
    have : (⌊v⌋ : ℚ) < ⌊u⌋ + 1 := by linarith
    have : ⌊v⌋ < ⌊u⌋ + 1 := by exact_mod_cast this
    omega
  rw [max_eq_left hF0] at hc
  have hcq : (c : ℚ) = ((⌊u⌋ - ⌊v⌋ : ℤ) : ℚ) := by exact_mod_cast hc
  have hup : (c : ℚ) ≤ ((b : ℚ) - a) / 30 + 1 := by push_cast at hcq; linarith
  have hlo : ((b : ℚ) - a) / 30 - 1 ≤ (c : ℚ) := by push_cast at hcq; linarith
  have hup' : (c : ℝ) ≤ ((b : ℝ) - a) / 30 + 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr hup
    push_cast at this
    linarith
  have hlo' : ((b : ℝ) - a) / 30 - 1 ≤ (c : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hlo
    push_cast at this
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem fin_count : ∀ t < 30,
    ((range 30).filter (fun r => r.Coprime 30 ∧ ((t + 30 - r) % 30).Coprime 30)).card =
      (if 2 ∣ t then 1 else 0) * (if 3 ∣ t then 2 else 1) * (if 5 ∣ t then 4 else 3) := by
  decide

theorem fin_sum (t : ℕ) (ht : t < 30) :
    (∑ r ∈ range 30, (if r.Coprime 30 then (15 / 4 : ℝ) else 0) *
        (if ((t + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0)) =
      30 * ((if 2 ∣ t then (2 : ℝ) else 0) * (if 3 ∣ t then (3 / 2 : ℝ) else 3 / 4) *
        (if 5 ∣ t then (5 / 4 : ℝ) else 15 / 16)) := by
  have h1 : ∀ r ∈ range 30, (if r.Coprime 30 then (15 / 4 : ℝ) else 0) *
      (if ((t + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0) =
      if (r.Coprime 30 ∧ ((t + 30 - r) % 30).Coprime 30) then (225 / 16 : ℝ) else 0 := by
    intro r _
    split_ifs <;> simp_all <;> norm_num
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, fin_count t ht]
  by_cases h2 : 2 ∣ t <;> by_cases h3 : 3 ∣ t <;> by_cases h5 : 5 ∣ t <;> simp [h2, h3, h5] <;> norm_num

theorem cop_mod30 (k : ℕ) : k.Coprime 30 ↔ (k % 30).Coprime 30 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm k, Nat.gcd_rec]

theorem per_j (a b m : ℕ) (hab : a ≤ b) (hbm : b ≤ m) :
    (∑ x ∈ Ioc a b, (if x.Coprime 30 then (15 / 4 : ℝ) else 0) *
        (if (m - x).Coprime 30 then (15 / 4 : ℝ) else 0)) ≤
      (((b : ℝ) - a) + 30) * ((if 2 ∣ m then (2 : ℝ) else 0) * (if 3 ∣ m then (3 / 2 : ℝ) else 3 / 4) *
        (if 5 ∣ m then (5 / 4 : ℝ) else 15 / 16)) := by
  set t := m % 30 with ht
  have ht30 : t < 30 := Nat.mod_lt _ (by norm_num)
  have hL : ((if 2 ∣ m then (2 : ℝ) else 0) * (if 3 ∣ m then (3 / 2 : ℝ) else 3 / 4) *
      (if 5 ∣ m then (5 / 4 : ℝ) else 15 / 16)) =
      ((if 2 ∣ t then (2 : ℝ) else 0) * (if 3 ∣ t then (3 / 2 : ℝ) else 3 / 4) *
      (if 5 ∣ t then (5 / 4 : ℝ) else 15 / 16)) := by
    have e2 : (2 ∣ m ↔ 2 ∣ t) := by omega
    have e3 : (3 ∣ m ↔ 3 ∣ t) := by omega
    have e5 : (5 ∣ m ↔ 5 ∣ t) := by omega
    simp only [e2, e3, e5]
  rw [hL]
  set v : ℕ → ℝ := fun r => (if r.Coprime 30 then (15 / 4 : ℝ) else 0) *
      (if ((t + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0) with hv
  have hv0 : ∀ r, 0 ≤ v r := by
    intro r; simp only [hv]; split_ifs <;> norm_num
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ioc a b) (t := range 30) (g := fun x => x % 30)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  have hfib : ∀ r ∈ range 30, (∑ x ∈ Ioc a b with x % 30 = r,
      (if x.Coprime 30 then (15 / 4 : ℝ) else 0) * (if (m - x).Coprime 30 then (15 / 4 : ℝ) else 0)) ≤
      (((b : ℝ) - a) / 30 + 1) * v r := by
    intro r hr
    have hr30 : r < 30 := mem_range.mp hr
    rw [sum_congr rfl (g := fun _ => v r)]
    · rw [sum_const, nsmul_eq_mul]
      have hset : ({x ∈ Ioc a b | x % 30 = r} : Finset ℕ) = {x ∈ Ioc a b | x ≡ r [MOD 30]} := by
        apply Finset.filter_congr
        intro x _
        simp only [Nat.ModEq, Nat.mod_eq_of_lt hr30]
      rw [hset]
      have hc := count_class a b r hab
      rw [abs_le] at hc
      apply mul_le_mul_of_nonneg_right _ (hv0 r)
      linarith [hc.2]
    · intro x hx
      obtain ⟨hxI, hxr⟩ := mem_filter.mp hx
      have hxb := (mem_Ioc.mp hxI).2
      simp only [hv]
      have e1 : x.Coprime 30 ↔ r.Coprime 30 := by rw [cop_mod30, hxr]
      have e2 : (m - x).Coprime 30 ↔ ((t + 30 - r) % 30).Coprime 30 := by
        rw [cop_mod30]
        have : (m - x) % 30 = (t + 30 - r) % 30 := by omega
        rw [this]
      simp only [e1, e2]
  refine le_trans (sum_le_sum hfib) ?_
  rw [← mul_sum]
  have hfs := fin_sum t ht30
  simp only [hv]
  rw [hfs]
  have hL0 : 0 ≤ ((if 2 ∣ t then (2 : ℝ) else 0) * (if 3 ∣ t then (3 / 2 : ℝ) else 3 / 4) *
      (if 5 ∣ t then (5 / 4 : ℝ) else 15 / 16)) := by
    split_ifs <;> norm_num
  nlinarith

theorem L_le (m : ℕ) : ((if 2 ∣ m then (2 : ℝ) else 0) * (if 3 ∣ m then (3 / 2 : ℝ) else 3 / 4) *
    (if 5 ∣ m then (5 / 4 : ℝ) else 15 / 16)) ≤ 15 / 4 := by
  split_ifs <;> norm_num


end Task2eb7Aux

open Task2eb7Aux in
theorem Conjectures.Cuts.Task2eb733e84efac9fd45d26dd5 : (∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : Finset ℕ := {x4 ∈ Finset.range (x2 + (1 : ℕ)) | (3 : ℕ) * x4 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x4};       have x5 : ℕ → ℝ := fun (x5 : ℕ) => ((if (2 : ℕ) ∣ x5 then (2 : ℝ) else (0 : ℝ)) * if (3 : ℕ) ∣ x5 then (3 / 2 : ℝ) else (3 / 4 : ℝ)) * if (5 : ℕ) ∣ x5 then (5 / 4 : ℝ) else (15 / 16 : ℝ);       (∑ x6 ∈ x4, ∑ x7 ∈ Finset.range (3 : ℕ), (if x6.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (x2 + (2 : ℕ) * x7 - (2 : ℕ) - x6).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ↑x4.card * ∑ x6 ∈ Finset.range (3 : ℕ), x5 (x2 + (2 : ℕ) * x6 - (2 : ℕ)) + (500 : ℝ)) := by
  refine ⟨100, ?_⟩
  intro n hn
  dsimp only
  have hI : ({x ∈ Finset.range (n + 1) | 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x} : Finset ℕ) =
      Finset.Ioc ((n - 1) / 3) (2 * n / 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [hI, Nat.card_Ioc, Finset.sum_comm]
  have hab : (n - 1) / 3 ≤ 2 * n / 3 := by omega
  have hcast : (((2 * n / 3 - (n - 1) / 3 : ℕ)) : ℝ) = ((2 * n / 3 : ℕ) : ℝ) - ((n - 1) / 3 : ℕ) := by
    rw [Nat.cast_sub hab]
  rw [hcast]
  have hj : ∀ j ∈ Finset.range 3, (∑ x ∈ Finset.Ioc ((n - 1) / 3) (2 * n / 3),
      (if x.Coprime 30 then (15 / 4 : ℝ) else 0) *
        (if (n + 2 * j - 2 - x).Coprime 30 then (15 / 4 : ℝ) else 0)) ≤
      (((2 * n / 3 : ℕ) : ℝ) - ((n - 1) / 3 : ℕ)) *
        ((if 2 ∣ n + 2 * j - 2 then (2 : ℝ) else 0) * (if 3 ∣ n + 2 * j - 2 then (3 / 2 : ℝ) else 3 / 4) *
          (if 5 ∣ n + 2 * j - 2 then (5 / 4 : ℝ) else 15 / 16)) + 30 * (15 / 4) := by
    intro j _
    have h := per_j ((n - 1) / 3) (2 * n / 3) (n + 2 * j - 2) hab (by omega)
    have hL := L_le (n + 2 * j - 2)
    nlinarith
  refine le_trans (Finset.sum_le_sum hj) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum]
  norm_num
