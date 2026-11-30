import Mathlib
import Conjectures.Cuts.Taskafead159beeb1193cbaf92f1

open Filter

theorem Conjectures.Cuts.Task54cdc1bbd01fb099df4eaecf : (let x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card = (0 : ℕ); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, ∀ (x6 : ℕ), x4 ≤ x6 → x6 ≤ (8 : ℕ) * x4 → (↑(Finset.filter x1 (Finset.Ico (x6 * x4) ((x6 + (1 : ℕ)) * x4))).card : ℝ) ≤ (↑x4 : ℝ) ^ ((1 : ℝ) - x2)) := by
  classical
  have windowBound := @Conjectures.Cuts.Taskafead159beeb1193cbaf92f1
  dsimp only at windowBound ⊢
  obtain ⟨δ, hδ0, hδ1, T, hBound⟩ := @windowBound inferInstance
  have hGrowth : Tendsto (fun H : ℕ => (H : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨U, hLarge⟩ := eventually_atTop.1 (hGrowth.eventually_ge_atTop (3 / 2 : ℝ))
  refine ⟨δ / 2, by positivity, by linarith, max T (max U 3), ?_⟩
  intro H hH k hk hkUpper
  have hH3 : 3 ≤ H := by omega
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hLength : 3 * H ≤ k * H := Nat.mul_le_mul_right H (hH3.trans hk)
  have hWindowSq : k * H ≤ (3 * H) ^ 2 := calc
    k * H ≤ (8 * H) * H := Nat.mul_le_mul_right H hkUpper
    _ ≤ (3 * H) ^ 2 := by nlinarith
  have hWindow := hBound (k * H) (by omega) (3 * H) hWindowSq hLength
  let source := (Finset.Ico (k * H) ((k + 1) * H)).filter fun n =>
    n % 6 = 4 ∧ {p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - p)}.card = 0
  let enlarged := (Finset.Icc (k * H) (k * H + 3 * H)).filter fun n =>
    n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  have hSubset : source ⊆ enlarged := by
    intro n hn
    obtain ⟨hnIco, hnMod, hnZero⟩ := Finset.mem_filter.mp hn
    have ⟨hnLo, hnHi⟩ := Finset.mem_Ico.mp hnIco
    rw [Nat.add_mul, one_mul] at hnHi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnLo, by omega⟩, hnMod, ?_⟩
    rintro ⟨p, q, hp, hq, hpq⟩
    have hsub : n - p = q := by omega
    have hpMem : p ∈ {p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - p)} :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, by simpa [hsub] using hq⟩
    exact Finset.ne_empty_of_mem hpMem (Finset.card_eq_zero.mp hnZero)
  have hThree : (3 : ℝ) ^ ((1 : ℝ) - δ) ≤ 3 := calc
    (3 : ℝ) ^ ((1 : ℝ) - δ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 3 := Real.rpow_one 3
  have hHpow : 0 ≤ (H : ℝ) ^ ((1 : ℝ) - δ) := Real.rpow_nonneg hHpos.le _
  change (source.card : ℝ) ≤ _
  calc
    (source.card : ℝ) ≤ (enlarged.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSubset
    _ ≤ (1 / 2 : ℝ) * ((3 * H : ℕ) : ℝ) ^ ((1 : ℝ) - δ) := hWindow
    _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) - δ) * (H : ℝ) ^ ((1 : ℝ) - δ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hHpos.le]
    _ ≤ (3 / 2 : ℝ) * (H : ℝ) ^ ((1 : ℝ) - δ) := by
      linarith only [mul_le_mul_of_nonneg_right hThree hHpow]
    _ ≤ (H : ℝ) ^ (δ / 2) * (H : ℝ) ^ ((1 : ℝ) - δ) :=
      mul_le_mul_of_nonneg_right (hLarge H (by omega)) hHpow
    _ = (H : ℝ) ^ ((1 : ℝ) - δ / 2) := by
      rw [← Real.rpow_add hHpos]
      congr 1
      ring
