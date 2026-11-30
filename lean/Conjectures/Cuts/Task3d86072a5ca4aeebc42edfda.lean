import Mathlib

open scoped BigOperators

namespace RowPatternBound

theorem rectangle (m n : ℕ) (M : Fin m → Fin n → ℝ)
    (hm : 0 < m) (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (v = 0 ∨ v = 1) ∧ (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
      m * n ≤ 2 * (Set.range M).ncard * (A.card * B.card) := by
  classical
  let D := Finset.univ.image M
  have hD : (D : Set (Fin n → ℝ)) = Set.range M := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hcardD : D.card = (Set.range M).ncard := by
    rw [← Set.ncard_coe_finset, hD]
  have hne : D.Nonempty := by
    exact ⟨M ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨d, hd, hmax⟩ := D.exists_max_image
    (fun row => (Finset.univ.filter (fun i => M i = row)).card) hne
  let A := Finset.univ.filter (fun i => M i = d)
  have hA : m ≤ D.card * A.card := by
    calc
      m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = ∑ row ∈ D, (Finset.univ.filter (fun i => M i = row)).card :=
        by
          apply Finset.card_eq_sum_card_fiberwise
          intro i _hi
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      _ ≤ ∑ _row ∈ D, A.card := Finset.sum_le_sum hmax
      _ = D.card * A.card := by simp
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hd
  have hdBool : ∀ j, d j = 0 ∨ d j = 1 := by
    intro j
    rw [← hi₀]
    exact hb i₀ j
  let B₀ := Finset.univ.filter (fun j => d j = 0)
  let B₁ := Finset.univ.filter (fun j => d j ≠ 0)
  have hsum : B₀.card + B₁.card = n := by
    simpa [B₀, B₁] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin n => d j = 0))
  have hsame : ∀ i ∈ A, M i = d := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have harea (B : Finset (Fin n)) (hB : n ≤ 2 * B.card) :
      m * n ≤ 2 * (Set.range M).ncard * (A.card * B.card) := by
    calc
      m * n ≤ (D.card * A.card) * (2 * B.card) := Nat.mul_le_mul hA hB
      _ = 2 * (Set.range M).ncard * (A.card * B.card) := by rw [hcardD]; ring
  by_cases hz : n ≤ 2 * B₀.card
  · refine ⟨A, B₀, 0, Or.inl rfl, ?_, harea B₀ hz⟩
    intro i hi j hj
    rw [hsame i hi]
    exact (Finset.mem_filter.mp hj).2
  · refine ⟨A, B₁, 1, Or.inr rfl, ?_, harea B₁ (by omega)⟩
    intro i hi j hj
    rw [hsame i hi]
    exact (hdBool j).resolve_left (Finset.mem_filter.mp hj).2

theorem scale (r : ℝ) (hr : 1 ≤ r) :
    2 * r ^ 2 ≤ Real.rpow 2 (16 * Real.rpow r (49999 / 100000 : ℝ)) := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let t := Real.rpow r (49999 / 100000 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hr (by norm_num)
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hlogt := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hrpos (49999 / 100000 : ℝ))
  rw [Real.log_rpow hrpos] at hlogt
  have hlog : Real.log r ≤ 4 * (t - 1) := by
    dsimp [t]
    nlinarith
  have htwoLo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwoHi : Real.log 2 ≤ (1 : ℝ) := by linarith [Real.log_two_lt_d9]
  apply (Real.log_le_log_iff (by positivity)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hrpos.ne'),
    Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  change Real.log 2 + (2 : ℝ) * Real.log r ≤ (16 * t) * Real.log 2
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr htwoLo)]

end RowPatternBound

theorem Conjectures.Cuts.Task3d86072a5ca4aeebc42edfda : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (Set.range x4).ncard ≤ x4.rank ^ (2 : ℕ) → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  refine ⟨16, by norm_num, ?_⟩
  intro m n M hm hn hb hr hq
  obtain ⟨A, B, v, hv, hmono, harea⟩ := RowPatternBound.rectangle m n M hm hb
  have hempty : ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact not_not.mpr (hmono ij.1 hi ij.2 hj)
  refine ⟨A, B, v, hv, by simp [hempty], ?_⟩
  have hbound : m * n ≤ 2 * M.rank ^ 2 * (A.card * B.card) :=
    harea.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq))
  have hboundR : (m : ℝ) * n ≤ 2 * (M.rank : ℝ) ^ 2 * ((A.card : ℝ) * B.card) := by
    exact_mod_cast hbound
  calc
    (m : ℝ) * n ≤ 2 * (M.rank : ℝ) ^ 2 * ((A.card : ℝ) * B.card) := hboundR
    _ ≤ Real.rpow 2 (16 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) *
        ((A.card : ℝ) * B.card) :=
      mul_le_mul_of_nonneg_right
        (RowPatternBound.scale (M.rank : ℝ) (by exact_mod_cast hr)) (by positivity)
    _ = (A.card : ℝ) * B.card *
        Real.rpow 2 (16 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) := by ring
