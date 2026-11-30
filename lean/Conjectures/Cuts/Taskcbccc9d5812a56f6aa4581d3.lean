import Mathlib

open scoped BigOperators

namespace DyadicMass

theorem cover (k : ℕ) (T x : ℝ)
    (hlo : T / (2 : ℝ) ^ (k + 1) < x) (hhi : x ≤ T) :
    ∃ j ∈ Finset.range (k + 1),
      T / (2 : ℝ) ^ (j + 1) < x ∧ x ≤ T / (2 : ℝ) ^ j := by
  induction k with
  | zero =>
    exact ⟨0, by simp, by simpa using hlo, by simpa using hhi⟩
  | succ k ih =>
    by_cases hx : T / (2 : ℝ) ^ (k + 1) < x
    · obtain ⟨j, hj, hlow, hupp⟩ := ih hx
      exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hlow, hupp⟩
    · exact ⟨k + 1, by simp, hlo, le_of_not_gt hx⟩

theorem half_step (T : ℝ) (j : ℕ) :
    T / (2 : ℝ) ^ j = 2 * (T / (2 : ℝ) ^ (j + 1)) := by
  rw [pow_succ]
  field_simp

end DyadicMass

theorem Conjectures.Cuts.Taskcbccc9d5812a56f6aa4581d3 : (∀ (x1 x2 : ℕ), (1 : ℕ) ≤ x1 → (0 : ℕ) < x2 → x2 ≤ (2 : ℕ) ^ x1 → ∀ (x6 : Fin x2 → ℕ), (∀ (x7 : Fin x2), (0 : ℕ) < x6 x7) → ∃ (x8 : Finset (Fin x2)), x8.Nonempty ∧ ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ (∀ x10 ∈ x8, x9 < ↑(x6 x10) ∧ ↑(x6 x10) ≤ (2 : ℝ) * x9) ∧ ∑ x10 : Fin x2, ↑(x6 x10) ≤ (2 : ℝ) * (↑x1 + (1 : ℝ)) * ∑ x10 ∈ x8, ↑(x6 x10)) := by
  classical
  intro R q _hR hq hsize w hw
  let wr : Fin q → ℝ := fun i => w i
  have hpos : ∀ i, 0 < wr i := fun i => by dsimp [wr]; exact_mod_cast hw i
  have hnonneg : ∀ i, 0 ≤ wr i := fun i => (hpos i).le
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image wr hne
  let T := wr imax
  have hT : 0 < T := hpos imax
  have hmax' : ∀ i, wr i ≤ T := fun i => hmax i (Finset.mem_univ _)
  let a : ℝ := T / (2 : ℝ) ^ (R + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  let S : ℕ → Finset (Fin q) := fun j => Finset.univ.filter
    (fun i => T / (2 : ℝ) ^ (j + 1) < wr i ∧ wr i ≤ T / (2 : ℝ) ^ j)
  let mass : ℕ → ℝ := fun j => ∑ i ∈ S j, wr i
  have hpoint (i : Fin q) :
      wr i ≤ a + ∑ j ∈ Finset.range (R + 1), if i ∈ S j then wr i else 0 := by
    by_cases hi : wr i ≤ a
    · exact hi.trans (le_add_of_nonneg_right (Finset.sum_nonneg
        (fun j _hj => by split_ifs <;> positivity)))
    · obtain ⟨j, hj, hlo, hhi⟩ := DyadicMass.cover R T (wr i) (lt_of_not_ge hi) (hmax' i)
      have hij : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
      have hsingle : wr i ≤ ∑ j ∈ Finset.range (R + 1), if i ∈ S j then wr i else 0 := by
        have hh := Finset.single_le_sum
          (f := fun j => if i ∈ S j then wr i else 0)
          (s := Finset.range (R + 1))
          (fun j _hj => by split_ifs <;> positivity) hj
        simpa only [ite_eq_left hij] using hh
      exact hsingle.trans (le_add_of_nonneg_left ha.le)
  have hmass (j : ℕ) : (∑ i : Fin q, if i ∈ S j then wr i else 0) = mass j := by
    simp [mass]
  have hcover : (∑ i : Fin q, wr i) ≤ (q : ℝ) * a +
      ∑ j ∈ Finset.range (R + 1), mass j := by
    calc
      (∑ i : Fin q, wr i) ≤ ∑ i : Fin q,
          (a + ∑ j ∈ Finset.range (R + 1), if i ∈ S j then wr i else 0) :=
        Finset.sum_le_sum (fun i _hi => hpoint i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_comm]
        simp only [hmass]
  have hsizeR : (q : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast hsize
  have htail : (q : ℝ) * a ≤ T / 2 := by
    calc
      (q : ℝ) * a ≤ (2 : ℝ) ^ R * a := mul_le_mul_of_nonneg_right hsizeR ha.le
      _ = T / 2 := by dsimp [a]; rw [pow_succ]; field_simp
  have hTsum : T ≤ ∑ i : Fin q, wr i :=
    Finset.single_le_sum (fun i _hi => hnonneg i) (Finset.mem_univ imax)
  have hsumpos : 0 < ∑ i : Fin q, wr i := hT.trans_le hTsum
  have htwice : (∑ i : Fin q, wr i) ≤ 2 * ∑ j ∈ Finset.range (R + 1), mass j := by
    linarith
  obtain ⟨j, hj, hjmax⟩ := (Finset.range (R + 1)).exists_max_image mass
    ⟨0, by simp⟩
  have hmassBound : (∑ k ∈ Finset.range (R + 1), mass k) ≤ (R + 1 : ℝ) * mass j := by
    calc
      (∑ k ∈ Finset.range (R + 1), mass k) ≤ ∑ _k ∈ Finset.range (R + 1), mass j :=
        Finset.sum_le_sum hjmax
      _ = _ := by simp
  have hfinal : (∑ i : Fin q, wr i) ≤ 2 * (R + 1 : ℝ) * mass j := by
    calc
      (∑ i : Fin q, wr i) ≤ 2 * ∑ k ∈ Finset.range (R + 1), mass k := htwice
      _ ≤ 2 * ((R + 1 : ℝ) * mass j) := mul_le_mul_of_nonneg_left hmassBound (by norm_num)
      _ = _ := by ring
  have hSne : (S j).Nonempty := by
    by_contra hnot
    have hempty : S j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hmzero : mass j = 0 := by simp [mass, hempty]
    rw [hmzero, mul_zero] at hfinal
    exact (not_le_of_gt hsumpos) hfinal
  refine ⟨S j, hSne, T / (2 : ℝ) ^ (j + 1), by positivity, ?_, hfinal⟩
  intro i hi
  obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
  exact ⟨hlo, hhi.trans_eq (DyadicMass.half_step T j)⟩
