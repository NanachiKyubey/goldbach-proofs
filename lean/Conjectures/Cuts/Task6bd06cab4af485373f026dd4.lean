import Mathlib

theorem Conjectures.Cuts.Task6bd06cab4af485373f026dd4 :
    (∀ (x1 x2 : ℕ),   have x3 : ℕ → ℕ := fun (x3 : ℕ) => (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ);   have x4 : ℕ := Nat.nthRoot (5 : ℕ) (x1 ^ (2 : ℕ));   have x5 : Finset ℕ := Finset.Ioc (x1 / (2 : ℕ)) x1;   (↑{x6 ∈ x5 | (2 : ℕ) * x4 < (x3 x6).minFac ∧ (x3 x6).minFac ≤ x2}.card : ℝ) + (↑{x6 ∈ x5 | x4 < (x3 x6).minFac ∧ x2 < (x3 x6).minFac}.card : ℝ) ≤ (↑{x6 ∈ x5 | x4 < (x3 x6).minFac}.card : ℝ)) := by
  intro x z
  dsimp only
  set F := fun k : ℕ => 4 * k ^ 2 + 1
  set z₀ := Nat.nthRoot 5 (x ^ 2)
  set K := Finset.Ioc (x / 2) x
  set A := K.filter (fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z)
  set B := K.filter (fun k => z₀ < (F k).minFac ∧ z < (F k).minFac)
  set R := K.filter (fun k => z₀ < (F k).minFac)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 := (Finset.mem_filter.mp hkA).2.2
    have h2 := (Finset.mem_filter.mp hkB).2.2
    omega
  have hsub : A ∪ B ⊆ R := by
    intro k hk
    rcases Finset.mem_union.mp hk with hkA | hkB
    · obtain ⟨hkK, hgt2, _⟩ := Finset.mem_filter.mp hkA
      exact Finset.mem_filter.mpr ⟨hkK, by omega⟩
    · obtain ⟨hkK, hgt0, _⟩ := Finset.mem_filter.mp hkB
      exact Finset.mem_filter.mpr ⟨hkK, hgt0⟩
  have hcard : A.card + B.card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr hcard
