import Mathlib

/-!
# Cut decomposition for L-goldbach-cut-9e6934976343c25c1739f883

Recorded task: positive density of prime plus power of two representations on the right half of a
short window (Romanov type density).

Reduction used here: split the window at an interior point and ask for half the constant on each
side of the split.

* left child: the same predicate restricted to the sub-interval from the window start to the split
  point, with coefficient 200 instead of 100.
* right child: the same predicate restricted to the sub-interval from the split point to the window
  end, also with coefficient 200.

Assembly: the two sub-intervals partition the window, the filtered sets are disjoint, so their
cardinalities add. Adding the two child bounds gives 26 * x3 <= 200 * (cL + cR), and dividing the
common factor 2 yields 13 * x3 <= 100 * (cL + cR), which is the recorded bound.
-/

theorem Conjectures.Cuts.Cuta8cae035ba30e0cb9cafbb6e
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (200 : ℕ) * {x7 ∈ Finset.Ico (x2 + x3 / (2 : ℕ)) (x2 + x3 / (2 : ℕ) + (x3 - x3 / (2 : ℕ)) / (2 : ℕ)) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (200 : ℕ) * {x7 ∈ Finset.Ico (x2 + x3 / (2 : ℕ) + (x3 - x3 / (2 : ℕ)) / (2 : ℕ)) (x2 + x3) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) :
    ∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico (x2 + x3 / (2 : ℕ)) (x2 + x3) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card := by
  classical
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 x3 hx hsq hle
  set P : ℕ → Prop := fun x7 => Odd x7 ∧ (0 : ℕ) < ({x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card) with hP
  set a : ℕ := x2 + x3 / (2 : ℕ) with ha
  set d : ℕ := (x3 - x3 / (2 : ℕ)) / (2 : ℕ) with hd
  set m : ℕ := a + d with hm
  set c : ℕ := x2 + x3 with hc
  have bL : (13 : ℕ) * x3 ≤ (200 : ℕ) * ((Finset.Ico a m).filter P).card :=
    hN₁ x2 x3 (le_trans (le_max_left N₁ N₂) hx) hsq hle
  have bR : (13 : ℕ) * x3 ≤ (200 : ℕ) * ((Finset.Ico m c).filter P).card :=
    hN₂ x2 x3 (le_trans (le_max_right N₁ N₂) hx) hsq hle
  have ham : a ≤ m := by
    rw [hm]
    exact Nat.le_add_right a d
  have hmc : m ≤ c := by
    rw [hm, ha, hd, hc]
    have hd2 : (x3 - x3 / 2) / 2 ≤ x3 - x3 / 2 := Nat.div_le_self _ _
    calc x2 + x3 / 2 + (x3 - x3 / 2) / 2
        ≤ x2 + x3 / 2 + (x3 - x3 / 2) := Nat.add_le_add_left hd2 _
      _ = x2 + (x3 / 2 + (x3 - x3 / 2)) := by rw [Nat.add_assoc]
      _ = x2 + x3 := by rw [Nat.add_sub_of_le (Nat.div_le_self x3 2)]
  have hunion : Finset.Ico a m ∪ Finset.Ico m c = Finset.Ico a c :=
    Finset.Ico_union_Ico_eq_Ico ham hmc
  have hdisj : Disjoint (Finset.Ico a m) (Finset.Ico m c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  have hdisjf : Disjoint ((Finset.Ico a m).filter P) ((Finset.Ico m c).filter P) :=
    hdisj.mono (Finset.filter_subset P _) (Finset.filter_subset P _)
  have hcard : ((Finset.Ico a c).filter P).card
      = ((Finset.Ico a m).filter P).card + ((Finset.Ico m c).filter P).card := by
    rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisjf]
  have key : (13 : ℕ) * x3 ≤ (100 : ℕ) * ((Finset.Ico a c).filter P).card := by
    omega
  exact key
