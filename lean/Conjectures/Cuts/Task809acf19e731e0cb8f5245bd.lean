import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Task809acf19e731e0cb8f5245bd :
    ∀ (x1 : ℕ),
      ∑ x2 ∈ x1.divisors with Nat.Prime x2 ∧ Nat.Prime (x1 / x2) ∧ x2 ≠ x1 / x2,
        Real.log ↑x2 * Real.log ↑(x1 / x2) =
      (2 : ℝ) * ∑ x2 ∈ x1.divisors with Nat.Prime x2 ∧ Nat.Prime (x1 / x2) ∧ x2 < x1 / x2,
        Real.log ↑x2 * Real.log ↑(x1 / x2) := by
  intro n
  classical
  let S1 : Finset ℕ := n.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (n / d) ∧ d < n / d)
  let S2 : Finset ℕ := n.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (n / d) ∧ n / d < d)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2
    omega
  have hunion :
      n.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (n / d) ∧ d ≠ n / d) = S1 ∪ S2 := by
    ext d
    simp only [S1, S2, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hd, hp1, hp2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hd, hp1, hp2, hlt⟩
      · exact Or.inr ⟨hd, hp1, hp2, hgt⟩
    · rintro (⟨hd, hp1, hp2, hlt⟩ | ⟨hd, hp1, hp2, hgt⟩)
      · exact ⟨hd, hp1, hp2, ne_of_lt hlt⟩
      · exact ⟨hd, hp1, hp2, ne_of_gt hgt⟩
  have hbij :
      ∑ d ∈ S2, Real.log ↑d * Real.log ↑(n / d) =
      ∑ d ∈ S1, Real.log ↑d * Real.log ↑(n / d) := by
    refine Finset.sum_nbij (fun d => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S1, S2, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hn0⟩, hp1, hp2, hgt⟩
      have hdd : n / (n / d) = d := Nat.div_div_self hdvd hn0
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, hp2, ?_, ?_⟩
      · rwa [hdd]
      · rwa [hdd]
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, S2, Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 : n / (n / d1) = d1 := Nat.div_div_self hd1.1.1 hd1.1.2
      have h2 : n / (n / d2) = d2 := Nat.div_div_self hd2.1.1 hd2.1.2
      rw [← h1, ← h2, heq]
    · intro d hd
      simp only [Finset.mem_coe, S1, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdvd, hn0⟩, hp1, hp2, hlt⟩
      have hdd : n / (n / d) = d := Nat.div_div_self hdvd hn0
      refine ⟨n / d, ?_, hdd⟩
      simp only [Finset.mem_coe, S2, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, hp2, ?_, ?_⟩
      · rwa [hdd]
      · rwa [hdd]
    · intro d hd
      simp only [S2, Finset.mem_filter, Nat.mem_divisors] at hd
      have hdd : n / (n / d) = d := Nat.div_div_self hd.1.1 hd.1.2
      rw [hdd, mul_comm]
  change ∑ d ∈ n.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (n / d) ∧ d ≠ n / d),
      Real.log ↑d * Real.log ↑(n / d) =
    (2 : ℝ) * ∑ d ∈ S1, Real.log ↑d * Real.log ↑(n / d)
  rw [hunion, Finset.sum_union hdisj, hbij]
  ring
